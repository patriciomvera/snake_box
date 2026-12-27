import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s21495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948912214051) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 945830694914506760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777753) (lf 134151828045866) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 11476770955) (lf 6420241642551826022428) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 14966931530) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990885) (lf 990900775847329862) (lf 1990885) (lf 1990885)) (lf 8657969217)) (node (node (lf 12013723795) (lf 927833888658145320) (lf 12013723795) (lf 12013723795)) (node (lf 1417373) (lf 7453115184498247565320) (lf 1417373) (lf 1417373)) (lf 16846266603) (lf 3375425)) (node (node (lf 86322065875085) (lf 1080966172667183162) (lf 86322065875085) (lf 86322065875085)) (node (lf 1941725) (lf 1098955282677432332) (lf 1941725) (lf 1941725)) (lf 7986896947) (lf 3424633))) (node (node (node (lf 729663413244969092) (lf 8855139796094808195088) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57728185999399) (lf 1044912086343999500) (lf 57728185999399) (lf 57728185999399)) (node (lf 104576584825608357357961242) (lf 13288210502) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 10537246859) (lf 864776896805077020) (lf 10537246859) (lf 10537246859)) (node (lf 12013838485) (lf 16375513183) (lf 12013838485) (lf 12013838485)) (lf 15906709733) (lf 3211529)) (node (node (lf 1286293) (lf 9298239969427482083368) (lf 1286293) (lf 1286293)) (node (lf 140750441922720) (lf 8117306057544056471560) (lf 140750441922720) (lf 140750441922720)) (lf 132507057873069) (lf 3440975)) (node (node (lf 1319063) (lf 9150566958536455831630) (lf 1319063) (lf 1319063)) (node (lf 6510223439) (lf 127553281785876) (lf 6510223439) (lf 6510223439)) (lf 13724936103172250681444) (lf 819744752043212816))) (node (node (node (lf 1220741) (lf 9150404794865009737744) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1004396186398179364) (lf 1400875) (lf 1400875)) (node (lf 68725718605853) (lf 127557442535506) (lf 68725718605853) (lf 68725718605853)) (lf 1056879)) (node (node (lf 11745222795) (lf 1134992876326617116) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 990900776048754758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15638257831) (lf 3490077)) (node (node (lf 14563860617) (lf 8855401020266358947884) (lf 14563860617) (lf 14563860617)) (node (lf 1035945575865442438) (lf 909801896888844296) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7449960495) (lf 3375457)) (node (node (lf 6509830173) (lf 138546787385428) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 118758262374436) (lf 133605361377491) (lf 133605361377491)) (lf 16712130803) (lf 1080956280485314600))) (node (node (node (lf 1140924421) (lf 9298140877041540218896) (lf 1140924421) (lf 1140924421)) (node (lf 11611234469) (lf 1004413778718703654) (lf 11611234469) (lf 11611234469)) (node (lf 1827035) (lf 1098987168514752568) (lf 1827035) (lf 1827035)) (lf 2056383)) (node (node (lf 720655664502898824) (lf 6863008542915004121128) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957909018) (lf 990907373118521426) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136905372803301) (lf 3359023)) (node (node (lf 10537361547) (lf 95663954755630) (lf 10537361547) (lf 10537361547)) (node (lf 12175256455500754599946) (lf 8117333081340843999244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13577312605488510992464) (lf 3342701)) (node (node (lf 1400995) (lf 122609103093823) (lf 1400995) (lf 1400995)) (node (lf 64327672045589) (lf 8560280132286187012132) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445950943288) (lf 927841589735833654)))) (node (node (node (node (lf 155655) (lf 119857706958938) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 990866691188293640) (lf 127005875314855) (lf 127005875314855)) (node (lf 66526963769431) (lf 120958225186866) (lf 66526963769431) (lf 66526963769431)) (lf 8255135803)) (node (node (lf 11476885643) (lf 7600833263271384809500) (lf 11476885643) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 1826896) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892515) (lf 990907372917112912) (lf 1892515) (lf 1892515)) (lf 17249050817)) (node (node (lf 14161436819) (lf 92365419872296) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 8117197971152999383048) (lf 532543) (lf 532543)) (lf 16846250155) (lf 3506497)) (node (node (lf 10537312397) (lf 981890277923520576) (lf 10537312397) (lf 10537312397)) (node (lf 1695823) (lf 90169885884436) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 3219847))) (node (node (node (lf 2483101701) (lf 7084306408210998558736) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 891794096455729172) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003407855819) (lf 13556645962) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245805)) (node (node (lf 10537246853) (lf 927827291588378652) (lf 10537246853) (lf 10537246853)) (node (lf 2007189) (lf 122608834625592) (lf 2007189) (lf 2007189)) (lf 16443613413) (lf 3260685)) (node (node (lf 5838921751) (lf 7084369473998944649260) (lf 5838921751) (lf 5838921751)) (node (lf 1876101) (lf 93467615510536) (lf 1876101) (lf 1876101)) (lf 16175177957) (lf 3162451)) (node (node (lf 1269911) (lf 9150666037728258162766) (lf 1269911) (lf 1269911)) (node (lf 53331750412305) (lf 945837291111841812) (lf 53331750412305) (lf 53331750412305)) (lf 13724936103172250566740) (lf 89619862126608))) (node (node (node (lf 4765048839) (lf 927820693713305616) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 1004411579561197604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 68725718556701) (lf 127557845188696) (lf 68725718556701) (lf 68725718556701)) (lf 974959)) (node (node (lf 13892968591) (lf 6715389554328785485864) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220161174) (lf 1099000917913403462) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577781927) (lf 3178789)) (node (node (lf 14563942537) (lf 9298140892434703007788) (lf 14563942537) (lf 14563942537)) (node (lf 7047159879) (lf 8707809033486695284744) (lf 7047159879) (lf 7047159879)) (lf 16175194343) (lf 3490145)) (node (node (lf 1319069) (lf 9150566962934502342742) (lf 1319069) (lf 1319069)) (node (lf 133055269986450) (lf 134151425392676) (lf 133055269986450) (lf 133055269986450)) (lf 16577880279) (lf 1080958476085649452))) (node (node (node (lf 92918464454791) (lf 9150666003643397701648) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906218149) (lf 1004423674323501094) (lf 15906218149) (lf 15906218149)) (node (lf 106390194929471084095537184) (lf 129749620490296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1958111)) (node (node (lf 87970662154376) (lf 9150404808059149271080) (lf 87970662154376) (lf 87970662154376)) (node (lf 12550758555) (lf 1044953867785855064) (lf 12550758555) (lf 12550758555)) (lf 1117024664621465828) (lf 3309875)) (node (node (lf 12550627467) (lf 963865984212058158) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 111060070252556) (lf 14698537163) (lf 14698537163)) (lf 132507192107241) (lf 3457393)) (node (node (lf 10773096719422698307588) (lf 666607518017028104) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311441748167) (lf 127554489745446) (lf 119311441748167) (lf 119311441748167)) (lf 136905775554777) (lf 102265520914490)))) (node (node (node (node (lf 1106053) (lf 138549404860512) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1004393985764278284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8120901717) (lf 655416) (lf 8120901717) (lf 8120901717)) (lf 16980598971)) (node (node (lf 15944059559947) (lf 774704904257503260) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308953267) (lf 14765514844) (lf 16308953267) (lf 16308953267)) (node (lf 1089999768121016482) (lf 1098999263142838352) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 1157563659344281792)) (node (node (lf 1243008891726479364) (lf 963862685677174824) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581247) (lf 6051198663690790535176) (lf 1581247) (lf 1581247)) (lf 68727060930605) (lf 3424585)) (node (node (lf 270359) (lf 963875879816708160) (lf 270359) (lf 270359)) (node (lf 131405532717255) (lf 97866467393556) (lf 131405532717255) (lf 131405532717255)) (lf 16846315731) (lf 3506557))) (node (node (node (lf 9463472261) (lf 9150341744470226436112) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 945837291984273428) (lf 128104447402121) (lf 128104447402121)) (node (lf 9224371956933029609626) (lf 134153975529546) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069)) (node (node (lf 1140973575) (lf 1080949679992766492) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 127550328922168) (lf 31339772796967) (lf 31339772796967)) (lf 1876133) (lf 3490065)) (node (node (lf 1761431) (lf 8855274919476792344620) (lf 1761431) (lf 1761431)) (node (lf 98531217821735768159698950) (lf 9127460872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980484325) (lf 3424599)) (node (node (lf 1564823) (lf 1080981565829988436) (lf 1564823) (lf 1564823)) (node (lf 7583965201) (lf 8117315080136474017828) (lf 7583965201) (lf 7583965201)) (lf 16980582645) (lf 783715955829489692))) (node (node (node (lf 13355786375) (lf 9298086833846011674640) (lf 13355786375) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 1004418176631062564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832853149) (lf 129757136912476) (lf 14832853149) (lf 14832853149)) (lf 2105595)) (node (node (lf 44531361882121) (lf 774711500521963560) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 1004421477716131914) (lf 66524816023607) (lf 66524816023607)) (lf 8121098345) (lf 3309861)) (node (node (lf 118757323341960) (lf 9150666019036560490540) (lf 118757323341960) (lf 118757323341960)) (node (lf 5973352457) (lf 81373255860236) (lf 5973352457) (lf 5973352457)) (lf 16040943791) (lf 3309923)) (node (node (lf 1581217) (lf 1080983764853325914) (lf 1581217) (lf 1581217)) (node (lf 64327403610195) (lf 990882084149461028) (lf 64327403610195) (lf 64327403610195)) (lf 16577650871) (lf 927837191689322542))) (node (node (node (lf 11342520453) (lf 6715371533333206204444) (lf 11342520453) (lf 11342520453)) (node (lf 11142112669538808283150) (lf 14966669354) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 876645) (lf 1062964968028782648) (lf 876645) (lf 876645)) (lf 8658067577)) (node (node (lf 3422724115) (lf 8855274917277769089064) (lf 3422724115) (lf 3422724115)) (node (lf 1581243) (lf 1099000919121363032) (lf 1581243) (lf 1581243)) (lf 1117024664621465768) (lf 3506487)) (node (node (lf 1286173) (lf 927841585239539766) (lf 1286173) (lf 1286173)) (node (lf 14698504331) (lf 120955675049996) (lf 14698504331) (lf 14698504331)) (lf 132507124990184) (lf 3178869)) (node (node (lf 10773348923200854310916) (lf 1004393985495842824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311441649815) (lf 8560280133385698639910) (lf 119311441649815) (lf 119311441649815)) (lf 136905641238745) (lf 105564055797824)))) (node (node (node (node (lf 1138823) (lf 7600761199080276983824) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 909804096918732812) (lf 31338833174565) (lf 31338833174565)) (node (lf 1794139) (lf 15570108472) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 9887652990688889487364) (lf 783712102706954268) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 15839256684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7047258149) (lf 3260675)) (node (node (lf 1243039678521843716) (lf 1080956277062631464) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1581121) (lf 90169080578056) (lf 1581121) (lf 1581121)) (lf 13429788191944845590572) (lf 3260747)) (node (node (lf 778267) (lf 113256140800078) (lf 778267) (lf 778267)) (node (lf 999912930287337614) (lf 9932767252) (lf 999912930287337614) (lf 999912930287337614)) (lf 2007157) (lf 3506559))) (node (node (node (lf 10000375941) (lf 9150359758868735950864) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1044916484390510612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 68725987057755) (lf 15570108496) (lf 68725987057755) (lf 68725987057755)) (lf 16980549869)) (node (node (lf 9731956875) (lf 981870487116922908) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 945864779774967878) (lf 30239992635415) (lf 30239992635415)) (lf 6912794663) (lf 3277077)) (node (node (lf 14429642887) (lf 94564443127852) (lf 14429642887) (lf 14429642887)) (node (lf 126458200178887) (lf 127552476479496) (lf 126458200178887) (lf 126458200178887)) (lf 7584211051) (lf 3244381)) (node (node (lf 8191210140627507527822) (lf 1117012562409111636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026216531) (lf 108862657576996) (lf 63228026216531) (lf 63228026216531)) (lf 8121147479) (lf 927833893154439208))) (node (node (node (lf 13355901063) (lf 1116971880478834704) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 1004423674189283364) (lf 59926403964965) (lf 59926403964965)) (node (lf 794719) (lf 134156257230956) (lf 794719) (lf 794719)) (lf 2105535)) (node (node (lf 10035389081661512712200) (lf 9150359772062875484200) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1405189058732695592) (lf 122610042732624) (lf 1405189058732695592) (lf 1405189058732695592)) (lf 108807751488355205487820840) (lf 3162411)) (node (node (lf 3959660571) (lf 864786791604420654) (lf 3959660571) (lf 3959660571)) (node (lf 1477237858288402440) (lf 738667310071709708) (lf 1477237858288402440) (lf 1477237858288402440)) (lf 8855513644349823500462) (lf 3178861)) (node (node (lf 352291) (lf 1117024657037197408) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 891802891542118436) (lf 64327135158293) (lf 64327135158293)) (lf 66528306077753) (lf 1080959579020197934))) (node (node (node (lf 5033271307) (lf 756690505747988508) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 12819251250) (lf 131403384971431) (lf 131403384971431)) (node (lf 942187) (lf 1099005860212703288) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 10134659219) (lf 8855301938875533361192) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 6051162634893771505672) (lf 2072763) (lf 2072763)) (lf 7315742795) (lf 3391803)) (node (node (lf 10478164982626875818004) (lf 963870382258569270) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1810635) (lf 891789696731381772) (lf 1810635) (lf 1810635)) (lf 1990771) (lf 3342709)) (node (node (lf 8412490009117514285188) (lf 891787499385962504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8191327264458147414166) (lf 11409162282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153058410315284696) (lf 1135020366734786638))))) (node (node (node (node (node (lf 155653) (lf 131948912214083) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 1004418174752014344) (lf 100617059377319) (lf 100617059377319)) (node (lf 53332287348821) (lf 1098971775351849002) (lf 53332287348821) (lf 53332287348821)) (lf 8389615723)) (node (node (lf 13624254603) (lf 6715389547731715719196) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 655423) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876131) (lf 1062958370958999622) (lf 1876131) (lf 1876131)) (lf 8657838145)) (node (node (lf 14161207443) (lf 8855364989270316662824) (lf 14161207443) (lf 14161207443)) (node (lf 2072749) (lf 630578719991365640) (lf 2072749) (lf 2072749)) (lf 15906726091) (lf 3408193)) (node (node (lf 10537361549) (lf 963872581281824826) (lf 10537361549) (lf 10537361549)) (node (lf 1810573) (lf 891789697402585100) (lf 1810573) (lf 1810573)) (lf 7718199347) (lf 3449251))) (node (node (node (lf 1089541) (lf 9297861653864642740240) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 738671709124853780) (lf 57727112241161) (lf 57727112241161)) (node (lf 104576584825608357357895706) (lf 120959567364166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020102025499227619436)) (node (node (lf 9731940485) (lf 9150449837458353291292) (lf 9731940485) (lf 9731940485)) (node (lf 16443138197) (lf 972875382422962226) (lf 16443138197) (lf 16443138197)) (lf 16443580645) (lf 3293449)) (node (node (lf 1220741) (lf 9298275998224501112872) (lf 1220741) (lf 1220741)) (node (lf 581699) (lf 8560027915313891016712) (lf 581699) (lf 581699)) (lf 16980484331) (lf 3457359)) (node (node (lf 1319055) (lf 1080977167783559246) (lf 1319055) (lf 1319055)) (node (lf 7583965263) (lf 129752305074196) (lf 7583965263) (lf 7583965263)) (lf 13724936103172250681428) (lf 837759150552727568))) (node (node (node (lf 1351813) (lf 864770298930003984) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 12819136548) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725987057749) (lf 129756465823826) (lf 68725987057749) (lf 68725987057749)) (lf 1056863)) (node (node (lf 13892706443) (lf 9150666010240467468316) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 1004423676470984774) (lf 135801968418983) (lf 135801968418983)) (lf 16040911047) (lf 3522845)) (node (node (lf 10805747849) (lf 9150548925446248644652) (lf 10805747849) (lf 10805747849)) (node (lf 5973352519) (lf 972852292208951304) (lf 5973352519) (lf 5973352519)) (lf 7449927727) (lf 3408225)) (node (node (lf 4362346513) (lf 1117024657037197396) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 120957285662756) (lf 133605092909203) (lf 133605092909203)) (lf 16712130791) (lf 1080956277062393896))) (node (node (node (lf 2751602697) (lf 1080943082923098128) (lf 2751602697) (lf 2751602697)) (node (lf 11611234445) (lf 1004418176765280294) (lf 11611234445) (lf 11611234445)) (node (lf 1827031) (lf 945866977925742648) (lf 1827031) (lf 1827031)) (lf 2023663)) (node (node (lf 79724123619464) (lf 819747496795750440) (lf 79724123619464) (lf 79724123619464)) (node (lf 11585104751532957843482) (lf 1044950569250971730) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 132506789388457) (lf 3408175)) (node (node (lf 14698127515) (lf 1080959575597416494) (lf 14698127515) (lf 14698127515)) (node (lf 12175328513094792527882) (lf 97865930522636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13577380161132323242064) (lf 3285391)) (node (node (lf 1466531) (lf 118760074371160) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 8707854084876131860516) (lf 1761367) (lf 1761367)) (lf 113643749955258445950812216) (lf 100066497658934)))) (node (node (node (node (lf 155659) (lf 1080983768276009050) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 1044909887320743944) (lf 127005875364007) (lf 127005875364007)) (node (lf 8120901719) (lf 127555295051826) (lf 8120901719) (lf 8120901719)) (lf 16980599027)) (node (node (lf 13624369291) (lf 774704903452196892) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 14094426194) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990891) (lf 1098993765584617552) (lf 1990891) (lf 1990891)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 1080956277062533160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 8559919828922833928200) (lf 516155) (lf 516155)) (lf 15772246187) (lf 3522881)) (node (node (lf 14832345237) (lf 105559559405632) (lf 14832345237) (lf 14832345237)) (node (lf 44535523139655) (lf 738671708118220820) (lf 44535523139655) (lf 44535523139655)) (lf 16443662515) (lf 3375485))) (node (node (node (lf 1409392645) (lf 7600815242275805528080) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 1004411578487455764) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029675210) (lf 115462277578826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599029)) (node (node (lf 6346382602072256233604) (lf 8855364982673246896156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443023509) (lf 12818448440) (lf 16443023509) (lf 16443023509)) (lf 1941733) (lf 3293453)) (node (node (lf 1237139) (lf 819749695819005996) (lf 1237139) (lf 1237139)) (node (lf 1867908) (lf 8707628889501600137224) (lf 1867908) (lf 1867908)) (lf 132507057823917) (lf 3227987)) (node (node (lf 1269903) (lf 9298239990318203011150) (lf 1269903) (lf 1269903)) (node (lf 62127843434513) (lf 990873288056635412) (lf 62127843434513) (lf 62127843434513)) (lf 139104933028083) (lf 1080953530431176720))) (node (node (node (lf 9597689991) (lf 927820694518611984) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 909817291058266148) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12839492374438441861204) (lf 129756868477016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 974943)) (node (node (lf 1187857) (lf 6862963506918730334248) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 122609103142986) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15503777959) (lf 3195173)) (node (node (lf 87970997764232) (lf 1080958476085887020) (lf 87970997764232) (lf 87970997764232)) (node (lf 5973270537) (lf 8560262102494514708488) (lf 5973270537) (lf 5973270537)) (lf 16175194319) (lf 3514795)) (node (node (lf 10805813393) (lf 1080981565830070358) (lf 10805813393) (lf 10805813393)) (node (lf 133055538421906) (lf 891802890870915108) (lf 133055538421906) (lf 133055538421906)) (lf 16577880247) (lf 819750800632234030))) (node (node (node (lf 11342520455) (lf 9298239956233342550032) (lf 11342520455) (lf 11342520455)) (node (lf 1062944631225090188) (lf 1044926379995160614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 106390194929471084095471648) (lf 134148203872312) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1958079)) (node (node (lf 1204243) (lf 9297978760649094119464) (lf 1204243) (lf 1204243)) (node (lf 16845856939) (lf 1044957723592818776) (lf 16845856939) (lf 16845856939)) (lf 9150666052579048063144) (lf 3326259)) (node (node (lf 14698111115) (lf 981880382721572910) (lf 14698111115) (lf 14698111115)) (node (lf 15772278987) (lf 9395896332) (lf 15772278987) (lf 15772278987)) (lf 141303419347177) (lf 3482023)) (node (node (lf 10773348923201055662114) (lf 1004384089891045384) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 135804250415315) (lf 129753513033766) (lf 135804250415315) (lf 135804250415315)) (lf 136905775456473) (lf 1080966176089964602)))) (node (node (node (node (lf 1138821) (lf 1117024659922944112) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 12818939916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8120967257) (lf 14093533240) (lf 8120967257) (lf 8120967257)) (lf 16846315739)) (node (node (lf 15944059559941) (lf 8855211860285916020764) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824083) (lf 14967079004) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 1062977062656868432) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 1243039678521843730) (lf 8855401018067335692328) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1564859) (lf 81372987424776) (lf 1564859) (lf 1564859)) (lf 13429788193594314408036) (lf 3457353)) (node (node (lf 270351) (lf 981890278326222912) (lf 270351) (lf 270351)) (node (lf 113813078204559) (lf 9932570644) (lf 113813078204559) (lf 113813078204559)) (lf 16846315699) (lf 3539325))) (node (node (node (lf 10000343173) (lf 7600833256674315042832) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 1004418175557320724) (lf 128104447385737) (lf 128104447385737)) (node (lf 9224371956382669815962) (lf 14093533264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050869)) (node (node (lf 3154255887) (lf 1116978477548601372) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 909835982755938374) (lf 31339772796951) (lf 31339772796951)) (lf 1892455) (lf 3522833)) (node (node (lf 12282159251) (lf 8855301941074556616748) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 115457848393736) (lf 127008023109831) (lf 127008023109831)) (lf 16980484269) (lf 3473751)) (node (node (lf 1826967) (lf 1117010363385823316) (lf 1826967) (lf 1826967)) (node (lf 62128917192721) (lf 93469494558756) (lf 62128917192721) (lf 62128917192721)) (lf 16712114405) (lf 774711505823563816))) (node (node (node (lf 11208351879) (lf 981863889644453904) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 972867685841567780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16980353181) (lf 134155183489116) (lf 16980353181) (lf 16980353181)) (lf 2105591)) (node (node (lf 10035389073414974177288) (lf 7895981175048344272936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 990902975072010314) (lf 66524279136297) (lf 66524279136297)) (lf 66528037642281) (lf 3326245)) (node (node (lf 118757994446984) (lf 9298239971626505338924) (lf 118757994446984) (lf 118757994446984)) (node (lf 7047094281) (lf 666609716033650700) (lf 7047094281) (lf 7047094281)) (lf 16040911055) (lf 3342691)) (node (node (lf 12953329809) (lf 1117012562409160794) (lf 12953329809) (lf 12953329809)) (node (lf 48933972369429) (lf 1044925280483213348) (lf 48933972369429) (lf 48933972369429)) (lf 9150697582724241866934) (lf 95668451049518))) (node (node (node (lf 11342585993) (lf 6862945485923151052828) (lf 11342585993) (lf 11342585993)) (node (lf 11142328850567594852366) (lf 990885382885965866) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 942181) (lf 1044956066809086008) (lf 942181) (lf 942181)) (lf 8658067569)) (node (node (lf 5570207763) (lf 9150422822457658785832) (lf 5570207763) (lf 5570207763)) (node (lf 12953542829) (lf 1044956066809110620) (lf 12953542829) (lf 12953542829)) (lf 1117024664621449384) (lf 3211577)) (node (node (lf 15944730714125) (lf 100062001266742) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 127552744914956) (lf 129207314800843) (lf 129207314800843)) (lf 140753663541484) (lf 3228021)) (node (node (lf 11611218085) (lf 12818907144) (lf 11611218085) (lf 11611218085)) (node (lf 135804116164807) (lf 11408965674) (lf 135804116164807) (lf 135804116164807)) (lf 141303956185305) (lf 981897979403911246)))) (node (node (node (node (lf 1204359) (lf 702640712344371216) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 945832893937762316) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133398278219) (lf 15838576696) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 9887652997285959254020) (lf 7084369465202851627036) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466533) (lf 15838576735) (lf 1466533) (lf 1466533)) (lf 7852630117) (lf 3285391)) (node (node (lf 10537312403) (lf 1116985074618466344) (lf 10537312403) (lf 10537312403)) (node (lf 1441222253865320504) (lf 7305649318299359805448) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13429788193594314358828) (lf 3293515)) (node (node (lf 188431) (lf 1080977167783460942) (lf 188431) (lf 188431)) (node (lf 1071978770998050958) (lf 115458653700116) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306159701) (lf 734172510832263184))) (node (node (node (lf 11074117765) (lf 783705505637187600) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 1062972117538930708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332555816989) (lf 15838576720) (lf 53332555816989) (lf 53332555816989)) (lf 16980549853)) (node (node (lf 9731956871) (lf 8855419025868775440412) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 1004418178912763974) (lf 65424633258023) (lf 65424633258023)) (lf 16040927463) (lf 3293461)) (node (node (lf 14429905047) (lf 1080958476085788716) (lf 14429905047) (lf 14429905047)) (node (lf 117661570228358) (lf 129751499767816) (lf 117661570228358) (lf 117661570228358)) (lf 7584211047) (lf 3277149)) (node (node (lf 1318945) (lf 1135026961187029076) (lf 1318945) (lf 1318945)) (node (lf 102158438020456222141603906) (lf 111061680865316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147447) (lf 963862690173468712))) (node (node (node (lf 13356032135) (lf 1134986279256752144) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 1044925280483532836) (lf 59926403964941) (lf 59926403964941)) (node (lf 778331) (lf 108857020432440) (lf 778331) (lf 778331)) (lf 2056439)) (node (node (lf 79724190736521) (lf 9297933724652820332584) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 134155384815696) (lf 1531963) (lf 1531963)) (lf 136905372803303) (lf 3309867)) (node (node (lf 6107144219) (lf 927837186387722286) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 8117306059743079727116) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3244397)) (node (node (lf 417827) (lf 1135039055815114848) (lf 417827) (lf 417827)) (node (lf 64327672078421) (lf 8560181053094384680996) (lf 64327672078421) (lf 64327672078421)) (lf 66528305946681) (lf 1116988376039227438))) (node (node (node (lf 5033517067) (lf 8855193845887406506012) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 1564728) (lf 131403384938639) (lf 131403384938639)) (node (lf 106994141370981130044981282) (lf 1099008059235991608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034785)) (node (node (lf 10403094675) (lf 9150449844055423057960) (lf 10403094675) (lf 10403094675)) (node (lf 1581229) (lf 6272523563778688778248) (lf 1581229) (lf 1581229)) (lf 7315742763) (lf 3506491)) (node (node (lf 10478164982626875817996) (lf 981884780768084022) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1941707) (lf 945832893065134092) (lf 1941707) (lf 1941707)) (lf 7986913395) (lf 3252619)) (node (node (lf 1368103) (lf 1004411577682149384) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571222) (lf 118758665027626) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1121531563521933528) (lf 6443139107))))) (node (node (node (node (node (lf 548869) (lf 117658683703382) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 972852292678778888) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973401685) (lf 8707854088174666743850) (lf 5973401685) (lf 5973401685)) (lf 8389615707)) (node (node (lf 11476787339) (lf 6862963500321660567580) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1564752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925351) (lf 8560262136579375169606) (lf 1925351) (lf 1925351)) (lf 17249050873)) (node (node (lf 12013756563) (lf 963862685006069800) (lf 12013756563) (lf 12013756563)) (node (lf 2072733) (lf 7748263089678137262088) (lf 2072733) (lf 2072733)) (lf 15906726059) (lf 3440961)) (node (node (lf 88521223348365) (lf 981886979791339578) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941645) (lf 1044912086343876620) (lf 1941645) (lf 1941645)) (lf 16577896691) (lf 3539321))) (node (node (node (lf 872488965) (lf 6346436645261274316816) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 12819005460) (lf 31338833158153) (lf 31338833158153)) (node (lf 104576584825607806998102042) (lf 127556637229126) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14020102025499227619420)) (node (node (lf 10537279629) (lf 927827290783072284) (lf 10537279629) (lf 10537279629)) (node (lf 1351829) (lf 1044932977064927282) (lf 1351829) (lf 1351829)) (lf 1908965) (lf 3178765)) (node (node (lf 1237015) (lf 783720898799976492) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 8707601867903835865096) (lf 614467) (lf 614467)) (lf 15906726061) (lf 3490127)) (node (node (lf 1564833) (lf 1117005965339394126) (lf 1564833) (lf 1564833)) (node (lf 5436465169) (lf 134150351650836) (lf 5436465169) (lf 5436465169)) (lf 13724918087124272316500) (lf 864780748316999696))) (node (node (node (lf 2617319431) (lf 864770299735310352) (lf 2617319431) (lf 2617319431)) (node (lf 32438747488267) (lf 14966620196) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332555767837) (lf 134154512400466) (lf 53332555767837) (lf 53332555767837)) (lf 1007727)) (node (node (lf 11745222791) (lf 9298239962830412316700) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 1044943972181205062) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040911015) (lf 3359007)) (node (node (lf 14563942549) (lf 981879283209945132) (lf 14563942549) (lf 14563942549)) (node (lf 7047094343) (lf 990866690986868744) (lf 7047094343) (lf 7047094343)) (lf 7449731119) (lf 3440993)) (node (node (lf 6509830161) (lf 1135039055815114836) (lf 6509830161) (lf 6509830161)) (node (lf 133055538446547) (lf 127554355527716) (lf 133055538446547) (lf 133055538446547)) (lf 16712130775) (lf 783720904101576748))) (node (node (node (lf 9740061023700435124228) (lf 1116971880478933008) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906218155) (lf 1004421475300212774) (lf 15906218155) (lf 15906218155)) (node (lf 1827023) (lf 1098989367538040888) (lf 1827023) (lf 1827023)) (lf 2023647)) (node (node (lf 87970662170764) (lf 819747497601056808) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824107) (lf 1099000918718709842) (lf 12550824107) (lf 12550824107)) (lf 136904835899561) (lf 3162419)) (node (node (lf 12550627475) (lf 1116988373153251374) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519691862294538) (lf 9395699724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13577380161132323209296) (lf 3375473)) (node (node (lf 1351717) (lf 120959097626716) (lf 1351717) (lf 1351717)) (node (lf 65426781003847) (lf 11140530214) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955258445145505848) (lf 1080963977066709046)))) (node (node (node (node (lf 286739) (lf 131952334995552) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 1062924286098661384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510288981) (lf 129754318340146) (lf 6510288981) (lf 6510288981)) (lf 16980599019)) (node (node (lf 13624500363) (lf 7895981168451274506268) (lf 13624500363) (lf 13624500363)) (node (lf 12550856883) (lf 14966997074) (lf 12550856883) (lf 12550856883)) (node (lf 1925283) (lf 1044953867785797712) (lf 1925283) (lf 1925283)) (lf 17249018049)) (node (node (lf 1220629) (lf 1116985074618368040) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 8707493781512778776584) (lf 516151) (lf 516151)) (lf 1941613) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 1080969471202066496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 100949364644900102929465358) (lf 91269397528596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880275) (lf 3391869))) (node (node (node (lf 2483134469) (lf 756683908678221840) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 909808494965243924) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8191345281055680184474) (lf 120959835799626) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599021)) (node (node (lf 1171471) (lf 981870486714220572) (lf 1171471) (lf 1171471)) (node (lf 134152365310100) (lf 120952655151160) (lf 134152365310100) (lf 134152365310100)) (lf 15906676901) (lf 3326221)) (node (node (lf 1237127) (lf 8855256905078282829868) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 9127264264) (lf 1630279) (lf 1630279)) (lf 16980517101) (lf 3277139)) (node (node (lf 1564827) (lf 981902372551442516) (lf 1564827) (lf 1564827)) (node (lf 7584096337) (lf 1098959680724140052) (lf 7584096337) (lf 7584096337)) (lf 16712114419) (lf 1134996725959720976))) (node (node (node (lf 10134560903) (lf 8855364976076177129488) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 122606553006116) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12839366271999406669852) (lf 134154915053656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 909407)) (node (node (lf 9346855575561) (lf 7084324435803647606824) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 945866978798223434) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908841) (lf 3227941)) (node (node (lf 972865490509791368) (lf 1116987273641721900) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 7047012361) (lf 8707854069482969071624) (lf 7047012361) (lf 7047012361)) (lf 16175194287) (lf 3539297)) (node (node (lf 12953329821) (lf 1117010363385905238) (lf 12953329821) (lf 12953329821)) (node (lf 1089990970954113170) (lf 90165322645540) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16577781975) (lf 837765199141748782))) (node (node (node (lf 9731907717) (lf 6346436651858344083484) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 1099000915765919782) (lf 1433647) (lf 1433647)) (node (lf 106390194929471083827036192) (lf 990907372917112888) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 9445859000902036996286)) (node (node (lf 1543675923) (lf 7084387486198430908456) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 1062968266563772504) (lf 102816351084699) (lf 102816351084699)) (lf 1080992019110461608) (lf 3359031)) (node (node (lf 14698373275) (lf 864791189650931766) (lf 14698373275) (lf 14698373275)) (node (lf 13893197963) (lf 115458116829196) (lf 13893197963) (lf 13893197963)) (lf 1153054011731837160) (lf 3506545)) (node (node (lf 88255274378863047984037892) (lf 738665112055087112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311441748119) (lf 891803990382542886) (lf 119311441748119) (lf 119311441748119)) (lf 141303956283625) (lf 927847087293972544)))) (node (node (node (node (lf 1204357) (lf 6346382602065745772560) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 891789698409218060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16711885015) (lf 14496235576) (lf 16711885015) (lf 16711885015)) (lf 16846315707)) (node (node (lf 24740957921293) (lf 9150359765465805717532) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308986035) (lf 15570821224) (lf 16308986035) (lf 16308986035)) (lf 7315726437) (lf 3187075)) (node (node (lf 1243039678052057092) (lf 9150548923247225389096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564855) (lf 8707529810309797806088) (lf 1564855) (lf 1564855)) (lf 13429734148749317144620) (lf 3162443)) (node (node (lf 778273) (lf 1116998268757999680) (lf 778273) (lf 778273)) (node (lf 131405532684431) (lf 108861583835156) (lf 131405532684431) (lf 131405532684431)) (lf 16309182643) (lf 3359103))) (node (node (node (lf 11074084997) (lf 774698307187736592) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 972858889748545556) (lf 92919873962120) (lf 92919873962120)) (node (lf 1810525) (lf 14496235600) (lf 1810525) (lf 1810525)) (lf 17249050861)) (node (node (lf 5301739535) (lf 1134992876326518812) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 1004413780866187334) (lf 65424767508531) (lf 65424767508531)) (lf 7047274567) (lf 3178773)) (node (node (lf 14429642899) (lf 9150449846254446313516) (lf 14429642899) (lf 14429642899)) (node (lf 118211393151111) (lf 118756383326216) (lf 118211393151111) (lf 118211393151111)) (lf 9298240007368016167084) (lf 3359067)) (node (node (lf 1564815) (lf 119853210615892) (lf 1564815) (lf 1564815)) (node (lf 12396716473473078771728) (lf 8117333094534983532580) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16980549861) (lf 819747502097350696))) (node (node (node (lf 13355835527) (lf 79171280338960) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1004421475165995044) (lf 1417261) (lf 1417261)) (node (lf 138553297944732) (lf 129757942218856) (lf 138553297944732) (lf 138553297944732)) (lf 2105583)) (node (node (lf 10035389081661512728588) (lf 774711501327269928) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023593) (lf 1044946171204460618) (lf 66524816023593) (lf 66524816023593)) (lf 7584161833) (lf 3162407)) (node (node (lf 118757994430600) (lf 819750795330633774) (lf 118757994430600) (lf 118757994430600)) (node (lf 7047159817) (lf 90169349013516) (lf 7047159817) (lf 7047159817)) (lf 16040911023) (lf 3211625)) (node (node (lf 303139) (lf 1135026961187078234) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 1062939679261130788) (lf 64327672045651) (lf 64327672045651)) (lf 2039929) (lf 981880387217866798))) (node (node (node (lf 756683911430455428) (lf 7084306414808068325404) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594819598) (lf 1044928579018416170) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876647) (lf 1098999263142838328) (lf 876647) (lf 876647)) (lf 8658067553)) (node (node (lf 3422740499) (lf 864783493069537320) (lf 3422740499) (lf 3422740499)) (node (lf 1532077) (lf 1062977062656868447) (lf 1532077) (lf 1532077)) (lf 1925227) (lf 3277113)) (node (node (lf 51129237020685) (lf 1080963973643927606) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509461643) (lf 129751768203276) (lf 129206509461643) (lf 129206509461643)) (lf 140753663541480) (lf 3277173)) (node (node (lf 11342749829) (lf 801715506838388744) (lf 11342749829) (lf 11342749829)) (node (lf 118211661586583) (lf 108863060230186) (lf 118211661586583) (lf 118211661586583)) (lf 9445854497302812360920) (lf 113260637192270)))) (node (node (node (node (lf 1204363) (lf 8043483056850111528976) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 972854491702034444) (lf 57727112241189) (lf 57727112241189)) (node (lf 67626206978123) (lf 16375513144) (lf 67626206978123) (lf 67626206978123)) (lf 9298289549712696230074)) (node (node (lf 9887652997286160605188) (lf 9150404801462079504412) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466517) (lf 15839518828) (lf 1466517) (lf 1466517)) (lf 7315693605) (lf 3293443)) (node (node (lf 1220755) (lf 1134999473396383784) (lf 1220755) (lf 1220755)) (node (lf 11806492703664705568800) (lf 7453223270889304653832) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104396091627) (lf 3342667)) (node (node (lf 86441664369572614215221262) (lf 963883576398102606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998018190) (lf 118757188632596) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727597867093) (lf 774708755769425936))) (node (node (node (lf 1155205) (lf 7084369458605781860368) (lf 1155205) (lf 1155205)) (node (lf 127554691580040) (lf 1099000914557960212) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718605909) (lf 16375513168) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513900345131228)) (node (node (lf 11745239183) (lf 9298140883638609985564) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 972886377539240006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577798375) (lf 3326229)) (node (node (lf 10134659209) (lf 1116987273641623596) (lf 10134659209) (lf 10134659209)) (node (lf 126457663250566) (lf 134149546344456) (lf 126457663250566) (lf 126457663250566)) (lf 7584211023) (lf 3293533)) (node (node (lf 2214830097) (lf 131948912312404) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020455122562727954) (lf 11006509092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986798647) (lf 92369916264488))) (node (node (node (lf 1122313) (lf 963849491537641488) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 12819152934) (lf 59926403915789) (lf 59926403915789)) (node (lf 778327) (lf 990900775847247928) (lf 778327) (lf 778327)) (lf 2056431)) (node (node (lf 88520417976457) (lf 783718699776720936) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439015923739) (lf 972892974609006674) (lf 32439015923739) (lf 32439015923739)) (lf 132506789404841) (lf 3375405)) (node (node (lf 6107389979) (lf 963865983540953134) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 8560027917512914272268) (lf 58829979639883) (lf 58829979639883)) (lf 62129722695761) (lf 3260781)) (node (node (lf 1351843) (lf 105015306608690) (lf 1351843) (lf 1351843)) (node (lf 51133264076821) (lf 990882084149657636) (lf 51133264076821) (lf 51133264076821)) (lf 66527500640313) (lf 1135002774548742190))) (node (node (node (lf 9597722763) (lf 9150341751067296202780) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 13289119814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1892581) (lf 909835981749305414) (lf 1892581) (lf 1892581)) (lf 8658034753)) (node (node (lf 12013707411) (lf 9298023796645367906344) (lf 12013707411) (lf 12013707411)) (node (lf 1581213) (lf 76974940848136) (lf 1581213) (lf 1581213)) (lf 7181262891) (lf 3522875)) (node (node (lf 10478164980977407000588) (lf 1116992771199860790) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663117) (lf 990868890009927692) (lf 1663117) (lf 1663117)) (lf 7852679251) (lf 3375481)) (node (node (lf 30239724216359) (lf 909801897895477256) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061472918) (lf 127554758180906) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153058410315186392) (lf 10939531348))))) (node (node (node (node (node (lf 90119) (lf 1080981569252753494) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 1004421473286946824) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510288983) (lf 11946033202) (lf 6510288983) (lf 6510288983)) (lf 8389615675)) (node (node (lf 13624270987) (lf 7084324429206577840156) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 778320) (lf 1466419) (lf 1466419)) (node (lf 1990887) (lf 1044946171204337738) (lf 1990887) (lf 1990887)) (lf 17249050865)) (node (node (lf 14161240211) (lf 981877083783987240) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671697289372) (lf 7969624018563054534664) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16040943787) (lf 3473729)) (node (node (lf 10805813389) (lf 927847082797678656) (lf 10805813389) (lf 10805813389)) (node (lf 129757137682572) (lf 8707854071681992327180) (lf 129757137682572) (lf 129757137682572)) (lf 16846332147) (lf 3187075))) (node (node (node (lf 1409359877) (lf 6715371526736136437776) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 14966489108) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733439131) (lf 129755660517446) (lf 121510733439131) (lf 121510733439131)) (lf 14020102025499227553884)) (node (node (lf 11611021453) (lf 8043708243428550230044) (lf 11611021453) (lf 11611021453)) (node (lf 2007205) (lf 108858027065400) (lf 2007205) (lf 2007205)) (lf 15638241445) (lf 3244301)) (node (node (lf 5838659591) (lf 9150368781461153497132) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 91268592222216) (lf 680003) (lf 680003)) (lf 139104396091621) (lf 3260753)) (node (node (lf 1826977) (lf 1135020364117311566) (lf 1826977) (lf 1826977)) (node (lf 62128917192783) (lf 990873288056438804) (lf 62128917192783) (lf 62128917192783)) (lf 13724936101522781798484) (lf 927831143100301328))) (node (node (node (lf 4764803079) (lf 9150449830861283524624) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 891802892548751396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057693) (lf 120960775323736) (lf 68725987057693) (lf 68725987057693)) (lf 1007711)) (node (node (lf 13892706439) (lf 6420241649148895789096) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161190) (lf 1062972120894373958) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577781959) (lf 3490079)) (node (node (lf 14563844233) (lf 8855419034664868462636) (lf 14563844233) (lf 14563844233)) (node (lf 5436399625) (lf 1062924286098538504) (lf 5436399625) (lf 5436399625)) (lf 16175194347) (lf 3473761)) (node (node (lf 6510092321) (lf 981902372954128470) (lf 6510092321) (lf 6510092321)) (node (lf 119861130453138) (lf 129753378816036) (lf 119861130453138) (lf 119861130453138)) (lf 16712130743) (lf 1080958476085461027))) (node (node (node (lf 9731907719) (lf 1134986279256850448) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 990883183862710310) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332555800657) (lf 120952453726264) (lf 53332555800657) (lf 53332555800657)) (lf 2023615)) (node (node (lf 87970662170760) (lf 8855256902879259574312) (lf 87970662170760) (lf 87970662170760)) (node (lf 16845856947) (lf 990910671653404760) (lf 16845856947) (lf 16845856947)) (lf 136905372803241) (lf 3277107)) (node (node (lf 14698111123) (lf 1135002771931168814) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 108861046964236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577380161132188991568) (lf 3441009)) (node (node (lf 24741763391493) (lf 630578720997998600) (lf 24741763391493) (lf 24741763391493)) (node (lf 103367511432038939215052822) (lf 11140726822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775554793) (lf 927843788759089210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1062972116733624328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66526963769429) (lf 13556596792) (lf 66526963769429) (lf 66526963769429)) (lf 16980599003)) (node (node (lf 1155085) (lf 8043555121041219354652) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 14497079384) (lf 12282388627) (lf 12282388627)) (node (lf 1990819) (lf 1044956066809086032) (lf 1990819) (lf 1990819)) (lf 17248952513)) (node (node (lf 46731190509587) (lf 1134999473396285480) (lf 46731190509587) (lf 46731190509587)) (node (lf 516143) (lf 9002641686692668473352) (lf 516143) (lf 516143)) (lf 68727060930667) (lf 3162439)) (node (node (lf 270363) (lf 1116998268757901376) (lf 270363) (lf 270363)) (node (lf 100949364644900102929432590) (lf 93468420816916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243) (lf 3416479))) (node (node (node (lf 2483200005) (lf 8855193839290336739344) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 122605479264276) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224371956933029675162) (lf 127556905664586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085)) (node (node (lf 1140973579) (lf 85768350105628) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 127556167467064) (lf 1499191) (lf 1499191)) (lf 2007269) (lf 3457297)) (node (node (lf 1499287) (lf 9150404810258172526636) (lf 1499287) (lf 1499287)) (node (lf 5839118407) (lf 111059801817096) (lf 5839118407) (lf 5839118407)) (lf 16175177901) (lf 3359063)) (node (node (lf 1237135) (lf 117654187327572) (lf 1237135) (lf 1237135)) (node (lf 6510223377) (lf 91270471270436) (lf 6510223377) (lf 6510223377)) (lf 139104933028069) (lf 774708756574732316))) (node (node (node (lf 11208302727) (lf 9150512881256066826256) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 945846088077295652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16980353243) (lf 127558113624156) (lf 16980353243) (lf 16980353243)) (lf 115457138689183988937637950)) (node (node (lf 18143082815497) (lf 7600833269868454576168) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558569) (lf 972888576562495562) (lf 35737953558569) (lf 35737953558569)) (lf 7047274537) (lf 3260709)) (node (node (lf 118757994446996) (lf 1135001672419639340) (lf 118757994446996) (lf 118757994446996)) (node (lf 7047159889) (lf 6051198665889813790732) (lf 7047159889) (lf 7047159889)) (lf 16040943823) (lf 3162467)) (node (node (lf 1319057) (lf 1135024762163822678) (lf 1319057) (lf 1319057)) (node (lf 51133264076883) (lf 945846087204667428) (lf 51133264076883) (lf 51133264076883)) (lf 16577781943) (lf 864786796906020910))) (node (node (node (lf 92918464454789) (lf 6420223628153316507676) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 12819185706) (lf 25841409253391) (lf 25841409253391)) (node (lf 843877) (lf 1044950569250865208) (lf 843877) (lf 843877)) (lf 2105473)) (node (node (lf 1812111379) (lf 837761896110571560) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 1062972122102333528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1117020816129425576) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 864791190456238134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772377291) (lf 118756651761676) (lf 15772377291) (lf 15772377291)) (lf 1153054011731837160) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 1004392885984198664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804250415303) (lf 990883183661088806) (lf 135804250415303) (lf 135804250415303)) (lf 141303956283609) (lf 963875884313002048)))) (node (node (node (node (lf 1335429) (lf 7084252365015470014480) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1004411577950584844) (lf 1384489) (lf 1384489)) (node (lf 16644776150) (lf 14764703800) (lf 16644776150) (lf 16644776150)) (lf 16846250203)) (node (node (lf 9887580933094851559428) (lf 9297933718055750565916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 15571083368) (lf 133602945163411) (lf 133602945163411)) (lf 7852597349) (lf 3219847)) (node (node (lf 10182981046450943836164) (lf 981877084186689576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 6272631650169745866760) (lf 1564847) (lf 1564847)) (lf 13429788193594314407980) (lf 3244363)) (node (node (lf 221199) (lf 981897974504915022) (lf 221199) (lf 221199)) (node (lf 1071978770998051014) (lf 111060607123476) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9224480056519836713138) (lf 3383707))) (node (node (node (lf 1122437) (lf 8855211853688846254096) (lf 1122437) (lf 1122437)) (node (lf 127554691580068) (lf 990873288258060308) (lf 127554691580068) (lf 127554691580068)) (node (lf 53332555817045) (lf 14764703824) (lf 53332555817045) (lf 53332555817045)) (lf 139104664527069)) (node (node (lf 5301985295) (lf 963856088607408156) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508519) (lf 122608834707526) (lf 65424767508519) (lf 65424767508519)) (lf 7047274535) (lf 3227925)) (node (node (lf 12282159239) (lf 927836087681400876) (lf 12282159239) (lf 12282159239)) (node (lf 127007486173319) (lf 120955406614536) (lf 127007486173319) (lf 127007486173319)) (lf 1957999) (lf 3490139)) (node (node (lf 1826959) (lf 1080983764853276756) (lf 1826959) (lf 1826959)) (node (lf 50033618231379) (lf 11006312484) (lf 50033618231379) (lf 50033618231379)) (lf 1135043461982863588) (lf 864783498371137576))) (node (node (node (lf 11208417415) (lf 1080943082922999824) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 990882084351082532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1826911) (lf 134155988795496) (lf 1826911) (lf 1826911)) (lf 2105567)) (node (node (lf 10035389081661512728584) (lf 8855211866882985787432) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1405189058262908968) (lf 122609640030288) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 8121032745) (lf 3424553)) (node (node (lf 1269787) (lf 837765193840148526) (lf 1269787) (lf 1269787)) (node (lf 12101532535098593296392) (lf 738667308461096972) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 16040714415) (lf 3260777)) (node (node (lf 319523) (lf 9298239996915272777818) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 1098968476816965668) (lf 51132995624981) (lf 51132995624981)) (lf 66528306077785) (lf 95668451147822))) (node (node (node (lf 2885787659) (lf 756690504942682140) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 1062972119015325738) (lf 96218744414351) (lf 96218744414351)) (node (lf 942183) (lf 1062977062656868408) (lf 942183) (lf 942183)) (lf 8658067521)) (node (node (lf 5570453523) (lf 864783493874843688) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 5460866824533992112136) (lf 1532061) (lf 1532061)) (lf 7449976939) (lf 3359035)) (node (node (lf 10477894764999764770828) (lf 1116992771199762486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212746) (lf 134149814779916) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140753663525096) (lf 3309941)) (node (node (lf 15369314469) (lf 74773166489608) (lf 15369314469) (lf 15369314469)) (node (lf 9076798002144061571270) (lf 111062083518506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315284712) (lf 1080977171206242382)))) (node (node (node (node (lf 1335435) (lf 702640713149677584) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 990868890211549196) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398212635) (lf 111063962566726) (lf 51133398212635) (lf 51133398212635)) (lf 2072701)) (node (node (lf 9731940491) (lf 864776895999770652) (lf 9731940491) (lf 9731940491)) (node (lf 2007219) (lf 16376127604) (lf 2007219) (lf 2007219)) (lf 7852564517) (lf 3318163)) (node (node (lf 10537312389) (lf 9150666016837537234984) (lf 10537312389) (lf 10537312389)) (node (lf 1441222253865320480) (lf 738665111048454152) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16175177963) (lf 3359055)) (node (node (lf 1319067) (lf 981897974907617358) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 120956211920916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 112434676557187077582389332) (lf 783715955024183312))) (node (node (node (lf 11074183301) (lf 819734302656217104) (lf 11074183301) (lf 11074183301)) (node (lf 127554691563656) (lf 1004393987374891044) (lf 127554691563656) (lf 127554691563656)) (node (lf 51133398294557) (lf 120960372670546) (lf 51133398294557) (lf 51133398294557)) (lf 1056887)) (node (node (lf 13892722831) (lf 1080949679992864796) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1004421477447696454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638257863) (lf 3391773)) (node (node (lf 14563860629) (lf 963864884700430380) (lf 14563860629) (lf 14563860629)) (node (lf 126458200121478) (lf 7969885227341442498568) (lf 126458200121478) (lf 126458200121478)) (lf 7584210991) (lf 3318163)) (node (node (lf 4362346525) (lf 136347495694420) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222074355730) (lf 115459727441956) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 7986667575) (lf 1080956277062172707))) (node (node (node (lf 22541129293831) (lf 981863890047156240) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351139264859291660) (lf 122606687027238) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 778319) (lf 1062958370958917688) (lf 778319) (lf 778319)) (lf 2056415)) (node (node (lf 720655664502898824) (lf 783718700582027304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949035) (lf 1004421478253002834) (lf 67623924949035) (lf 67623924949035)) (lf 136904835915945) (lf 3457325)) (node (node (lf 10537361555) (lf 981880382318870574) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519692063694914) (lf 93467883945996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 13577380161132323242088) (lf 3309933)) (node (node (lf 1368227) (lf 12818571320) (lf 1368227) (lf 1368227)) (node (lf 64327403610133) (lf 1044925280483409956) (lf 64327403610133) (lf 64327403610133)) (lf 113643749955258445950943320) (lf 864791194952532022))) (node (node (node (lf 10403029131) (lf 9297915703657241051164) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 14966898758) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925349) (lf 972886377069412422) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 14161191059) (lf 927833887852838952) (lf 14161191059) (lf 14161191059)) (node (lf 2072769) (lf 7305541231908302716936) (lf 2072769) (lf 2072769)) (lf 16040960235) (lf 3350935)) (node (node (lf 10478164982626875768844) (lf 102261024522298) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15906463885) (lf 1044912086343680012) (lf 15906463885) (lf 15906463885)) (lf 7852679219) (lf 3408249)) (node (node (lf 88859811084653856798556166) (lf 1004413776705437704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798001593970114710) (lf 129753781469226) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410180968664) (lf 6443139139))))))
set_option maxRecDepth 524288 in
private def p21495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c35846d38dfe1b4a356c6ff0d591bae37f86ea801f1cfc007473d8e7e1cf2355c73f0d551d8e3b587688e471dac39147138ed61c4a36fc76b0dbd1cc63c187308e231e0c38847538f1e1e3237cc78f0df11d3e3cb874e8d3b1e5c34e47358f2e1cd2397c7970e5d1c7e3cb871e8def1e5c37b46ed8f2e1bb23a8c7630ee91cee3b1873a8deb1d8c37a47398ef61ce238bc77b0e2d1a9e3bd86a68de71e24379447b8f0e11ea349c7870d251ca63c387288c9f1e64327474f8f2a193a23dc74f08f51b1e3a9847a8d8b1d4423d419d8d8e067234ec6c50339003e34e800e8d331a6400746938d26003a170c30b05c10b8e18582e2884b116c212442188b610821f3c45d07cd0e3e22f838e86c30c941b04365864a0d921afc32506bd0ef619383bc88d311642344d71838e35c26a2c1df1a8934962318d249a9b07846a64d13838a344a64ac683192936260e98d16999b12746664577862e15da6c3c4a5065509fe18b827e850b0c5c142439f88ca0e7a125c1e10495093e0f0824e849b0784126442b88c210aa1ccc46507310e5e2328396873b11941ce42c7862a0b1a165c31505950b3618a82cc85df0c4c177421383be084a107c1df041d08560ef821484a30784128420d83be08321ffc46307fd0ff623183fc87f7118c1fd42c5862a0b12164c31505910a660f1829884a7078412943f788c60fda1fcc46307f136162a58c9e88671184219442f88c210ba216c461085910c623084309a6307846984cbf88c632fa665c3151995360e2a685749b03039c02982108d771cfc35d81148daf1e0c36b46ef8f061bba6bfc053037135f62a6856e9af7073c0734d799a3a1dda6bbc4c9098217da13dc66d04f606e21a0c05b09960d02305c1e30c22182c14c4d75818a03040104d73862a171c09782c89ae3116434184689adf11146a74d6d862e02f42bb4d6b837e35a60ac81789acf05ac05c81b89acb128427746c38e1a1b0a6a7c1c71a9d0ede0ae8609076e10826b1c1cf029511b622c846c9ac300dc1954d5f88c6105a6aec4c109dd356e2a485470921346618a812f0589177e22c867b1a32177c6acc7450f031e0c3c04d5788b2070422284689a3712c468d4d558b2a04241e44d53887e11144e94d518d0e33b46a084909a9f1164341846919ea01ba6a6c50b0921352e0cf81a9029535260d381b30295351e07f83ca94a3296452883cf14a9351602782129a87118423183c49a831324262866c8513076c1444d3f8392052a69ec0ff079133b63438cec8d471cfc3514d3b839e054a69cc12f059534de25f833c9a6b077c260820e9a6702cc13a4d318a1602341284283862e0a0a697c27f1a5b15542a884909a572cb40688b649a53196c32885fc9a4f19cc3124d2582620fea691c19f0352054a690c0f3005e0f646608d1f9976045268ec73f0d751af637f86bc9a37010c0fc461d890a121c30e4ca18996328268cc40f08d1345e05e80e4863f19d418481c7063d345633b831c9a27116433f83b308d5344603b8ce09a1f15fc1ef80f1022a0a24686c0e90d691b9667f86850cd905561ef811481d31e1c37240e381d2068c07140e1817e03820a8c1510342055215ec30d0579342e25381f8992b0c2464a42978042329c14b82c89a1300ec0fc4d078e021b863cb86e09a0b1d0c35fc78f0d7d340e0e88d018262054a656c67f08b214f41c78565195a1c7a67fc60d0c16124267ec1d3017a039a67dcbbd17ce086c59841f983ba07e2108c1df042132860ef8ca086430c441904cf98a7e15921cdc46501920e6a67bc459038e32542358cf58e121d263a5874899e700e407c802099e304bc0e8815299df0c4c30c8ced8a8e19b2675c49903dd1a8636587890d4117fe2a685728bf717fc32985fa99d31a1c31e4ce78eb61b32672c51308f2169a671c6210a31338601280d10131337e23d87590f0e1d3a66ec62107c2169a666c1d5005a333266dc25d19b3157466bc4f90a29335627d825b0a29334e0e4814e830302ac0c081850371334617481b88eb71dec3ad4ccf830e0374055469b8d361dd42d34ccd84ba07c2665c5d102760b22664c07f19911c5638a87870d91332603e8cc7828604f40dc4cc58ad615a43364cc387b203cc08b4cc1893e07c265fc5d102760fea65ec11719771b3c35cc7630d711a9638a87870d4932e62f385ed0cd902760ba809c996f152c2b94cb5834606841418663059515de2a682828a37020405545178bd617cc33644718a3611c428b45718ae219542bb40fb89f2146207cc0fb01f206e2659c6e50f0e1dc21cdc55707350a0618b8280995711942ab839e800b01640104001800a00046554cb1825e052a657c465073532b63cb87648e1f1e1c38a46958d2a1c3a36cc7870db11d5609881b88e5b1a6c39646978d2e1d52373c69b0dcd32ae27c83628e371c543c3875884fb0c5c13e469f8d3e1c6a36ac7870da932a63a386af8ed61aba09cc13502720082653c13702660082095c12d02560082652c0b301ad328e2b984a10ae9328602d8212993f11841b4839a993b1bdc3cb878a80df0c2418f406980d201bc0104bff96be09745ff4bb396aa2f1c12d8bb2993709745bb4c99839204bc0a941ed83aa07b264bc05300ae06e25a7cc97193200940148b4e9933325c588802d15ed325e013802b005e2be264ac1c70639) (ReplayFast.packedGroup 6 0x39663478dd69caf1a2c273856e8b1f164c2c746278c0e189a399c02f03d11cbe0d48432829b04c40a647238ca6198c2b74641816a1ccc39787230e820e3c3208e448d431a840f740058372040c0024e5582da186c2174e1f8cea387a0b0c0b9017600820afc16102be394e0368067004139460ac8e4f8c0e0b82726c675087211aa723c6831c89380e0e283a91c0539160e283af08d936260e98e4499fb090c6f8420583a602f4102886905011546223817a840b074c05e8d890102154410281e10642194c17882fb04a212147238cfc9c97111c4874e49844a2f12723c031009e39046a24e458d1a0c82721cb2d183208a45db4e41994e008414782c88aa30bc417d855099e702040f08cf2840b074c19083111b12020405e8655050601cc102865703c2028c01080f91c7f04ac0a54e3d888210fc4e04d979b2e11a271dcb7304ba2f12690cb6504ba2eda2efc59d0bbd252669089490876225a690c439088e223a269c4d31a4138e65e08c4b04ba2dba64dc13b07fd26a63028db8820f2f2464d8c588207041c08181b890d31954190484f909e0e941d889a8909f21a41d1884e9c6f058c1b784309c6b155c064839c9c67095c52142bd82520af2718c2e31b3601ba717c2e31b371be438146df81021b76282824e84bf14fc121825f0dba1b7c370870704e6064c6d14765838e366a279c74f0ec913c6278847d09e538b667c8ca901a938ae01880aa9c2f155c70b42cd84fa06bc1664e298a120942713c6050c4d1bee37d81789c4b1c8c3a34e2382760ff2710c13107f932d62218cb49c3f11a466e86249c3b090436d4db98cea36e270dcd750505385e0648282857b16fc15e4d31873634c436d437186e205ac2184de586d2385a390cde50e4138660b381b89c2f194432a8e158862383e0d58cae9b830c8432986551c1d338e6e0817a8df71b0437d4cb58a220ecc33a8d1319c61d1c3228cb49c2700e4055442385c6384c211412586161bdc34e82e1024a0a1c1644e138dfe1bea708c1ab086137de1c7838d096a37dc1b24e0f84060a0c0d782ca9a1f132c02d833e8db70324687400f801e1b6a14bc2970469383605280e0809b00cc02680209c1733742344e098356039a6d8c60f1b6136460e38d90852f039c11f80bb09ba085424885cb052d381e037817b1c0b1b043844e03816a03526f4c54b1bd1380609883fe9bff057c0b080208ecb1d942b146ad8d5a1d826fec6771b3d37ee2e4866c8b1f163c33646978d2e1b2a6fcc7090e9211b26fbc69f0d8937d634986c903e137ce33b806e99f3111c33a846a84471d1c3b186af0e821b84059853f19f20c3c11180d69be3056430382e29bdf14141264ded895e0caa3aac4630ea937ae33b8de69bd31a3c2ba4de780de189c389c7530e05047e38987468237047c08d80209bcb1cc41f34de382c636c2671c67f19c6344a6f0c35b0719370e3408dc28aa309f4141855104a1377e654846c9bbb06bc0a54ddb816e0e3a6ccc4471b31376630d84329baf07441904d9983820ecc04a8d131b321d1c0cb86af01a914ae29584909bab101c1978dd38b7e04a41f345bd8a5e15c22a1c60702b20c2c2238675038211643a087430dee1afc3a982e305c205e40bd86270c4a329403b84fb0afe03c428a87590db203a423d8247051216f42a1874e9ba301cc6e7c1cf01bd37361d98d909b9704bc1644dc9816a0e3c1a685649b8f02cc6cfc06f1b3e03526e2c0bb01cd370e6d2876f0ac5370636187929b7f09041354dbd809e08426ddc54b017e32dc072837f195d36e6671846a9b6f13041084db580c6035a6d9c605084536c61b484309b5f127412e8ccd19ce14626ccc1c11b3136b61b4839a9b5702fc05280e49b530da46d3c16d0c3610c22b3c0a701c915862b386410ac136960df8da38d0201ba6d0c0bf01c9367e35887089b3b02f41404d9b8d0601ba6cccd131b2f34140bd4d958a5a32da6c9c0bd1a213646341806f19ea11aa6c7c0bf1b09363625184ee9b171d8c2b24d6782b205ea6a8c53d1a730cbc1c7476f8e161dba699cd1508d934be02680749a4314f42b24d158e921db2688c54d0501343e2ab828099ef129425f84ee99db035c359c6b30ac91086302842099d706bc0a94ce38c4e33763a98742999f088c5e241cd839a0c82026c04b009a06e2327c19d0c9d1ace359876e998319d42238468996b1d8c2b14cad8a9a09fa37ec6fd0e993296312849b0c4d1e660ef8d5084f70c5c13d41818072060214bc315052d177e20785de8f2f0c5469c4795862e34ba0edc1db1a1d05560138154813b00ac04e478f893633723c6c49b19c51e261848cf68f0f0e9c656478388c2359a1dbc45b076d18363068cec861f0c3c699477b861234523bac1d51a411dae12d8d108ed3069465a474b805e330239fc1d519d51cde0188cce83d307540f44273861e09ca124c1d90491091e0ec824686cf0c941b3470d83863292235c45908d50afe18682be8403075c10041ff83ae07fa13ac30f04e909c6187827086c70c941b142c1861a0b020f7c1d503dd07ae0ea81ea83e307540f8428b83b60a2a18ec30906390c6e184831a86630c8c19843bb864e0eea1dfc327077d108e22d8422871b117c1c6470b8e1a1c2a37ec70d0df91ace38686b2833b1d2c0ce46c18e961b02392c74b0e491bfe3a587368d63)) (q (ReplayFast.packedGroup 6 0x754231846108ca08fc48388ff120a07bc1dc86c908f613d41ae8757150128be0868f08941f13344e48a170682283c53683d1144f3bfc5324a0f899a27243b589ef007237b24fdc0110655275e65d8e8e82231b4468e811087a703cc1e98114928f0f642d2447781e60f6408a446f9cd607ba1e7c4b5096e13344fd8a65145e1dac4f78a3b068211bc1e78a4088df12dc25a8a3b0682283c2668a2f128e275c11389c90ed627bc01c846f08ee0df45308ded14da289c3b887790e521b4c0f78003077a106c520c38314d128ee2668a2f142e2722517c1b3034e27ec086814e8683118c2328a6306822aea513c46f08ee3b024fdc9fb0cca195c2668d491abe284673385f693f712dc25a84b3028e27c45088353156d27c6231846513f60d044f84a1188c6119419c4a0f88c61194554834114bd280e1148e9693df118c2328a1093af118c2328a0293430204127475788c21194041837689b316943ab84d8928f0a9451348c593ae23123b5c9a106f6289c507894713422a5c3348657145e0de452c8a170ed62954528856d149a157423389bc8ed72a5c77e8a4109f6096c24a8a4d1d3e1d7c355876b13dd167e310859e945f12c401f832a941f2a5c50789a0928f268454b8a2f128e283e51d8ef9158e0d341a48a0f028e2bba4a3ca2714e2268477e8a2f148a2a5c0f2808f0cd2195c2b7826b128e285c546494783aa12644a38ef914fd251e27d84b515120c9c23184610aba337c4a083b9128d275e4eb843b13b529c64d08efd14e1291612e825714ed28be1bd89a1934229141c0802d152e12645408a9d04ba333427c8079145d27be4f78e6d1dfd2ad62588d6094933bd453f4a4593920a945224a3f87161d643878eda945f118436886cd0d561d6c04d8519145705c430f8454940f14141284a03896e12d44ffca3f068229224f5c1c70d060c7467a8d70934326844e448b3916626e24e4c9c9152d22ce4df843b11652726517834514563bd41a989ea878f118c23083c693433c3454989ff140e3bfc50b8a970cae19942fa89a1142e272420d83550692280c77a8aba9393118c23089d3080e27224d0c46108ca2b7c20d89d313420e8456c4a0795263c344ff8a17152e2ad456885d7152e281c77a8abf068a2b62568c46308c22bc4572841b0826102c4e34ab58baa357a4ffca9713fe3bfc56849ff86aa0d244ff8ef5156929862318465096e12d4530834115692b261d480b5038a377c06b441f883e10743274a6588c611945328341157d29b6231846514da0d045644eff8cae199477f4f0f80822b0e255832a94d3118c23284b7096a29a41a08ac29e1b39ec5134f0b8a0a14d2353c6a7012d3c262578d611a913c1e24c802d03e11cfe113873e9ab335642f24f058afe169a6a1c4f908360d7a1e3c3c71a860054781c48106553bd623184651de93c061d389b69dff17dc6af46a981361aa435c8118916b118445a89bb0876270277ec46108ca023428583769df700640554ef988c6118423283390676121400c83769def0b2416582911b1708242484d138cfe0ecc6898d159a2a1592575cd8b0e0d1c4e3898624940f118c503840b082610444d74a0795d6281c1a98ad88eaf1d443ab4a1788c6118407f83c69423285c1a08a109deb014419d4ef3916a22b621c88ac9bcf19dc3028de69de3077c0ee82369ddf1a2c2fe4d0d81e215fc08a8d0d051507fe02481fe8e9709743a54b2b84ae2caa776c47907793bae6668ea180f213e47504ee9997a3332773c71d0e1e1b4c3ac81ed0a2a085c2ad84ec9dcb1884771c4710ec21b4c6664cdf99be3a7a770c26b05ea094a76fc07901313b760b184329db701e427c83629db309743ba4d1f9a3e333264dc5d119353b5e341846a9dab127c2bf81ef051203a43644ed3837e381a768c4fb0a313b3e38587849d9b19f418e4ecb88fe3b2624585b69bfb070c6fe4ec78536290a762c6930d693b0e1ec80f31a3d3b062ec85a49d7f09740f64eb780f2106c1b24ea999ce145252eca5d1d6e3aa453e834515093ade75b8a949d7b0e1454c4ebb8b120f2275cc4a306553ade18a8a5d062e130410a80111b0d3ad624582529d6717c42744eb18baa13a2757c6a300c93a961898315062e0934752824a92ef0b3c4bb4d3d8b1234f234bc69709b13ab603b80989d57142c04682529d2f00a439f4d7989fa0d8a0aac0f11d2e35e40aa4e97892e3a5a73bc0f11ced3a5e2bf8e969d530c5418b8ea78996016c10a4ea5890a006410a4ea3893a07c467380fa9d431b2436886cd0e1e1aac3ad836301320eac28a4e9580f23a5274fc55d0a293a761f48e9b80a20cfa74cc07b09fa0d9274bc5d707be169274ac6d11d271aac04d45a18d9e1d442d04e918b1216da747c02f02293a3618983151d1704242ca82989b7f023c6df4e898082361a73ece7d01313a1e0d881a502953a1618983171cf13a0e02184b1065537be18983171bdd1aee2bf80f10d760b4473f4e819af2045235dc2890d761ba273fc1151af2169273ec6a70d9939ee0208dec9cf302041254e77822a32ec39f4e75805e045465d81ee9ce70fa469e4e7187d239be25f833e9cdb00cc6f64e6b8ea21b3a734c0410655399e2578d609ccb15fc2d24e63894a3582730c315062e397e027820c86170c2c303874e9cbb1a046cfc1c31b3d396e0f081df04fd) (q (ReplayFast.packedGroup 6 0x3d8431d4b4380e62d0c1528f3d1ac52d0e7368f510146027c331823503be382410381cf16853e262ca8f609f0f12740f74f85839e36aa31dc63b05593e0e5de825d16d53e065e28bfd04b231525facbb904b22fd268ac67f1a292bae3408aeb1b493dfe0ac8ed29b5736ac0a54f7d9d8a134468a4f7b89a215927bcc15b087627227bbcb730bb22dda7bac6810ac53dce60a8c490bb231327b8c1c71edf1a0c2368cf50ec93db636081769ed719543318f698b6217da7b3c5b10bf13c961b483988abf1a042af8ef78ede368a6c5cf351ded04ee79a813b05963c946c54c7f98fe0a6237eca810dfa37c21abc66b0cd2141c1298357010a06e270fc59d081e110c70f4049809208027b2ceab04d53d8e63f80209aff08fc11b806b04292d0e3358669168635fc10a4f6182120f2a7afc1211a7d3bf617a8efc9ebb16ec16885e49eb7071433d83af1ab13c4e1d088509c7f0a442cb4e0b8cba198c7894c8d8212326a642c4471c1531fe3358669020238fa1abc08918fd047e08f83568ab312242468558969702fc1cc45e58cfa17925a1c0571e992cfe5a18b4b06a60d1459f4b4b96960d1c6424207840e390263fc50704a52d0e5a18c8d069a31fa7acc4a31e590686261833881bf068406f4f3d83423cf27abc1e103ba09aa7aac1f3047d3d4e05380e29ea312ec26282389e9b19ac32e86690caa3d32668c07f00fa06e2415c66b0cd23d2478a8cd08b7320b41d0882a87cf015419e419b8b720cbc0cd83e6922b246c20389149e9f02240dc4f4d9a82085279fc12b1e7e0082704c19f1c113d2e0d582ee9e77068479d4469888e11a42a84f498a0e09327a3c29b047d0b360f081df03c60b327a1c3a1065e3d0c2364f45897613b27a1ce251bb51c861d78832816f02dc1d087209e830e142b84f3f823a052a6d5cdab02a13cae0ef81dd04691dee3bd8ecf1e5507e668481f9006a038a09bc2c9058e04dc1084f3d835e039a79dc1af01c93ce6296863c9b5704c420b41cb839636aa79bc4ff0a693cd60ef81e3058d3cce28389a09e630c2c303878b0c493cbe25d84ea8df7112472881590df53cb625d84e8948b154c5224f2b8ce216742f14f2784063c9a794c13100e6105469d4f2785220b1a6e0c1e30b2a12423b4cdc104061da2792c29105913c8e1688dde9e4304bc69d4f1f8522372a4a1cf1f129a101c4a14f1f8826102c49f4e1989a238626e3c1e103be371a09cc13907f93c7617888ca9e37195433185b30bed3c66098841507f93c5e0b1818c902f070440b4833874220ca09ac3fd026a0fda78ac085049d3c4e21981a907fd1c8609487209c17382c3134721865e16fc390435989ae0d626c0cdbd1b013c46172824c9e1b14a42b84eff851a332a234cd0508d13bf614c82ac92630bc44984efb8cea110c23447218e420e3a77cc44713d504d609a83ca9de7080c11b4eed8382359a774c4310856059c1e44ec58cfe11b20cdc19b071d1a8635080649c7f04140dc4b47890638fa376c6ed168d0b2e09d82ca9c4f0eb441a4c83805200b458646ed869a320a0ffc4b903fd0afe37682be99c70e9c46a471582b6338c713417f8e2a0d920bec17d031e05fa760c33d018a09f275fc43308a925d64e1898d05a225d275bc2e50559239e47c82d111cd3a7e417882b1d2f0e9c4164e7780ae084a71dc07f1c7539b605e8d7a9cd7016c10845e5863a3b3c2f24e4980b20fc419f4e3d80223bea71dc183015538360e38e0c9c47388c467411f823e11b271bc2e904a1388e19788d29c33135c46b40df835e037a706c6831bf23252703c1d3064135662098d5908d9378e10187969bbf16ec2f24dcd80a234da6e4c1cf01c9371e05e827c9a3f347c46b4db19d8a045a6a8c0510679347e26888d899f3045c005809a99bf03c44824a498762292266dc02d1dd133660168d1e997b125c7604cbb893a336a2cfc49b0b3d26a621c89a88c830e943204bdb805e39da578ce3b18a915460e0855095df070c6e34a638976298a4f7c43b13dd2b960168ebe95bf00bc0f7474b83aa1d2a568c49519b12b1e21d8e3c957f07440a54abb87463542554c1c51b992a763478320840f04dc1034a8d88a238da544c1bf1be52a060e08cf894ff113c6d846df88a2378a119c0350465099e13386de94ef067c0d580e494e317447114a6d897612f43364a6988d638941c74a658ae2268e1c280e2846708cc6854863835206840c6484d909a218c1d283b11345218e426884b0746218a531c4ff09421242426c3af075a0e844264a6189860cf252fc0550371081e10382ca845708ac7244a59986a2cd40688b6e94ab2f7c1a38bda94a3119405f81b88e731ce43954a4d88b211744e64a498a7a02d438487070d621c943b18dc901ad29162a78490948319746574a3b83821a0c70347898d061e22517c0b5075614f41c74a278b1616da507c08104a11e0e0e787831ca6118470c49ff8d1a375a2b3c0bf03a6159a4f8c1cb1c1927be0ad8906939307040bc4907838205ea482c57f051123fe0c4808104c6384a3b5c02f197a07ba3abc4af099a28bc73489c8879f3bcc45743b9933626f41d48856845f08bc03a435d88363bb475b434186823a0c231846513fd0d061a08a4913e213341aa8a2686830f1c1a08a4913e208a424c83cf099a28bc3b58a0f13de0c9c4f8802903ca) (ReplayFast.packedGroup 6 0xcc4562400d95aa3fec38e87190e1e1b4c396873b0eb20034571832915e60e1c3108ffd01f60f8412a8259147229d46a38da7141d0ca61c18ccd1441003622d845d0afa0eec1df83d901ee28e414e8aa4800712c4249834506a60d3c19483b50e72000c4fe8ad314962b3c1c18a191db2051c51640038afa0c9c22d845d09f23fec38e87190d3e1b4c39683bb077e0f6400680030d8a133c7c389ed1446294a1dac55d096211fc249847d13ea0ed451a8ffb0e361c3c3108759143632ec1c18a1513ce3a7450e4a3593fa2b3c74e8ab28e3713e47fd871b0a25286e5048ac115ce3a6a1dac55d159a2ae427c8ffb1dca1c3c1cd875919762b442898a1b04aa09643108383134229ca194c34f06a60d141be8a5708fa12c44fa848109260ca41bc83b493eb27b45238a531d3a293a1dac55d146a3b941b483b50afe27d474d8ae71dc62b747c48aa293eb28047c489f49dcb0ce46a88a0507d2280251aca151582097477243b5876a281450083e907890ed62ae80511d362b9c7718a1d15ba09740168d47076a28d43a8878e9dc718842ae83e9143609747714ae795c20fa45734a5786fa15741a983450962120c249847d08b611742be83290e720de450f8a5714122b0412e802d00a235441da836d0e5a3ffc01050018d1615b27ffc0eb077d0d8622f845b06c13ff622d84591ff90eee22d845d0afa0eea39cc45b08ba15f41ea8fff0e720eea7ffc45b08b218841ea844a9ffb18842254a23828e288a041c07d010632ba7fdc45f08b613e41af4727844e2b7a1b0c07906c10ed622f84590d9e1c9c0f683b5042e032c03a40ff81fe0082781cf031a8d3fe62e28d248b07160c1444fd7882a3f5a117c447155100d601a804f045d3d267a48eab195d3fde2d585af148914ae18a85c70cd91486290852a9fe7016c7f94ff589c2136c2484c97992e08527f9c4cb06793fc62e683fc9c530bac7144feb8a9a15dc7f5827e9fdf121423f84ee8183006406082130aed3fb62c8858d0cd93fae06082509fd313041094c9d8ce2181c6f88c9d0c493f9e2c385850cd905ee0de809502f536d60e183a51b693f9634585fe9fc712842744fe18b8617042484fdf8d1a073276dc53d0756158a676c1c3016a1a0429e83ab19d91a9676f86a51db53f6e33f8fda9fbb1a1431e4fdb838a0ecc2364fd987ea016419f4fd78b8a0ff27d8c03d1b0d3eb67d68fb1044e08845d74fd587aa2e92263c4c70cd93f4e53684e89fa33eec2784fcf898208d27e6cac3070d3f2e60d86211839066e205819a9f93343c1418557034135d672d80211aea013c1414fc783be0a127e2c47d06553f0e02a833a9ef7070c0374a4983861a04524806e8ecf19e47bd419b8a7a19e426885650ece1db4398819a822300bc08881ee9f830f5c619419b8e4a066a764c4a91d9214d27dfc47d1f7b3ebc1cb4fbb846a3ee626084e887cf121c1f34fb788fa121429a4fb580ea012c028839c9f670eac72e4fad98323eb45db4faf867e01546574f8d80a201d27c5c90d09a2242a7bec5010a693dae32e86510add38c633c83ad1ef937e633e81c7192a104c6fc4da38cba19442b9427389c2136c67f418f84861a0429f818f04e6064c0cb8e30831f1b8c37086f90e020b8c0c78da29ec713742718cfe8eaf1d5c54b41198d1615d2089c1190006044a793c4bf09d93c7e25d8eb29dcf2f145de8345177139ae4e889db088222fa2acc3030ab1376e2e58f26968715146ed4ae5893a2b92546c5cb1e3d0b2e2e882ca94a3132c735463b8c2e2a322dac49d1dcd107e22d841e8ab33e345a1866b0cd2198c31d8f630ab212ec11984f109de15342418fa90f2e073c0368a5101b616d404f80f91ca529460e78f3b01ca053c08e81608ab3073c7b5863b1f5e3e3433586690ae23cec53b80e5029e294405c80bd023a15640264f6b9f5e3e3432e865507063e2c6b0463b9f1a398c31d4d159a2a3b1231dcfaf1f1a2d0c32e86550cc63dac0e78e671a3618f46b08383089e11f424080e50c7602fc1f389149f632fa410c8bc49f5f31fc7c64f678ad23d9a63fc4ab1ac116d624085b5055a0be463f4fad843a2f925ffc4c309212ec6110822717612fbe5f78c73043a2f425d9cf730bb6177462b498997662c5c5ff825716e9227e4c5889f087626227d5cc4f068a308a7d4c04f1f31338e67188d6812f05d408b800b012d3e9e5de8c39043a2f9a471c2d111c525be4b7897d859e0b544be44c5898a083a7d2ce2112213e8e46688d905a2232258bcbb304b22ffa57dcafb04b6097458b4ce399c6233a3b7c76f1b4525be4ca82d312dd3e8647b88e505a2246a7bac4d709aa270a3b7c76f1ee935e603d8d789f1b3e340714f9f8256358a494c2d505a624a2593c225164d3e761c1863c9f37127c62c4f99898a0842233c46708953e5e2ae8b3a9c872fec12c8c4a999f333c59c8f971631333e7218ccf175d390e114821b17d108ae721822b1672089c58c4f97845208745934f958afa169a7c9cb3b163209645944f9185aa17927c7cc3b04b22fe27c6c3850cba195401e838306563e2e2da863c9ecf12ec25084ec9c033cf470480e714a20f9a48ace01082d239e473891e92232454205841312212bee57d825915f12cae5868b2b16493d8e32a86631ecd3d8609581529ea3078c7b14b4380e62d0c071463b9a8e)))) (q (q (ReplayFast.packedGroup 6 0x115c2ce841113aa278c3438fec8bcb116422d89d109da0ec442f80a30bc917d61bc87188bcb116422d880900d2038a229c45b08b211744e383ef07e6117c4cf800500f6000c32a854b13a20ec44da885f08a63d147948f2c88a7116c22c85f515d210444e943ef88b2116c22f899f08ba271c00283ef073a198c71043ef88b2116c404845f133e11744e38005000606bc7f883fd0cc617241cb836786d61242002c45f08b6117422c8367000a271c4cf83ef07d20e5c5a5854b10be0ec44e843ef86ce117c22d8459000a267c404845d138e279403d80031542115c07083ef066a0ccc37d8caf0356068c0da80bf0186217c1d889d108a6179467f873a88a7117c22d8459133e1c6c195803d031a114c1c089d50b3a274c3458cb68e37116c22c880902351b1657183d90d891bee22c800508b6117c4cf80030a9627441d8885f0df622e46b089f08df7116c22c800508be267c2a589d10762217c4f2807b00062a840b885590bcb116c22c88b913aa1154224871b0e3103861cb83990cc606bc1ff40058bca0d9c001845d08b2001407086fb0e5a273c40889f48e5b17941b3872d089e1e62396c3670bca001407086fb0a96154c335845d08b20fa474e89cb076221740e78e008df7117422c8caf072e06ac1f48a7f139d038600285e506ce000c22c842701c232bc39c81ab1022183c21940e186ce197421985e5000a109c39683950cd60cd41f8842d08b21bec1d8844f10ce204407046fb86ce17942a58005085a116422789da884f10b422e8459089e273a002c5e513ca0d9c001819508ba11640028777084e201420b8983101e198c32e85530a96291476e84331396165c45b81a903560ec4143839910ba1bec74d810d1ac5203e65783970356031c219833f0cb6194425f85f6884f0d9c550800313ca17942ce8459084e203c39c442793ca1794550859d06ce0014396865d10ca10cc1ca866b066a0fc422c83b1084e0384407c415101d03860b3816b033e0084051878301c121962a58459082a2762213c459082a2192002caa1000601ec1b389e50bca285422c800507d20f041cb8b4b0a9629143d483b11019001622e8459000a01561cb8b4b0a9621741d889ca800b116422e84171aaa35cc4bc8d0f000a12fc5528ab1056229aa002c45d08b220142138457067e004400c8055195e361433589cb000a0ec40e7885c942b065422e84591b4e1c64216879907d2343c25f8805082e260c74e8fd90d2a17ac3cb8f5f0862352c4bc88b7021a112437d8aad0562299a3ccc39707321974708442d885610b432e8e0e8bcb117c22c845d133a2a844f285e5134e167420a89a48eef05b46ec45e586ce01ec0018aa1089e116422f860f08ba2674200864b08ae0654215843107d60f040d684150eee269417f89871eba17944b882d505962404104879909d127de3fe89c10e72183c52283c1089e10aa4f2c45b08b226d422f84591332000c1b389e508b227dc3fe873893ef152c32e866300060d9c4f284590ffa26f452283b10782215470584330b2e02fc19a819f02d63d440518d6101c127d61e08a4493cb117422c89ae8e730e5c65783e9066606ac34a84328e5b382c1cb46958c26185c24844298a9632ba1b3c45f08ba0d9c34a872c86cf27d439c872d06d20dbc1bc80031542117c22b84590fea26942f98999085227941b3871b95c20f647448a368853117c22c872d06d226644fa800315420f541f0871a86cf10a41e0836693eb1cb41b4837900f6000c3bb8aa08e731cb41b4837900f6000c55087390eef117c22c871913311ce6001872d06de116422f83690fea0cc42ea837900f62a8439c89a70c1e0bfc4c38777122a0f0424889f509e21a1c79c49f588b2117c3fa8331027613744b8884d05a201cc553834713ed1dde200845f032a11647f987971eba25c239dc6870cd91ce622c836908be16744cc472d86f201ec0018aa108b61164396871913691cb622d8459136a116422d8aa10e5a274c2ce89d508be267c1bc840100f6000c17f89930e72274479684e9076212fc42f80bf07391ce622c845b1012192c0ca852d0d0e18f47b18f91122d1cb620a869e8e37358474489e914620d1c1f48a288e332bcc1f086c59cd228e234fc45b08ba11644e3469588b20da44ce45198da62b92267cf2d09d212fc1ce444d8cc60e441ff43bb88b60ed622c89b486cf29b42484331897a172424840fb81d639d203dc0fb00f62a8424b80031ac20e0c195837900460104021833106a627f44f489ed04ba3a843a540fb81f6000c6b0836681f70d4c0018aa1076a0f846b080fa876b2a8424b807b0aba18847fe873b0e7a1d743bb8ce4865335844fc407b80f60e141c0837b00060ca46b08aa106ce0f841a980fa86cf0d4c504432980063584194833186a6279a194cd6106520d841a989fc8653358438c873b06a628246b0845b08b211340ba80fb9cd227a204cc03d065501ee0018d6106a62832006c45f08b601ec27e836680072a8400184ab1535000e25584b1094a120423f849308fa116c22c800314b6026457483510686282c5628d51001a0de41b48af307b626d204cc4b1094a000c52d84ab090211fc249845f08ba00341be837914422bcc12e802d0e7218845718ccd0d921b4436686950d561cf43ad8ffd0a3211c41f08475076228e404c8e73000e) (q (ReplayFast.packedGroup 6 0xe443bf8753001a000c2cc864708b6190c22c836713a20ccc344862313a90d9e343836713a90e4600185990c96190c2f1834f0bc10d9e3bf87530c450cce22d845908ba271c10285d5001a000c2ad83b109a21a4442f862f017e2bd41fb84a309d10ca600185990c960654321855d07e10816006869f026a195422d84591012274c34589d1084e0ec442f80bf07ee0d9c6574135826a000c2c4800d0ca6116c22e8459138e349422c813508b6003400184810c96065410289d10762399c42f832b007a038a102c5ef0d0e1a3c4c989d513a610044da8a8d12f60b443bd414d8f0a1c2c76641358006162400686550ca20da4070c397072632ba006c0030c8e065422c8135040a0ccc21a814d0902161c2c4858506520e6c07083bb0b920e4c1fd8caf13ee152c4de8f1f0762003442a84d10aba26fc6f58d8913150ca609a845b08b20da44da414d840a04d422c8395029a1ff42138a4506d21ce20a6c427040a0e5409a845708b21ff45228329029a1a542488373195e06d41c8866c86670ccc1cac45b026a0ed2199c20500060da421687990b120ccc1f983951c290fce001854f08a5081622e8459135e04d610285d5026a000c1f9843308ba116422d89c706d210b42c483348867000c2578435040a175400183f3026a117422c89cf08b6271c2cc86470b6e161c2c483691b5a1144219877712d222dc0d589831b0a272c64e8d2704861e4c49f870b15120bec4c843f388b6116422e8135138e000c227845b08b211744e3860f06d23ba42c4842c840b117409a845907e622dc52680030b62273c224845d08b2000c2d889cf0b32191c0cc86430c4a1e443c587930d821bdc3858a8913220bec178893f130605ec67e885d040a25a21f9c459026a1174526845b138e000c2cc8647032a190c2d889cf0b663f7c4c883f30b6b1e4c385806e87e7189431184350a1a0da404c838686c312fc74d4135826a06bc0da80bf06c20fcc001845b08ae1164404885f13a617141d889d10a963f9c33685b50be215b4254850109220ccc1bd83968b6b171400183fb0796123e00a8dec87e7116c22c8361026a02fc42f8003076227442a583f30952128c2b643f3836a115c001845b08b202fc42f83b113a2152c7f385d51b2a16da1f8c31d1d9e17821c8c65b07e60e4a1b0c135036a115c00183611fce06ac1b48a7f072e0ccc1c885c50cda0e5630b845287230cd40014361826a06bc00186630aa6153c1ca83ff0b12114a19ac4af0b6d04d61b08c9f026a0d84792833507e20fa400185b50cba0e44219816702d6067c216844f091e008409185e59cce052a2dac4150269123e241848f0b6d0d861b085b5195e17941cc4453895e114a2f2c54f0006116c22c8809095e2ffa2dac36107ee1794001444d894616da1fbc55306660e721b0c361000616242c5845b08ae1164098844d1fce0c5452e89dd12f60ac44ef4361826a0e6c657854b0006120478f845b08b20d844e8400d800616242c5857900190d8600185890b1615e4006855d06a60d842c484811cce0cac1c08a01008228241eb89e886c3399c506400d88b6117456a8aa515c603dc1df872b0e2e3fec006836115ea29d41338a20826b000c1fb85b50cc604d42c48d24826b198c2a78003026a12bc195801717fd16d60018457195e0e742da83330bcb12bc195801706cd0fde1fb8c9e8b6b3f9c2c4858503620fea1fbc42700060fdc2c4854f0aa6114e1f78490884f12bc00143f78cc6114c1fb43ef802e0caa194c48709120ccc0a6405582ce0082002c6850bf1000e002800300aa01ee6b0807b06860d444fc407b957a0d1c502405580aa001403d8003097e2ba41a8842680ab015419e801100060caa0a6ca45072e0e741b981af1fe2124202ac3ef029a01541e0800306520cac1b4801706bf29141cb4329829a0da402a833307de05341e0800500f6000c22f845b1ac20cac00b8023007a010c5228695092232bc27a81ab08620e041af835115d22b3c50e8a5306522bb21afc45f08b627f450589e713da2834194c35f04ba16d202ac14d06d20154002807b00060ca457484bf0be9015622e845900a90ca6001834306a20ca403d80030bca17d64fd833e8bcb12fc213cd6114150fbe0a6836908ba11641f7814d000a2a8421385e5086606ac65786630caa26bc2ce85f9149917960a6845d08b20fbc402807b00062a8432e8695072e12fc36289ae8b9306a40d78a4108650fbe0a6800507ee0fbc33184538cba0e4439783fa87df05341f781af193d0fbe00283f7029a0fec32d83c3993e0e4e0d5839308650536002800308be116c22e8459029a271c4cf880907860fdc199845307de17941fd80bf0ca6172442f849107622744291857288a700140a684528bcb116422d8005029a11744e3845f133e0fdc1998809000632bc1f783fb0b920d9a1f7c45b08b20fba1fbc3f907ee06bc331839c87872a84002814d08b611641e189d488a7116c22c845d138e198c69243ef88ba04c44e343c388b6116422e89c7136a16747fc89d2829b001400183c303460cac22d845908ba271c020803702990f0e22f845b08b2267c2298caf08ba271c1f783f306660cd4404800500f6000c550845706d60db42488591078626d401085f50bca1bec4e9868b09ce19b42958917062e29744bd81fd12d51bee22d8459136a) (ReplayFast.packedGroup 6 0x10e43eb4587811e05e431187cf0a1a1b0c3ee86770f261ec418381bf02da161c3ea47938c461f3c36187dd0cee120c24681790a6a0dfc04780a50f3e1f5c7bd87090d62380c3e8854b195e1e2e05683af1b3d1b0e36183050f611b0e31187cf0a5a1f640478da50e121b043eb861b93de1f540b687cd1dda11143e9417982f20c0c3ee417982f214bc18087b10c461f3c17a87cd02b21f5c2238f57011e241c361861a82f30c0c18087b10fba1e2c0f181dd055a0bd43e68159021a188c3e781bf0fa611240bc86c30c361f5a3c5c78b06021ec23c5c3030fba166431187cf0f961f543c9878a8f97188c3e787d906061f742cc868102da1f3430387cb0c4a1e4e3c9870b15111f2e22487d28f171104302462383c6077c3118d190f95188e4ff82fb0fb6074454e87d90cf2271c17887cd05fe1f7430387c50a22188c3c586f70906123429a82fd18360bc43e681df0f6239441588bea938f271c17f87dc938f27fc3ed859d0fa5186e22386750f26078c0ee8a890e121b044e3810d055a166430286250faa181c3e6816d82da186a4e3c447038235a47bc89c90f9a1f540ab861a934b01fc072470d8e1a391a4cec0731f3d17be1f48d0e8bd317a42f7866c93272e7422e8b9e932330cc61e8b990eea2ef2389c03700e90c6e33b87130635186630a86191fe9261e21f8449088a2752422c1c1037e06f4422461b83c6078430d82ee8a8b1a2c6be40b78a8a02da4c2c08f04d50fd63428f6887e70fd41f946f395f62caa365c6f30d951c36654870c93070a346e545e38b760b442f1497b8ab215ca4bcc62719ba35c24b8c607038e387a4b5c5111bd525a626b82d31eb525165f98bb704b2306a49fcbf3176e095c5b249178a8a3d0a481c6810ac9181630286770c4922de6cd8e5090cb0254769484b90962f0242ece431781212e5fd825716dd20a6128882785b60a2a408c5c7058d203e0ea802d00f237d2404c029093a3aa40f644698cea11a2194c5c70651201632d86510bf1012625c80488ffb07cc11a47918a1a2c5a3c2c07301c51dfe0478d668efb068c190477b8a862a02320c4131c610cbe1978dd5080e19023bbc6831c8e33d47bd473b8a960e5a39cc0c919551cbe0e48f168e5b05746d9472b8e56246c20889088e57104c206890c8e3704c420a814e8e3316cc2fd41918b76064203dc44500f5047e20984d7023d1c5e22381c11b711c560e78dba89ff13fc280866c8df734b4248850505011be627f85051b391b8e48183a912311b160848cbe8d3f16241e545af8cc619542fe437581860dd22d5c5ab0b5e124234ac5c507f50a0e28282828c9b20a416888268c97194c33185748507281c126808505050dd61ba8cae8c8f02f41414643817e10a2318c1310b8a10541fd462f816a101c55d8e251fb5185e0978e768beb13847f045e1890e120427445c9842634d40298280877b1ca41de45b58b8e1e5a2c3c4410e29092e12580c31e91160e24583ca81ab1c2439283ab0a7a02d46f080b507561c2438386b10ec6035476d808f0a1a0e1a2b3c4631bf513ae243848109dd11be256823e832715f40798e7e81ff00cc07f40d381a6064c06c445d87ba0f6c5d2445b8cee056c2208ed288a702d47d9444f9b4a056471744338a9615d2216c68f1c0d109e2628d350ae90fde12580851e9d0fd610c821b16590fce5938be487e316c42fd4393893a0e4a1ddcf89193503de07b8582876b12640f5439589be13942484393805a097477543918912120c275436783c23f1a19aca7114a20b2a194c4e71ddd0afe14782c4840b12747548ae483fb1a2c2b941d98be236320c8c4130cf6135c16981fd1bbe35643be8191057d00162d8800483330c8434784f0832b06dc0d38465032900fe01f8d0a832b0394426416b83b201dc3494163893e11bc7ca414d81e60f642be83bc827729440648ff281c30aa40a7407b8382365a02ac4bf067100360b580548007109c1958d61007a038c006807b084e0cac008833d090e34dc530803d0006117c22c899901c222a4425884d040a15b41c0852d0a5e269c49b8449012a287a03dc42700f61164006845f084e11744ce800308ae058c0988415134a16dc17f89871cce0cac020814d05a20b546d58d6312e224040d2884d0ba2183409d414d832a05341c841638b1216142d6891481c3003422f845b08b2267c228800d08be116c22c899f084e02640b1832b0082038209ac5b50c4503860e4818c801b003419481990caa19441b48397195e03841fa81a300060aa409a814e866722fc1d8881e865304d40cc800d0caa19440018369195e03840d181af1a7a053a102c68b0d0e16da09ac199026a003432a8651000617bc6f283690c620e5c65780e10b6e068c06183e91ce611f41e48e9d002a2d1a0ccc45908b60034102832908ba271c2ea8653000619343238199066625ec66582cb050e07ec19a899305aa245c6f18eff054625ac4c2836710be0c3c37186f905c10d9e0398f84866b116422d800d040a175409a80030d121a3c4ea85b713a20d9c25484a309a22bd2199c45908b6003410283290baa04d400182d113261a2419a4329840a003422d845906660e4c4ea86890d0e264c19489d087270ccc10283910f0a1c2c22d819508b20d9c766899286cf003422d84590d1e27441d8851110be159c4a24333840a))) (q (ReplayFast.packedGroup 6 0xd041f283c7083a10944c384450a5a2742212c461074222e220ec437087a10fc460852d117d0f1e1e3843f08c211944538445133d0f960db834108c211941f2843f088a0e8c4cf43e5836e0d0407083a3078f118423288a9086e229a1a0c34115ae285c56d83e1078d0d061ea8ada836f1434070846108ca1e6c45a852d07ca06dc45788a511620e9c29e870705fe227a0dbc0e10f3622d4296850d08c211940db843b0382265c39389b70a7a1dbc44f867f08c2118c4d683410eda1d24236840913fe26e21a0c46108ca265c29e867f0ac506de28680e10f3622d429689bd0a6624e423089b5083a11944cc853d0cd206dc17f82f9131625fc0df818f1b86113c2af8961071609041a043e581c21e6c45a852d0a66143433481b708c6115c230846513c21d5c49c82ff05f222bc4cc89b5135e26f44c5897f02b614f46d281bf0d021824227855f0e121c040c782410dfe1d3c4b0842507ca0d023cdc0e108c21e6c45688ae8f371184223844113691d5e296875708761c9c56547578a5a038423288b1114a0e9c56540e18f3a06cc0d380e10f3a1e6c3ab47a39cc6052a3cec79d024206cc32b8463034e199420b814b0f43398c2fb479f82e2044a1e3ca3d07aa0f1c519440b881626ba3cec1a7024206cc0a7479b8be2357a3c9c9a7074a219a3c5c85308862182393c46108ca3c044cb4019803201d21a0c28503f60d02383c1c70edd1b0e2e185c10cc6148472b46b3881e355a0fbc6630caa154c2a781f58b6617e2099cef30406376c0fa81f7026634b470d464f8a3e14a424845318a4614c47f0462387520eac4de45b38b6616b424843ef89060fba30dc0951c5905ee35f817a80b3016452f4605812a367a2c3cdff03190236046850b049d131e0638020898729441cd8ff2891b0144389448987563a5a234c489090613ba22fc6630caa17da228c4c103be128c2f68cb91fce142424844318986131a210c62108e1107e2e2871b082a0aa42fc43f394aa2c8a1c8c65d0ae90b360e082cc871f0704234438d8a7e240a1bac5bb12d10c5e05a8db4816f101c05b42bf89321c9a099c133057d0b7e73d8f0885bb153c1ba400380062a1a04bc02b012d0b3633a8c848577141c41542b9880e245a159c67d1e45086e1f98baf176e087c58c41dd83ba07840e6cf8f177905e60bc8bf882db02fc65741298eca341c13a40d983c6077c40840d583c6077c68c40cb82623f5a00fc67f0a7a1acc701401781b20aec00b8dc708420b741d485870f55005e15d80d9002e078c0ef81e11b8e396c656827d0cc614dc32a865d0f5602b40d581a3059a0bbc19081dd03c21e940e3801f0f3a2fe45de82590edd007e3d287a30f420c0c3d6801f06021e6a00fc607038e0c3422c81591502111c3a087890dee1a7415982e0802f0354065839101b2077c0f08e5b195a195409487b703ba120c00f848d03c2005c0e682fb05fe02ac3d98535131104a606c80d51cb6198c16686550252375c3ef412981b20aec06a812902da07840ef827d035e396c32e86690caa32b410d831703ba120c11a8ef11b9a3f4c1978fd70fdd05b672d81e103be09f40d188688253396c0f081df04fa068c32a821b06421fb206ac2bb038a032c22c839101b2086c0ef81e10d0605b409484510eca035472d827d0cc614dc05682cd05721f82094c2dd0b0e1f0405a81c5043607740ef81e11cb609f433185370cba06ac0d782cd0fca04a416882351de2204c6e68fd7065e201a094c683061232543c48e0d0e1210d42008725071e0e34196835b07fa10c4403880b0b7e04a420f416d81b20aec0b681e303be078472d8cad04fa19747a587ea85bb086c0ef81e1195a1fda0b6c683038a086c6c8876501aa1f9c0b687f308720be43fc40d5886a035215dc0d904361fd42c3880d0a7a117c0f181df03c2371c72d827d0f52108433186550cba02b40d581a3059a0bbc3f187e905720c843f842b9861a078c0ef81e10d02070c6038bf917ce0b7416f82b90576193a2c3c1df03c232b21c8c0d903be0784656839088b719dc7bd439181b2086c6e3839108b610843d583a90fed116e2418489042e07740ef84ed1f4d0e4606c8dc7042e086c0ee81df0fea20343d4842119f62ef45f38fa700ba08741c889ff19da1fc2210c0d90436116c21087a888b7036410d83b307561fd2228caa91b2210861d387a686cf111c6c8421b8192155c1b340d981b21f5c20687d281b31f5c06c87b10f26188c3e78d4f1ede10ec1d683af07421f543ec879f1b1e1f4206cc30501b105e65b58257177903660bc80d904361f5422881210e5d086e3ee86c30fba188c3e786770f2601bc38187530e121bfc0bc86050fae353c10d82f70f99086e3ee815d08420f443e9417982f2188c3e787b10fba0c1c0b687d508821e4c10d850d1bcd086e0bc87c501b207740f0898881b3188c3e787d701b21afc381876481b303643eb87b1011e186a06cc30501b106261d78df881b3188c3e780a50f3e06242c3808f0f261f7422d86771ef61c2435887d71c061f4406c878b1b0903660bc87c50c461f3c33b879f1ef61c1c3b187090d62078c0ee81df0fb2144465a83b317462f1c5f58c0d01b2158410d8bda8f27188c3e781c70fad116e3ee87d50c461f3c047879308b61ec23c9c7d50c461f3c052879f0fae10e41d78d908d87) (q (ReplayFast.packedGroup 6 0x3f9412a803b0576241c0fe8f33177207341a38e6316311f8601381928c870aec1be864283fb07f4234464388d2190c3f088231cc6309c1a38b3a904730ec3f0c4690fc21a2c65b88228c87190c411cd370022138419547e184b2398c234868b04aa00ec15d89070ae63f9479987e116520d1c0e646158f563602234c03b04aa0aec483882308d207347c9834719ee1f82234c42d1046095401d82bb120e21a46d1861508d2199230ac03b0f5111a615d82550076368c01884690d0e019c30a482380763fbc12a82bb01022684507854d017a35b42608d7b0062208a07cc12b004203e40a7497b862a1244141858f026d0aee12a80e31e7608cc4c4897b0d163f942b981cf057525ee12a80e3046626243f78f3b14ee00ec3d58fef1e2a372247eca131532097452148eb91d623f41688922914f0a6c164486994de2a6412c8a4290b7073c4158d628f0b0224128824f02ca15346ba451d96760bbe61d8347184d0a5e5e2834f1781037e12a8def01bd099e28e852719fe21a201dc0730f0a00ec6c9825504ce1e1401d8d9309c60a5c72c80730f0a00ec12a897b1c1235ec6d180bb0146029417781e30c290bbe6d1897b05de229a133c0a504cd1b7634385590ae9037e5378e33142500ee06f83850075037e01d825500e6073c6e880df017a1b72174c2c9133e194c3318ca2807700ec6b68e6d046215c201dc42d04aa1e142b8808103c20ba4152803b13390ba673c82f705f20ba474281cf00e6216c32989b281bb12747cd406981ba01a24d9cf330ae525ee343897a935b163c7fa499f85060b224cbc2831b9525de2c786ff055925a629683069287022471b40c184a23fac26080c0927f068c0d7814e90b7216c372c6e5046924de2508902922f00e40a84907894e3422462c67b0ce2276a034c0db01f201a2372c4c10dc920ae0918f3e852f073c0398f3d10561d5c6bd8f2b0f620a9401c851f052d22ee1468306887323142238439117520ce33186550bf11b163628cca8b9b12fc7f84463862606e423185cc8c6b18d41fb46dd8dba20cc6f780b9034d240e27f853485d714241754615813e0294010830702ca1852175c2eb049922d639383c8915b0db465742678ae2038c70482670a5a0e444538f4705dd229e2168306872319441c8405980b20cfa452cea503463c5424286e490d30a0c0dc485b860e0b946e548598d0a14aa421c6570425185614982ee8b9b185424845678ace1734248481b9036210c42a8ef910b520fe421885905a220fa3c5c78b086e10e442d484990920e9c42a4853974e31d41ec8c6c8507173c2e5849084ff0a0c13f48358a0a1242419c2e90112281a31ac2e9034d18b63168635037120ae0d281b501cd197e7f085f6858707ec52e858f058613fc24841858cb619442fb40578102384c0408181030a015c32f4823817a03746a28d7502ca1eb20e9c1d301c920762d9845e902705240a081a6902337fc0d3480d81fa0082405c1f9094e3c32403c53d15d51fe618982930fc71d5c010473393ae1cca390c7210fc51fde5dd8bc3177e0d745aa47f59f0630ea3f9cc3b177a30dc5b58ae502ea1f9c36847f19c42250a3f7c1a5036a03923f6c4dd0c9d1fae61d8bbd17f209644c847e98ca6198c2b947e7805634743558cf88fcb1b440f447218e420e9449b47e3906620d23f0cbf5184d1f7e49f86dd0fb11f7624f8ade8fb7235446488cf11a602dc46347d99a42306a3ebc49d19ae339c0f647d595ca1f4e67384208f3714143cd46a584ba1a92232c25d08c91f4612e84f9040905fe27c817e8f9f022c04386688f9b16d427784bd0f2d1e4e3c983af1e251aa603c817500561aa235ac2b103b51866189861903710d76079817500560d7435a81168d4b01e4232438b87161a9212dcbb516b6096c5f1416982d2059401047cb8a963d122dcc5b9074a0ebc48047c58a7e1d9a3e0c1c900ce057c0d380b901b6046c0c6437f86fe190a3dbc3af1c191ec60d18ddc8f5b0c5409781a6823f19ec0e28063023d1eae0e780bd034d1ea625284ee8f4f128479347a580ae014c0d347a18b8a10542fc479d8112069a3cdc2651e21038624e81ea80b3038402c445181c21142218c0e1086117a607085e889ff038427f451781c2145a1fbc0e107ed1d5e0708cd08e4f03847f646ff81c23f9a372c0e1192d19b60708d2e8a570384295466981c2331a332c0e114d9163e070858e8cbf0384679410381c2040a026c0e1009909ee070827a830303840c0460d81c2183232bc0e11a81188e07086e48ac7038465c455f81c23312231c0e119dd0b7e0708cc881f3038407c41b981c219b20d3c0e1037105ce0778173022d065602782311b6d03860708a93070219a432b857301c22a4c0d383830329069e0d3855f15b1069e16f81a70cae118c33287a1082d157e0d3855f1cc62a5a2afc1a71dea0d2455b44b987662402232cccd005a39f2230c407136506ce25c847a834f0b7c0d981a702a6195c2318665082e17dc7448d4888af15fc1588cdf196632f21aec70f0e520d7221fc2591da1109626084ec883b127c78243e59046207421c881e878f134426a887c86830b544bb41b78c462662070c2df01c210d432f86570c7a0dec0db40e181c20d043cd88b4868311844c38341086e10f4460434188c2261c45e8443117106de0708461036e) (ReplayFast.packedGroup 6 0x13b2060cd230182054401f821b098207e43e687950e421f340a8803f0436138406089fb0e191e560a8803f0436130430b81530392068c02b8795053a1f646b987bb19421ef458c834b17711c862a587210f711c363458fe90e1a35cc15188048fc720cc2518f448f9b1f3468d822a8fc30d04206841112fa26523e6c151007e086c3e2c4a51ab9015e01d8e3d00ae34446db47bd844a097459d47bb95fa08945aa45438a8615623cac79518291ee65de8b31044a30423dacd2b18211ece2ab80c90509172626085c88f57129421247a580260caa316cb3b1632097457e42ab855617ea2e1c2a9106618b22d4c10105310aae155822a8b4716a423985a28b83170c2e04795966a08945e046e38882217a2b0c5110ac117062e084d28c5b1b8c250853509da12f4316478592360ecc41844d7930e110c45e448b8916135a1d4c21d03d5041608283a910ce0eac4d343a9874e0ecc42841878aba2e8a0c1c1870306069a082c86b13b60ea44d5410182020412333c6670cb217f2314c6670cb217da254c4a909fe18a429a471585ca26222c1c6850bed0dde2c183768e1b14ac421435787320e5c71a81a3035e0d5a37dc3150b8e13fa37cc2f51ec90bb61768eb505311b8e242847f09d91b7645d82ac8d6711fc77046ad97320f8461e445d88ba264c1ef8c5289af120429a43c7878e230c26b887a8cf32ecc7b98c190bae307225cc8ab10420ea445f44899d3e1b8c74f84890971195e6098b65181e305c1ae8b9280af3a9402b464f87b21f8200fc3a7003d18661f786fa8c2b09dc45245ff87621f1208fc3af023d17d61f787ec82e700ac0b9443f893a10fa2f1c67d0bc5066e1d1819a8b7b0fbc3ca40c1818229ea2b3c679118915660e08cc08a1304bc7af44db8cf61aca269c3ef0c9d12b60fd89ce88c30c94407419387b2064a216c67909a5081612e8204884f2e245c7825716a1102e5c48ba304ba2d421a0c34112da0b4c4c74391875e1c321c7c909121e0e3c43b4019802600621bfc2c91e6a329a129c26b04a60b9413543138d16078c2b489ac85d315a42b584c112f5087e48688e311e9041608281a6816f0aec68080b7002d030652e821f13e500ee060803a859b3b7c3568cd683eb136c34585f503e90b0e20589be8183398c06042678d1617da106c8a305a6226a0e5c8ed11c20b4447940b78f7a1ed43dc80b70f7505f6702817c82bf057c69240f9881a104c230403b9ea600ea060c5bd0077099c07c803b0396236c06085590d0e1ecc10686dd194613043e641cb807603e446a803b01f210b446680c10396236409787b305863fbc174828d119625c446842c381f200ec21688cd0cee03040e588d90f660c5409784130ae2192c2868dcb051a232c4bc82cd134610d43e0886c839700ec07c87b3039e1a2c2da8d7306fe0c4c2a6820b0bfe328c16140c181f200ec21688cd0396232416888d90d160e440608d6d0e2a142446341cb8396099e0398f2b039e35ec05c80bb10561ec20e5c1cb007603e40e78267119e23541d08c10839703e401d88d5007603e446d842711b210b4466841303963832213c03b01f2109c27388d50d16073c38a88cf095a0e840658e2318b5142601d842d01f2139c46688d5038e1a0c0e788cf095a0ae406588d2895b34dc6e68dc4884f03e401d8390839700ec21680f9119a0e8477c88cf039621b21c8c68b0aea207477887b286ff07ec52e804f1c121e92189c1fb14ba36046db83910cad099e3438dba841b0c5434382670ae507e630b81cf0c2903e60fc80f901c6028c6c341f981f208ac10b880a82df0ab417c829882bf196c2b340f980da019c0e7821703f2109c07c81951fde3fa46c980bd0f0a1eb207cc21703f239840ef806d00ce083409780f906fe364c05e87ab01121e0c189815f02de281c082872305910dfe10681f903be085c6de848508fa265c09781cf00ce01b4730837f0f5a372408287e286ff085c6de85cf03be02e472040f9841a04bc10b81f91cc2077c0368067039e0dfc6c980bd0f56022407c437f842e07e40e7806700da3984106812f029e077c6de847d090a265c07e816100421eb43ab8a76841b085c0fc81cf00ce0dfc213842d0076084c494820d099205043f88c14884f085c0fc89171cc201b4033868b0232136c0ca8fe90c2e364c3d5852b0a121e121bfc37f1fe5083610b8e6100da019c109820d090a364c3c287aa83f3398c0fc437f9b420dfc2b840c18d16077c2138d930a9a3f9437c8d831946186406041f9842e15c47d684ad03f1272e4e5840d08222532091c123023a00824e3c10307951fc620087f0925f1eb40458e52925324a449a82cf125d0c4e18989c68dd71bac3b043358802102419a88d290d337fc434481d8a8e152440e420f83f6083c4e7ca5d0cad272e49e8413127127261a68b1e938f05a4409435d87ae0d724dcce4b10ed26ce25485b69343101c7b8499f87c2214a43fc445088621fa4cec4011a02244243ac6ff0b6d00ee01d887514c9245e2a68fa8807700ec0368ac2920f2ddc5e48257180121d601d8e63134518667f08618807700ec2b846a180521a82438c87d10e20b4443a48bd886e22f2434c169060d208e23e84870b6d190e1a98b1a88d30d141a38b2283fb0d1457f403b88d2138401d81fd0a9627ec53042bb922e3d8201dc64308d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2260d38101011108665f0821917e1042e0d7810b0821080e1018e1687530fbc01083a901550d765b58c2917320d7461b45cd88923cc2113cc39177a089c60842818cc60a0216cc5cd05b224723cec4ad04291bee37d8c36871b0e340db461599022d141a68c8e875337fc08542ed89320ea2044c08905d904ce1f7813281bf037c47e453b8356185229cc1e3101907860f0883489b31fd43f944d7892e136225cc1cf125d12260f187f8880b25bc7d043cf879e135c24443b98a7214ec23d41b7877206dc424438d871a1124082438d89720e341d984b9080a0e320dbc3b3036d18667db848b0c311e5610182ca826f121c2e581368f17071440b4283825e0a0c6c5478785aa0b4c41e4785995e0e642a9833e8e571654084872a8c9b19341f083d517511d96027871288bb11744c98c4d07c2311a356c6ad186d15961cd8a510ac90d761ae8c328e5710445228cae8e4f0d4c61747218e4200ac0178b588e432e2c0168b528e1b193464483d917551bee59b80d116e11b2e61f8b9f07b2314a326cbad19160f5c64845779fe60e6c2bb443d8f1610f230dcc3d186e0f54619461788220e722e9c021082222b20f5c5a103d509f675386db04f903167e480c501920cea13ec27d1fe611f476043579d560d5a2e6c87f09a510f621e88548b870704236443d90ce10f442f45bd8afe2d8a2bbcd0f197e3a9a2b2c399072e031c7cc43e787d2355213ec6db1fe616f41f3827c8a0b2ef461c82291661136e5e18c4f04522cda263c3af075a20ba208c0c3098d014e029839c880b0e9c40c40f981f2104420289cc89a726e44844489918210f445c43ab9212383447a438d8972207c1d588a8858703e4161411987de207408c4341915e025442a433581420632106c20d10e1087e1a0821e85b3112443c420d841a0b54167889c8577071430d42b3999e16e2070c2b311050216042879c815311c467380e0814302a4050812a827f04fc134c7571c25090e2ec84970c9d07e67b18ce8826b19dc09a41f584d20ab20ddcb5101a22e620ccc86f048621ca0c0c8cd1ee223520bec49d1d5207c20afc7e10e55030624e87d303d902de27c880881073ebc02a405792523e8a01fc4d512a100e616c86cb03dd007e0a8801f007e00e40908150807300e406088d900ae233446a8151021a21b4468844509b61d0c3a686bf0e1635ac4658a8905f2236a01cc08300720ba41c28dce810705440908039010618e402b801f018202dc33c891b10fa23ec48688310332247a05bc0830a5a00e2041c0570072057c041803b1a76122c7db8691025e04c42e984ab1205020e0a8812100ae007c0608151021a07d448d887d106223ec4918095088e05f43b2405793fe0bfc72c80391f6e07440a9812d1a06007c060899d067e2cfa01cc1510242007c0a88039007f0aa42fd403982a20a9405b803f0072020a01fc01f0182054401f81f511b100fe05b803f07de0544152801f05d203040868d23030207e43d681bb00ae246c47d887d123e20c43c286830eca181404a8709032e3db202bc2bb00ae2bc42ee8e38857721742ee8f8083f3239c4388fa1055219e447d8831121a06662228aa883031f640c08944816f054401f801f05d203046818d7b03a20c84344810d016e235446c88d710da234c0cc8824816f02dc0fac2a90cf106662048fdb0e861afc0cc82ff11b506660e084471ad23c7205bc91b10fa247c4188d991245020e0608d3b025e04c42bb405785d205440c08081039e0aea01fc571003f015c0cc801f02be170c0a8401f8332015c0a8803f099a0ba406081f513fe007c36d80831b9e262446a88d7104a233446383b3038a3bdc1c6408385d235ec02b8199003e05441f781f91c261f8c041401f80ae27fc0fa819902a200fc26682e90182007c6e789890912235446b8825119e233433f853d016a33b42b287870eda1d241a58fda803f030400f8f21039e027c05b401f87de007c0fcc1c901420aea00fc0c10332122402b89ff011e07d40a8803f099a07e40e688d7104a007c46741f5894a05441748039030206640fa80c1066a134c04684251c2d134e0a880c100ae06640fa803905d2060419a87e309da12fc1cf4335807e122402a87f51c4630820fcc91910f223dc403890083eb066409885cd03f1066602b819907de147c0fa419980ae1384345857307de20cc2d68d5a82bf06940d8815280af13c401d850500ae054401f80c102be0e1430b89111095057e02b85690ad612840988d010b9a06941f784d30a3e057a02bc4f10a0a054401f82e90182156c688819900ae262446a88d9066a2fec6258bc10df62dba02bc2e9033232640a880570fd21e5a0ccc1990a0a054401f80c10c9a15da37dc4fb040915de2bb88d511b2233446488d305a2102460a457792222172282c50509e100e60f082e902a2373c69d8039010204aa282c2e90a0a12846b28def0ad63574332857705d514160a882e900760604282864d826217343d4450582a200fc282418183c200e40408e8502560602282c0c10a0a185e46a88d911a620942048a588a0b244471c415f8e4e057a0ccc1d103310ba60d18cea8557193441840c182a21f3415587cd02a200fc10d81df0982185c0a981a3018212847b384ed0d16141468885c90df60ba2282c50503e903060a8803f0436130406081f9894a) (q (ReplayFast.packedGroup 6 0x2f2a148c53d074e1c1a09bc291026d0b862be89468137333436886ab0d921c3c01684f900f20d946d7809b083228aa16ccd0f1c6a014a06fce8305b215a42b580df0bea1bfc2c78f0f05590b6673182e081bf037c547803b061a123416c430d950a0d0c53e40df89ce14bc54789cb070a3a0c06f42e18a5e007a16cc9f306a22a12161c4af01310ae62518eb2850b127c014822503dd0a0601f8f8c8447013c0188074828b013c03a413f828a00fc09f408b8116204a10cc0311c76006439b866c8427181c38b42018aba02da0f5c1850c79074e0168e950255073e016802915f9070624f85a103dd03865f78bb10431036e11f801e813f128c0dc8f6310e901ce445889101b6103404f88931cb201ca04fc09f05fe073c4418897007e20540e28ec50e9a1c2c3a086e10cfe1164100888d0ba20b2c0e081fb01c2074c6f18649061e2202070c897039e220c100888d1dfe2214303867f007e20540e28ec50e9a1c2c0e081d119960a1c18a80e1112a1d0437b886d044607ac440888901920b840ab87548403073c44180e1112a00fc40a81c51d8a1d1c3b185ff0c5e2204444820301c2225401f8815038a3b143a2871110da018c1ac41d385e21da444281d30615073e44b80e1112a00fc40a81c51d8a1d143c0888b007e20540e2859d1c3e178c303888705e22212070c03f102a0714762874d0e1619fc0708f7b110d038617f803f102a071476287410e6a1d3438580e111061d14398889705e2221430388970d1a074418687350cfe1164442841f111a16fc6e9874f065a14fc29e888111121ce41ad8369111e252439640e181c227fc0e040e19ae6038442c86110c1e222c442888f1f1210dc1db863111190706443803f102a116c44b419b8bee17042b640e184022254070841311210386448819b11261534440854b111200ec40a81cf0402225429b86630cf6391456487450e821e04370871f061e2d0c72c81fb069a221c3cb80e08337073c10088950a6e198c3b3876d0e921c9401f88150382066c517888d065a38842008fdb1121073e0e788890a96224c1d8803f1029080610080db81b622420e7c3a50746073a100c8910f5e080421a82811126084c2a485470cba19542d58fdd0a4e15a432f4281807e20540e286550a6e198c3d782811116103468a84cd0bfa17dc20a8ff7111a18bc44442818402084e224888a840300fc40a86550a6e198c3d782011126344c26685af0bee1054446862f1112154c2a785b28403080434189ff110d080601f88150a96222405a854d1102071429b8663057229a4446832d1e3107ae33f83a71a6610b20e0c8890a96224c29b8891038a190206dc0db075e07020e9c53f1101073e44981c1807620520ccc1f7073906464198f2e830322dc5444161893e07aa0afce6f0f51054e16c84d280eb00fc03a413b997e0fec1408ea681f303e4161412b805a07b2029cea700a60852085c015003601d2072c1ab0215038e5aa8afd04522dca06dc3ad112502fe1c28f9c817b193438640bb869a2e0a053cb31014b0d34610409f912201ce7b8888680db12dc100403f807e02943f7803f014a02ec01f806d027a062c3e084831ac101b605d803f039e3cec18082fd029e100401d8073039e039405e80bf00da3a0c32880db19c6060201fc03f1cc6029a01fc03f013e2a3c18a8311014e01cc333815f155e0d3c555409f814e01b40e7809f023a358424181611ca62694334409f814e00fc0e7814f1ac2120c04f8f3a814f073c01f8f3d02a5028e218833e807f00fc0e780a71a2e028a06dce63039e3a0c6b08fad08fa360205cce831f59028e01f80a701c601b40e780e501723a0c6b08ac30d6501ee74182ac80af13c402b821f1831019e19d833900223f1201fc0bb00e6346c05d8e63017601cc03380bd007e105405f807b014636f423e8d60814716d47d687da80f702ec0398d1b0176019c06d80bd00da1942033c0bb1cc6073c072803f017627fc0368067070a399c1c18099030a18a47ee848310d2204a02bcf751f1500fe01d80bb00e613c40a084170276028c03d803f00ae0bfc70386550c8e04ac0c88d1b1f59064622488d910da235446488db038216ec2ef412b825624e41d6893a827701cc03681cf03be064405e81610276397c6468284832301cc73081df00ce1e0c0c882131942121c264856707fd06460398e6103be073c66583bb020212e4261407b817601cc68d80bb00da173470386550c8e196c05d85cd1c0e1954323866f05fe0c4401d807309e23eb400180a3028210040e781d3102618d4047815705e20e3c0c8807b078e06645fe45cd807602ec03984f11f5a028c2e68a8514f610141d688e68b9b02ec03685cd017a196e06d865195860cac4c4847f1e2917361f780bb0282073c0728757028e394c0808e670559159e0e78783138d015e01d803f0146015c60c43bb8776332a073c6e5047d02ee0e78f3d01ce1ec405d80b91cd2120c42d412b91a204ac49c444988921114221889680b7077c02d80208893253c22488908323237c47288ef1236247448c88790a7e16ec2b3859d0b9904ae492892b032224f2051c2cb0b6a105a04fc09f014604aa164c43b14750a1616282c909923602126c24d090a392201fcd1f1c3200fa0d0cd0f050a1ecc0d044a98cb61944254421984322fba3d4cd0f0475) (ReplayFast.packedGroup 6 0x27fc164c03f1076256416489590653047c203895d0b8a04c4200803f107600144b3822f113204846694209823e00fc41d804f0b8e25844ff89590412258c1648401000a259c117826786022262104c11f12c2013c4ff89590d0600fc41d83af0b6a08246b985c7002e139c1948267080210542c58e4512ba14843a08e570e3e14dc2a5895b016a34e2196c11f059e25542e38d731932260c00282871132255c0c08966841f083c05c411f823e256c4b28961065a39644ac803f10760e942098f70865b25944b084130659047e4b2811f0826258208fc961023e0cb64b184c912ca258419682fb12490cb6268803f107619ec72287470ec60ebc2b082ff12cd047e2a58961007e20ec4b284c90d1e10b446e811f065a1df41ce44c9807e20ec1d784c79ee22562148c96712b6144414844b982020ab2249c6cb09263f545cd44b58eb62b42259c4d9173112a6008878488972c542258b0c89271b2c1eb83e1188912365988c3d17322ef4619849f0c9d01ee03d85a8868701ec1a1448780f61f3a045c07b0115021603d8084813f01ec04f421980f60862051c07b0145039e03d80e6811301ec044445180f622d2080c07b0201107603d84a8830701ec0c1431380f60c4a02cc07b00b10fde03d8812879f01ec2f443cb80f6145a1d9c07b07ed0e8e03d866c86cb01ec332410380f6040a026c07b00990d8e03d8562837301ec0dc41a780f6069a164c3b31ee1056e0ad82c886bb01ec343860f0cc909e603d827908a10d66275844c851f0f3c56389871376111c4da40d9898e20b41d88918809f27fc03d8d73053a171c09788a7053e2a341f7804f0a121b742c180d90c1a3fd206cc5b51ae60a7c2e3812f114e0a7402785090dba1a146bb8151082a35542c18a8d0f5601ec342803f07de13941ca862309fe141c2a7884d0fd5013e03d8d73053a171c09788a7053e0a3c4c185b5007e0fbc027835d032a0fd413385fb060e10540a48d5507ee1d94038829901b2104403e884d06b10d762e385b5007e378c3b2433d80f60e8a16dc68f08590a6603d81c9102109fe2238788845300dc140420b84522e820f0c07b094217b42f384df09fe16ac48141799c4e20da08bc54b01061cea02fcb6b173230dc0ba849f03ca0b6c61d84ab06f630a41ae832500f2017c07580f1180e1654354825502f20784172879b05321554105827e80bf00bc0ea876b022e36c435b805f0d4d0b6e310848c84cb3a0c5de8b990b320e14561838116d60dec0088013002a30dc3568c2906ba01e420e871d04ca11e42bc836508320f2a132c779093e00bc0ea85a50baa0cf427a84fd17f2099412882db05ca3434603433d80f61c7419286c706c60d94259838908320cf41e584870b2216342af85e0883b05d420e448d893e16646668daf0d9e11e427c87510b4e30a41bc86ac82d301ac0388168890f30e425a8c20862b127424c8c5480b71b1402d42e1857e1b3c3a885d907c218842d142218bb22e920d8c6cf0ea20b820d2ce69090239ca048c0910d2501ee53d807b152a3a240d881a50f4501ee0d881a500f629e414e85e500f629e414e8a251d1a2a2c54f84970bb20b843bc86d3057e3b1a03dc07b1cf629741588221099a07ec18a8a9f0c52176447484839d0608da03dc2871d0e399c03d446980d601c4010446787d23aea231c411073111665ba80d11875112e0ba8b4c889330f40688b76883b1af4089441b8fce1d7a1d0c1bf1d990cc601f851a83670c8c0d942838aca2132114c4b117120a0c10b8229043a2c4c5c68145806e0512141c331173e12bc5d284ab174612c45c48283172e0df45cc8b51081615743ea428386622e7c1418b9509562e8c2578ba50c4212c45c48481092611f427c8b990aba144c3ac875f0eba1c3c39e8751083a2e6c1ea841b1a860e84225441d974a112400d8109067e2e441f4845d083911265cf83c907960fa420c8b9d08ba119a198c4ab174612c45c4837907062e5c5cc833116a10a0e1a28b98840f358423e8e9c806b00fc01a40758036005403a40bf844a39d2004ce7500121a82034c0bf00d1036606c820682bb18240ae413f817e04fa06ac0d5050510e62e58e3e85bf02fc16f41c7838e00fc3c5443783c61caa134c0bf04d1020e25f808288633d547dc87fc840f171c1034213888e2a0410986fd0e86143412086bf0efe09aa216c5750847037c2b943f387e6108c2348642884727245ec441f9f7608fa1fdcb3901a230e219bc1c90b0d05b62a98397066e12fc265816d046e1c4a1e3c25918050c361868bd287770ab475b8e8a876f00fc41243a7806e01d21d1c517003d0cc62ae87d081772c0c05d8b84835b31f41a68b4081bf0e0406f80131585037e28f852f094227ec06f41a38356068c0c640df870a037c1f784dd094212442b4856b1d06072408d818d035a25da06fc3ef09ba128427385690ad6037c20b8dd70662118c4b441a19a1e1ecc7e181a0858f10e473542a99dfe343c16341b5888e1b8a082c68b0bf102fe01f83a305520df454f86610cd606d432c80bf07063af45428caf1522188408243a38cd61964744857482bb0574211434389423edc1a184e8871f3d6425185891ab503160628e3486b305e44c843438be617ac49b400d801a0f2a19dc02d04ae3ab2188cbd30aba2f32187c02d04ba39f4572430d868a))) (q (ReplayFast.packedGroup 6 0x13e40a68b1b040a2bfa0b1ce63165d05363eb8af907162c7a054ce63169e085c2ad80a917722d9c60f825d093a0b32054c0a9068e30a2054c4f9068e2dac1028bbc813f398c27180df0656004469b851c813b05f406f83ef086a138c27384dd070e06d404e832b002600541bb836f09220f0420b409d813a037c0a680a908b2058c04f80f30afa0f840138e810f1d027e2ad821701be02a40b18027013a0f8404f8e83177d058e054814d1d123ec40dd409d9d1207e45d28163013907e6054814d01be3ec4224816305162dd4741821716da2d5424e808a813b138c195801109ce037c3f4809d03f10a2e21a8fb102c63a0c054814d1d12037c10b80d11f8212ca046c02f011902a6054817d89c60262054ce6301be2cec741855b1cc602a457e8e8901be085c3168b3d084205f43b08519162105f62ad8e6315fa05d406f862d07c2106c21040a99d12398c06f82170ab60b0c75c81631d06008c316828b052a2bdc5828af907ae03cc24e81ed015205f43b586c908f211041de4295962605d459983d701e6336c58c428b886a112c5a48b15161a2c941eb87e70fc905760ae83e484070e1c0dac36d00a505360a684e309ce3ec41958011002606d4329805303f334dc48a41b5829a138c19580110846139c331854b14c224520a6c4351d12037c1f781631f6207e40a6843509c6139c06f84dd07de0e1c20b828f06de0f04248416389c60cac00a84e707de3aec1c78e9107d608b20aec1b510c210ec433414d886a00ec397843c813f1f74366875b011a2db4621825d084102363ee86d11a3a1b243948163029a110466140538a963a2473184e700a6105c1f487b10739014e06f8e891cc6138c26e809d011a1b6c2a58da30fd20fbc04f838706d612442cb843900a60a6c11a409f86f204aa04ec0df196e1a1c2a58da30fd23a2473184e71d06105c48a87b102620b2404f8d85051e02745e1408d81be32dc343868f1b461fa47448e6309c6139c26e803b011a080c6d6839b1a9a0de42cb82951a620c0414786fb02ba124c41f415d88020a3c429881a811b037c7448e6309c613747418da30fd20234095c7b1085102360468d4d0a16094c2cb40d582120ab204fc3c308a9027627384a31d220c2c06f821701aa00bc04f8c431f0e398c7d886d116662db435580d104ba0e4c04e8c2b06f230fa06ac0df1d06085c5d18e631f622c4c5a78b5101a23e1c23286d1000e3aba04fc4e709463a44226858500760fbc06a809f06161a3c7658a2701be3a0c10b802f02561b247c381e904aa398c7d8832b16762dd44c4801100260d1c0688251184e0bdc1548c1b046a34dc29d883f193e0f5c22a8c50825703a4079802f09ce11342bc8ecb0946289c06f8e83042e3ec4195801302563e1c0f48c0d04aa20a44c4412b89460cac0088fb11cc61ca407480f309ce3a4422685790b0a00ec1f780d5013e0c2c3378a2701be3a0c2ad86d10d5604ac6068b3b16ea0a2c1a8834701a2312c613833b082e34dc1f187b1193e0efc657843d06b60572095c4a30656004c7d880e901e611342bc8ecb144e04ac12a898904ba09444138b6282571274366875b0da21aac07480f3089a15e42518a27042e11c428a8cd709ee1ccc24e8fb11cc603cc10b83d702560de45978b6919c20344148c0070d4104ae10b84a30b323024095828905160ad4148430b81be3a0c10b855b18662e6461d802f093a3e1c366875b1f621fd466b8c2906f230dc1eb84d881ab03547418e630469035627384a30a9a3b2c06a8f4d00223ae2095cbb7093a305c3ec8b6502563a246b086d117261ed4355809c842312b410842c980c63d7a15ec3ef1ab5092e698824a853302840a74003800613ca148c0031e61099e001830a824b000c092419d80060672119c0030d3908be001874e845b18cc31581b88433051c11f420f8a720dfa104c1c9031a218c0d580631a9505e60bc83af0762252a0cac52d1099047e302819710c9022e07983d71ce901fe53184a31fc6022c248407d80fa01fc1fb408b8a020d8a043c087011504162ec86970e7d018e1f7807100d60a6200bc03f1076005c2008961075e131c4ff811e802f047c4ff820911ba047c01f8959002e2494027801f12aa006472f82cf017208cc10c87de802f083c00b820912b2237408f82cf065a25540ca85b4802f083c4ac829112ce19dc01f883b0386082446e811f002e0c7438487030d621d4c18b895b03ee018c2cc83630c02099c33b8625088e2582031c959007e0a444b3820f00c6047c41d81050602258c4b0822f1131018e2668677007e20ec0e1820911ba018c08f85c70b8a179c4aa895d059e0c7438286d70dde08b415e81e5050e3a24156420f8412237408f8d290592194c10742c98412256446e811f1dde258c4b084d506523122107c5c7041d0a46181820911ba047c027801f1cbe398c05c42098522258c4b082c905fe0822148c209023e00fc41d84e71cb225644b083af052210047b8429187e2047a104c9610412249408f832f12c60a444ff8958852300fc41d81c512ce0ebc6cc88990a2226a44af863b023e005c14887770dbe100430983951a510cbe01f883b075e047c2738e5912b23dc420084071dde17144ae42098412255408f803f1076005c1d289630d16139c3618eef12c210544ae832f0866256a1d2c961023e) (q (ReplayFast.packedGroup 6 0xc61a8c110b3212c414d8c0703be05540ed801f18720abc1308190806b015401a8be680ab01145cc8003186a30441ef80551662398c61c845703dd01560228b99000630d460880270d6a07ba022c2a51e1e3a241138045177a30e424c8003186a30ec73d8c3d0bae0a746038e650ef21b4c5728a03076a0d245b58b3103ba07346108229010201a447f4045800630d402a8c3707b6011202ac05518663a241138bbd07020de473484811a8e10641c18c2918762dac572807902fd01560018c3507a2011673d8c3c800701b4741822d008a08fc11a84c100a62ef40018055173230440ef8d5507d230845988fb1094a0e040dd8b6b1fa2037403740559d0601141168055187a011e11f8053008d01565de809100aa30dc0368b9907c208b402f8b30812330dc0368b9907c22ef40228003045a2cc42f7823900bf3ec402f406d9d123a0c0228003045a08e42f78054808f17c42518fd0808b08b45988003008a01b40528c21008e0c8c05380cb187a3a247d88e8317321ab41328b6b0e420de45de8c3b0fea1d2c61481d50d4a1b24368807901223a4a065c5f103760d6434f835d09e1029e03680151b0d029625f83e91ce20ce400d83c90902164427587cb079501b60228003187201b402a83e91aaa301c7418bbd014a30f4356857f0bde0e041c1837917ce30ec3fa80ff18510296001848f08cd01b661c8003045a2cc40d280a480ab30e411680a6808b3a0c0228b9900aa010461c8bbd182201b46f68c3c80db1264001822d16620a142ec86cf0ea239941a6806d180d01560228e89173101161168b31004e000c02286b9022a03c4603805518720d34036c3e7184101560368003045a2cc401380450d723a0c086811501e2301c2ca81e301d6100402a8d5507da1ee40658abf07563574165821e80ab12fc1f48f2709220f3402a8373022d01b61168b31004e011435c811501e2301c00183e7045a2cc4610834d094a30e2022ce830d9e000c1168b31177a011461e8589095e280c61c85f11d7213c42db801503760d7434f4045977a1b3c11687b90fb9000e619822d166203a461e8e83177a00a40018b991d863a0c5de80e9187a08b459882851821000e61980e91d063a240018be7187230f45de857d045a2cc4608823f050a1b3c3a88cbd069a186c61083790985000e1168505187230f45de849f166200a40ea857d064e2a0c25b804518220a142ec81050d9207041dc86730daa11ec03686030a1e0adc00140e99d060a0c1168b31177a30440798c3307ae30dc13c8c39047e0afc36480e9069a0a7c6108c0701ee0de415884c317cd03ce07982839cf62e62079cc3301e608b45988027022a1ae436782791872280c7418bbc84f317c40dd84bf097a2452116ce631cce30f47418bbd028e2e646088c391ac212ac61d82e1186e0e0c1bc8b6b0fea026c61441ef8536301a0f4c4bf0569078625181bb0be212ec25e822d1d21077e1858be71d0608fc2608053177a2cc408684a503be3f440dd85d5187a12347d8849f0bde2dac0378c2083bf3a0c11f84a506162f9c2608053177a2cc40ef8c0701e2085c61a81ef055e078473a83df187a0d2c61082791fa10786603830b17ce077c5988e83047e130461a84a500a62ef401380f1042e127424f8c3b187a0a0c36881e904aa07842744283977a347474783dd070230da0f7c053177a009c07882171daa30f418b81ef03d23e1c239825518760a2414186e9186e34741ee8e8e862f129402982170d9e1bd475882d6861707ec1858e8304690c2e0fd8ab51cc608da141c63703c23b2205cc0b905061412176c4a105690b360e388451141033e0678fe28463130415a4129937a25d44e1898d025e0b544858857038619f416689b11dfe17443ca82cb1302005c0fd823101663d7c45881591ef604a4380864502490b3642b89c308121ddc4c641d3890a11fc15a41738c3a0d92087c3cb06ca0ad2067cfcf09e101be0ea804700ba0c8c10b8adf068e1a84364806f02e602440678110812300ac087809082e702fc067c0f1180d01be2ea821715be1b3c37a82d70da23474015803906121a8406680cf046a07ec14381d3017e05cc076819d0de21c24160863f00dd074e22483e1042e1bec1c0837908b21fd461481d3021e118213ccea704f209f2046cb7d16f62e040468b568593152c7da42439756319c6448b45191e090c64842b9894211ba155c043094e0caa101c2ab0f0e080a15ac4ef00a613a20c8c5c9098a15340c842a99c6a0d5a045c49f01150a5601f884c85171f2c1cb4233882a0f22101c831108e0b3c42041f9807e20820e9c49d04ba074a0ecc145017106ee15c805303b106d610b8d1b043505f662c85d918a9058e0298570829b28fc56840ff89f20c9424b84b703ae11ec36482ec81bf00fc1f781311a0234940a78051003203fa05bc94b1ee224ca054c04b073d014e27180531d12027e6b08150813b08cc38040998d9e11e434d405389c6027404c83830f4a014a04cc4e30132027406f8202813b027c04e8e63166e027404f84e3015227ec69b40a9986e0d1c611409f813e3a2473184e301be085c2ad838306f23a0c19580111a6e02a40a680b70fea03441a38b66816f058c0688c29016e2ef20b1cb69016e2d520a6cb2f09f22bf41028b188153398c5a780df042e156c054862d02c6) (ReplayFast.packedGroup 6 0x1a0c09987090e9204de2038e44826700fc7bd8856825304a44d8803f10ae26f420387b6825304a408a89bd138a0284458810b04fd04c609889bc8253270c0948709138619f43a489bd014222c409284130b8504c63a4803f10ae028445883af026104a605083a11161028601f885705fa26340e18305138a19dc4de8125014210d4235874d0e1637ca050c0a105fa2632050c9bd0d06048401f8857060a049409480a1136e266c39780b5011e367a050c305137a1a0c090803f10ae0fbc09489b70e5e023c050818315de032400b4129938a00fc42b81c51c9a1d34385831e824f02943bd4125821626f2059c03f016503fe4de803f011e22c442b815b1c0626dc4cd860f14fe0dc471580fe821700fc1d7885681eb056417c898081df111c4de40cb85ea2602059c30111620c644e1812912ea0b44099812f10ae005c18189c501663464065828701dd02ce4e28a890e021b8438486c1016609540e183091002200c0fd827104ea19142a082f5130206040ac8245024a06742e880f51362049c085809302d61a643ac86e70512241423985150269042e0ac8551137903be0c0898080e312940f440599aba34d43458137057a14aa011c4290b71007e01f804c80331e9c145400b8bc202b41af400985fe03bc004800b0a960b6a005c1d10642194c004817f031203bc17d84ab1e6e14d4281800b1e161b6c4ff82ed00e232bc49f80c3041e0a946bf4009831203bc17d801f007e07441f7810b00320c84329865500120164011839c80b33a6c691805883130bec72c8fb681df00fc077417f857227fc6eb868f0862375c3478689057205440e882e91a4633c4152861901cd05ee1e38c7a82bb0524042846882ab014c1f7807f09be18e4411407f85da16b403f414f81d6044209dc37d072d00ae0158002820b041409d88f8820b041417e887a8277242c082887b123200fc1828921088603646c841058276244c485891908060574478890b0276244c48c8403007e20bc3e187bf020a248417f814e820b06f42ac8d05020904ee09d89211232242c0aa840f022a02720aac13b1242246417f81548277246401f882f02761efc0de87c30ab21d0c35f810511e2057617881559216053e2228d4f11f104ee48c840d1215029622380a4827300fc06c4131837e10ec76b41179f2e2ce2081c2231f4d011e7338046801b069c081800c8227036416485b8816f0eec13e40ad897e0bb2039c53f0edd018e303831a800b00fc0bc894b000a250449d8403016e018c17e807280c7018c4a9893b05fe00144a0894b080602da031c94b15021d343858a89126600144a0893b080604e2002c94b015a01cc49d800500c502b6056894a800b044c08b8933000a25442078d6e800b1054002411785fe018a089c44500c617442e2892d12a2044c17f893282270b4408b40ad860a018e49d895300c601cc33a803f106e07140bc840d08da1d343858a89027224ca031c1c9024200fc41b81c50262053c69f893b0802105402e8efb12a205e43a386af01ae02b403188d706ea044c49641398f921f1c2a18930822f27ac206893a822b1a142d887a08227235c17e89331296013c4a882d5031104162238543012a359a07fc03f033e06a41348d4a81ef04840e483ef053100b6016801e80b7117c02d40f391aa0ebc1db406984b601a412c825d16c103be72c804c81db075c0d940e983ca262206fc13b07f1033634281ea81970a3416240bf82ba0ec416340a99eee2d92053c31117a9027604e891a814b0aec540819702f61d0a04ec003013a00ec1d6891e813b0ebc41840918762000a040c7a51c5101be25a86cc80d32e1c12b8c04809b2134001402d80a608fa015c0d91bd216e2012c01303a60942011c1ab009a24fa000c02b1cf60004014802516b2008c6c3835316b9000603483890056008c0378081005a2c0c5848b0f0702127c6418d871cd20de4585847f07362c042ae84f900020d143878aff069e1d645838ad10a26069412a86f30c3e250c175818b1d7d0206034806f16420e045928b1f0712008c6c3837916462c74000870f0eb218b4568406f80d201bc0168b1880f30fbc231406f80d200ac5818b0f00de0f6c1ea8b07160a3a240d281fd161501be0348b0f16062be421a802b00463f3401185d506f60da4641806f1e062c12037c57d00de3a24585406f8b3e1dcc3ad8621093e1574210851303ce11d426b406d8d0a14c40dc4069805601a41f7806d0186031c091406d87de07dc0cc8caf00a2121c0914069828e00aa02fc25302f1016e345819a8057016c0158b8880b700bc0168b50805700ac5aa4055895e162c15e40458596016c09c4035981e35e45f9402783621f72005c0510151002609880df07f9000e0058c39000630d401380091cce30f2013c3551661002e02280031cc60542004c0270012002c7318226801701145cc8027177a00bc0018c351822127c2ed819318661664156828707be2a0c3ee80391cea1b2436886cf001603bc07686d91a3a1d4437a81130b46169416b8181037e2a2423c857b055e1c1438483bb0dde06745fc82c104de0922004c0451732000c61a8c110bb6009c5de849f005e0f7c5418b310f720d540048285017e00e461c86d10d9e03bc07681c31f6234743a88b6b0226168c066809d1511009e0228b99006a2cc4013805517ce)))) (q (q (ReplayFast.packedGroup 6 0xa8407e8035007e0fbc7348e890e323c6c20a814709b6000c42680d90f52185a007c29f01e210546aa8e83006a00fc1f785d5001e31fc01b8d611cc6033423e847f08be061474d804f00aa0fdc1d1842f042e0a3c02d82950192030c30b813b052600fc74180350baa355410b8e63019a0a3c02d8295055201a402f40559cc6117c01f81ab073a0132027c0f1001e3584240829f05ee01540d5807b0602013a02ace63006a10546b0847d1d36117c01f818d02760132007c03507de052c6a58335006a03c420a8d550f62352c6588067029604b414f8e83007e003c02a806d013e0254173809a813f090c26d80d8813712942f98f45021d01b63d88cb1029604b401a80f1082a35546a58067001e0a7c741803f0baa085c0af805b109a38d40734055829604b43d8810119620a7c07884151aaa3a0c01a803f07de175434280550c160dec036853101460e641fa8f67109a085c02d400f82020a7c07884151aaa100401a803f051e1a1402a860b06f6028c1cc884d13fe02f444f8f71001d019e2178e550b2601ea02dcbab19222f746448027893e009a02acfdd1962182a01ac03500aa17ec73d84af013d015601a84a51cd203c201ac03f082a3a0c02a8d871cc63a242f980110f620de43c2805b0cba007c2a68053042200d202dc41500aa398c74487b11b0e00441bc87850702007c6d183ca80ab105402a806700b61ec407f845f1bda0de425440679cce117c07c405b9cd239ec23e837908be3ef202ac3811d060e0c02a805b06f2026a02dce830702015420a806701762f641a680f5163d015601f83ef109a1a2c2a290011ed61c8c02d80550a8e28446f684af132e004400980151e9a028415940bb8706105403380bb17060d345818e67021502ee7418383082a019c1c080f506f202ec37640f59cce03d204dcb851926321c04d8bde8217105422f80f501f203fe1bc8caf1f7a1ec423e8e6881f335841bc8fbe81eb00fc22f83812002013205dc25d017503c60a88e631cce17ea077c0f9082e305204dc25d0135035e32983eb08a1025625284f10be6025205dc3f30176026c0d68c8681a7129411840cb9aa622ca05ac4a5056902ce11f809c816309341d940af82420822052c2ad05e23a2a050c79d004200dc11d409582e613b2049c1e104f101de546820280c30c0c02980610f8a014c03083ef09c209cc731833d0a9a27ec7cc407399ce07c2030c52d00a6398c7418687196e00ec01ac21b002f16e4001400f802e0c14007401793fe262c42a809512fe270422d87010dee1c243588607001e018c34081c30392048401a871b12e626bc1d88a490b7e2664133853f002e032403082e30482068471a40618242072430381c3032e055c6fe81a7011e218c180843512d624e201ac0631ae604bc1438f5f1c9e01740cb83b101ad003e457809512fe27fc4c5806310aa369438086f7014227047288df104821c2436086070e061d4c392868103861754007843508aa3dfc3138d691a4e329420c80930a1e1aec73280770ee20e241b4870f0069003e4ff898b10aa02544bf88af00c6369438086f7014227046f88241060e01cc12a87090d82394430386b102b2070c3fd87ff016602942cc82a7026a143c6df817701e20ec43408e5d15de034c05780b1048e0184007407780c61a0418488550ff61ffc03b40b382b20434152898502ed01de0db89990a7a114c05a8aeb045e01dc2c08df6814b369438086f71ca20a1c30387030ea61c243608681038602947bf8d691a4e329460b80930d7501ce42a81c300c6143402683b10db601cc00b40a583ea0ab40f98fcb12120b3c6b98972814327fc4c58063012a25fc42a88af02b21a041f785b1060624e41a0886508a610d44cc80a11fba1434036825f0aae005a050c0630c02063c2278e1d002d025604a82f51271025612a885513fe262c49c806307621a0417b88af023e292421a89991b520be4147406381ea271409982fb014222c407a89c5137a111c05289c30166041403182d3131a04943c4406381ea2714031811504aa04ca031c0a5138603d44e28671014222c44c680ef00c63dfc4c082f50265018e07a89c501de0284458898d0166041405289c305aa19c401f8857037a025449d80cb15121c0c3a987010dee1c2436086070302018c6f88d690c4e329466f86eb19a903be05080ef116103d605289c30166041405088b1007e215c17f898d0cfa0b541d087090d6203d41818005012a21945b2843501fd0296085898d02520494085898d137a00fc42b80a11162029408ac2fb1275042e4de80a1116204544e2810b06cd045601f89bd10ae04544d883af134102ce4de8131131a1a0c01f88571ef61c243a480b3138a049c08a8137136104c609480b3937a0284458803f10ae02cc0988004824f02cc0938133814222c4002803f10ae26f4098c1250149049e4e180a1116200fc42b80b3000a02540de83ef138a0bfc4c6867d1ef61c243a486c10d6226f40988e03136e266c3078127086a29fc1b8815702ce11a40bb810d1a95049e4de803f10ae028445881bd024a11aa059c0b3131a049c094c2ff1389049e059898d024a0284458803f10ae200440189bd05e6049c4c040b3807e215c09480b3026626c408a89c50cee056c3848f7a82b704544e28749014222c44de8125150104ce01f8857137a) (q (ReplayFast.packedGroup 6 0x2412a89891c723a2475b801a80e7005c00a80d280db00ac00b80931cf6054202cc015016a12f4038825500f2002c004855b0042086c01d8c1501263a240018b4f00da0d1c0408c5f179631840608c5c807710047d24019801603cc00140158d16005404d8073002b00ec00c800b000601b42a6865d1cc6138402c801480331a2c00c403b8d1600ea040c071017d01e67d88f408087399c0a484b880433a0c59680d90042000c0218b2c80a7085c73181d8808730541a78e6318310086021800300a6398c0108bd306fa0de45bf8c7300f2051c5c940798c420202010c0531cc60084114814506fa15741a2830d06f22fb410e8078804315740438e67006e398c10b834506fa0de403c8051028e081c04c80211726036c075808d19b2002c034817517a101e61868b7918ba09743ea40539cce00dc7318c7918d60d141be837918c22e0463a8281028e002c0578b9302ea01a2021ce671cc6010c63c8c6b00a60d1463040539cce2f5c0a38b9318ca31ac03c8b8100fa00bc7318c79006e31fc1408051040e085c0058149028201bc14a825500a60e6c04182e5016101e627c8e6318f2157412e8205029a085c1148c608087010c0018207028e399c01b8e63002e0a5406a80788087051c5c98e63006e31fc0218383028200d4001808b014e2f3c1ec806301de192c1ff800b0501022e0458c6307262dea045c7d90ee9010e733814701b600dc7318c7f070e022c10b80c7045201d40a2807901c20a5431080430159022e73380371cc6000c045855d00c6002c05540db933e2e4a06ccb2d18fe398c63b8c6901b20d3c60a40d9965a31fc6348e6318ee399c62c814701b208a41a28c5e81b331fc5ea8b93005e085c3ee86d11a3a036462f820708ee31c206cce6318fe0d1463b406f892a01bc0f6408187c20202023c23f0456011a06bce8902a1013e2ae8104806300c402740bb828202ea067c66301ad028e090813e813700242b740458ba2011204cc1210135020624e8ccd013236ba034c081075a033a02dc069038e016c05140cf875e07e2066c5571e9903260008002817b02f45d040c79d06085c08140c384422e4a045cc7318f22e4c637808b17a502fe1bc873a817b061c001405b8386016a01fc1f10d921c3c01f86210882300474c8c30807f07c4366875b1d463b445fb4023807e008a05dc3ef02b902e61f78468815b00fc3c9400d87de0032055c03f022501161f78044814700fc16640a1807e05e204fc3ef02d1026e1f78336812b0fbc0914083807e0ea2040c03f066501fe1f785d280f70fbc2084077807e080a039c3ef103901b601f85b880d300fc4224067807e38aa030c03f109d00861f7802080bf00fc41c405b807e207a02ac25900e610fa029c17b17ad013e01f807d015501361b08d0f046d011e00b8104800300fc000404380c2005a01dc009196d00b662a8c570c42313a000c009000100ae7318016804b05c40a74023926a20e44a68391124d006e252808106560f2c0124019801215ca00bc0090ae1002e0b180098a5e005c001800b06f61cec63f803b0012346c11585b8802f147c2948003001600ec0298c7f06f6346c00d828b062635740da85b8801714bc0058ff318fe00ec0da801700a608f2009c16507ed002e63f84ab1cd20dec09540099d0608fa000c013032a0e041bd85230a6605e40118e8907de12ac00c800b072a15e40aa85d5042e0e6c1c2861f1d06002400085951e22241c213849303821fda011c37b09563a0c6b0823f01720362009c02b06f612ac1c08e831e1e0cac6b08009002221340118525005a19742a98dc10856004c31887b10f09004e067841f002500b642687b1195d008e741802302f100ae180838109563cdc1c2837b1e1e068c657884c80470dec25582550702008c1c285351e6e0fbc4268caf05ba031c08d81a2804709541f7801b004621341c0848b09563df479b837b06be32bc70a8083015a06bc7c483430d29008e12a838109563df479b837b00460a3c70a838c80472b0c1c0803709b608fc06c401b9e1e0026156801b0076008c0048e670126011c115802a8047006c0168639003600ec1c083850956399c049804704560dec0018023023226cc748865700ee054c37d40238076068c011402d8a5e399c016401b87de12ac6b08639003610747db8f371d9201fc1e780da803718e42558d61007e0e0400d8301009a109410d8042809b00fc18084ab1ac2006c31c83810456010e06c8153186d006e0aa823e802b0aac10d401381b202fc26d400f801e00d400d8011002600540208043007a00dc0a58863009a0ab46b981510f62352c0278415006a00fc00f839d193e343c0af8ccf0b6203641478c36809f105401a803f0cc6195432e845f01463aec217804f109a0fd41478614809f117c32e865507de38d47fb8f4d01420a3c07080d90c29013600d8041006e0544021800f01260ab200dcd87001e35cc01f804f06563a0c6f6847d0902117c2fd841500aa007400d804d067e0fbc1ce8fbd06d20f1409180e480ab17ec20a845f006a00fc1f78003109a185c16c8e9b01c208ec06c404f801e00d45618ded019a117c6f68e83007e0fbc156811d0242000c147884d0822327a007c035007e003c09080fd054639a47448f0f009e120438c8185019a08cc147842b06d20132027c00f0082) (ReplayFast.packedGroup 5 0x74127825104ee004a00bcc7f0016095412e825900ce2d7c127894304ee0fda006c02703ca001c0a3805318fe03745d08017001a09545788f810062009405d400d804e0794003801700d6315c0a38ba10292050401b877518823584240800d01aa002403d801e802f0024003805318ae009c0a38ba10fba1b2436a81e50292003c0a08c7f01ba002c02e8021074e0514114809d00962fa4612804903fe0ac4157826d181602247c08bfd0eea13ec62080ed014a166c02b4007804e079401580511832001c064800a800f315c59c82850da23474014849f0a1a001c5b9803d06fa0e0c617802d189e015400b8ea317fa2e8412a833107c21e7a003cc570006143459c82850da21aac68e808f07f60e4c0038023185e0de462740518012009c0f2822b047e00ee08280338066000a01cc25d0c421e3423c8160805717ec33c802a806700042ae800a804f3a0c0048003004e0004005855d1792011c019814717123b9c1038bbf07b2018a019c297000500ae11580b2804f3a0c5e2402398ae2e841f0809680370d3c00140198012007a00acbc506a62c62003c019000e39ec59e8e89002a315a00cc1e5003239ec083401980123a24005825d03ca038c0e7859901520864082851103820a742de40078032000c005849b039e07c4366875b06f2001c2ae842106a62cda003c1e50006002c24d81cf03e21b4435586a31d122ce45b983fb19c2001c11580648033000c74481e50016011c2ae8b73002230ba00bce8903ca002c0018019002e2cdc26d8c4f040230b200cc2550145005e005862100063a240f28017022e011a00bc0291d461c9a008c3930005002e0088b3b0016051c741800b00222cec0198e63002e309c0288229027a050c241804d1fe6047404a8d6100f60214240800d01bd005e0088b3b1896398c1a48c548023002c74480168017002c59d801118960d4400140119d06002c59d8011002f315400ac35300050046004800b1676306c5e382251746024c2528c591fa217540138c430656004473882ee8017002402e8ba3006e398c62a8e83178e00bc18a805318360afc36786f50016312c7338149028231640be800f004e00e416b809d055a310c18c82af00d6120c0848e8b0b2a033c0b78efd013e122438a82e70d2209ec011400b9d062f1c7318c551746306c15f86cf0dea1b4468e8053005e17741e9834905ae310c61382af1cce08a405b848280133a0c03980090f2e002400a864b0b9e02d2004c017005601cc10d80150016002400c82fb06060bd41808059080a01dc47581cb00b608341d782128013002c00a802b00e602d425e821b00e200ec2a4806d00f2))) (q (ReplayFast.packedGroup 4 0x794003800d0cf217ec029809d00d608dc0078005006e0df41c180f7000601840b6839b042a004402685771996011421b82df04150046004800300d201847d587990195003e006802703ca0434003805d004219e42fd8c7f01ba014c04e8adf127e08dc03586cf0dea0b5c157800e800b003433c800700a60174010802703ca001463f80dd15be1b3c37a82d7055e17ec04e806b046e043449f800f8012014c0868c7f01ba00dc0018061019a01fc65780fb06f21172002c009001a19e42fd800718fe009c0f28053013a01ac007813d0286025404280e904d60014048805e801f00345ce801b17410036004800718fe002c01381e5028e014c0a4800f001a004c5d280c3013a0ab400b840b16a23c1c366875b00722e7c1bc8011172d005e0048c7f070601f405e80b900c60424249401380120034003805318fe002c009801700fa000c05c804e802f0024009800d000e014c00b80bb0075005e0048027000e31fc00681e501d2008a009c009004e00bc00681e5000e014c63f80dd001603ac00e8075022208dc0b88d6108fe005c009801f004709ac0198004803f0df41c18003007e01bc6164013804e001c0f28075046e358423f801304c6001c01381e500ea08dc63f8d6108fe004c00e801f04ee3b8200fc007004e07940a380428027) (q (ReplayFast.packedGroup 2 0x12741158291061d001e06b80031d12129400080070f62003c7418415006a00247d880c50df20e1a006c2c300090026001801102a20024115823f0019002600180090032032400580931f620ab43c882e50495004673d80411b0e0012004c0090141003e00484ce801b002409c400780120a52002c009004e) (ReplayFast.packedGroup 1 0x2000c73380048007398c000c0070006000400481171d06011a004c007001a000c000800b06a62dcc0688e83002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21495 : (runProg 6 (evenMask 217) (s21495,get4 s21495 0) p21495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h98 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s21495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4661 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,Z6007,Z941,Z941⟩,⟨Z2242,(R (R Z7410 u24 24) u88 88),Z2242,Z2242⟩,Z3124⟩,⟨⟨(R u65 Z226 65),Z5073,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R (R Z6372 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2527 113),(R Z7778 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z446 65),(R Z5288 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6723,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,(R u113 Z2731 113),Z3614⟩,⟨⟨Z702,(R Z5690 u106 106),Z702,Z702⟩,⟨(R u102 (R u98 Z1967 98) 102),(R Z6981 u92 92),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,(R u49 Z2927 49),Z3860⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4765,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z979,Z6091,Z979,Z979⟩,⟨Z2318,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2318,Z2318⟩,Z3194⟩,⟨⟨(R u102 Z282 102),(R Z5144 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1322 90),(R (R Z6399 u24 24) u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u113 Z2568 113),Z3352⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5311,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6760,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z2783,Z3683⟩,⟨⟨(R u79 Z743 79),Z5830,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z2035 36),(R (R Z7092 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R Z2987 u26 26),Z3998⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4836,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1023,Z6176,Z1023,Z1023⟩,⟨Z2358,(R (R Z7554 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z340 79),(R Z5189 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1367,Z6587,Z1367,Z1367⟩,(R u113 Z2624 113),Z3456⟩,⟨⟨(R u76 Z600 76),Z5405,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1817 u97 97),(R Z6856 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z2821 63),Z3758⟩,⟨⟨(R u15 Z762 15),(R (R Z5849 u106 106) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,(R (R Z7210 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3045 127),Z4242⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4897,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u94 Z1107 94),Z6264,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7659 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z401 u104 104),Z5235,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1470 u30 30),Z6659,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2684,Z3536⟩,⟨⟨(R u79 Z646 79),(R (R Z5490 u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1893 u38 38),Z6942,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2882 u24 24),Z3817⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5922,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2155,Z7287,Z2155,Z2155⟩,Z3093,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4694 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,Z6015,Z952,Z952⟩,⟨Z2248,(R (R Z7497 u24 24) u88 88),Z2248,Z2248⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z237 65),Z5080,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2533 113),(R Z7819 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5294 u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6727,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2744 113),Z3618⟩,⟨⟨(R u94 Z714 94),(R Z5733 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1977,(R (R Z7039 u24 24) u88 88),Z1977,Z1977⟩,(R u113 Z2946 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z6135,Z986,Z986⟩,⟨Z2338,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2338,Z2338⟩,Z3208⟩,⟨⟨(R u102 Z291 102),(R Z5168 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6460 u92 92),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2572 113),Z3376⟩,⟨⟨(R u15 Z531 15),Z5341,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 (R u98 Z1757 98) 102),(R (R Z6779 u24 24) u88 88),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,(R u102 Z2791 102),Z3697⟩,⟨⟨(R u79 Z747 79),Z5835,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2039,(R Z7152 u104 104),Z2039,Z2039⟩,(R Z2991 u26 26),(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4876 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1049,Z6200,Z1049,Z1049⟩,⟨Z2367,(R (R Z7558 u24 24) u88 88),Z2367,Z2367⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z346 79),Z5195,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),Z6600,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2635 113),Z3488⟩,⟨⟨(R u76 Z609 76),Z5411,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u36 Z1826 36),Z6872,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u127 Z2837 127),Z3762⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5855,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7214 u24 24) u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3056 127),Z4303⟩⟩,⟨⟨⟨Z173,Z4901,Z173,Z173⟩,⟨(R u94 Z1120 94),Z6280,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2477,(R (R Z7671 u92 92) u104 104),Z2477,Z2477⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5245,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 Z1481 94),Z6679,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R Z2694 u100 100),Z3560⟩,⟨⟨(R u79 Z658 79),(R Z5495 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),(R (R Z6951 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2886,Z3829⟩,⟨⟨(R Z885 u26 26),Z5959,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2217,(R (R Z7317 u24 24) u88 88),Z2217,Z2217⟩,Z3100,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4718 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,Z6040,Z966,Z966⟩,⟨(R u36 Z2256 36),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3154 127)⟩,⟨⟨Z249,(R Z5084 u112 112),Z249,Z249⟩,⟨(R u90 Z1265 90),(R (R Z6386 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7829 u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5299 u112 112),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2768,Z3654⟩,⟨⟨(R u15 Z727 15),(R Z5739 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2015,(R (R Z7082 u24 24) u88 88),Z2015,Z2015⟩,(R u113 Z2955 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z6147,Z1006,Z1006⟩,⟨Z2345,(R (R Z7545 u24 24) u88 88),Z2345,Z2345⟩,Z3215⟩,⟨⟨(R u15 Z305 15),(R Z5175 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,(R Z6483 u92 92),Z1343,Z1343⟩,(R u113 (R u98 Z2577 98) 113),Z3397⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5360,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1791,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1791,Z1791⟩,(R u102 Z2796 102),Z3719⟩,⟨⟨(R u79 Z752 79),(R Z5840 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z2049 36),Z7184,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u90 Z3004 90),Z4130⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1074,Z6212,Z1074,Z1074⟩,⟨(R u102 Z2383 102),(R (R Z7562 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3248 127)⟩,⟨⟨Z366,(R Z5201 u106 106),Z366,Z366⟩,⟨Z1401,Z6612,Z1401,Z1401⟩,(R u36 Z2664 36),Z3495⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z5415,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u36 Z1836 36),(R (R Z6887 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u127 Z2847 127),Z3773⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5863 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2139,(R Z7234 u92 92),Z2139,Z2139⟩,(R u127 Z3063 127),Z4338⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5060,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1150 u24 24),(R (R Z6296 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2510 49),(R Z7676 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z414 1),Z5255,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6688,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R Z2698 u100 100),Z3578⟩,⟨⟨Z671,(R Z5628 u112 112),Z671,Z671⟩,⟨(R u102 Z1906 102),(R (R Z6955 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z2908 u88 88) u104 104),Z3842⟩,⟨⟨(R Z889 u26 26),Z5968,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2224,Z7392,Z2224,Z2224⟩,Z3111,(R Z4538 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z6071,Z972,Z972⟩,⟨Z2295,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z270 u38 38),(R Z5095 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1287,(R (R Z6394 u24 24) u88 88),Z1287,Z1287⟩,(R u49 Z2545 49),Z3323⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5307 u112 112),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1606,(R (R Z6750 u24 24) u88 88),Z1606,Z1606⟩,(R Z2778 u38 38),Z3666⟩,⟨⟨(R u15 Z734 15),(R (R Z5819 u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2965,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4797,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1019 u88 88),Z6159,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2351,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2351,Z2351⟩,(R u94 Z3221 94)⟩,⟨⟨(R u79 Z328 79),(R Z5183 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,Z6579,Z1355,Z1355⟩,(R u49 Z2610 49),Z3417⟩,⟨⟨(R u79 Z556 79),(R (R Z5399 u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6803 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u63 Z2808 63),Z3745⟩,⟨⟨(R u79 Z757 79),(R Z5845 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2095,(R (R Z7206 u24 24) u88 88),Z2095,Z2095⟩,(R u63 Z3024 63),Z4222⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4887 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,Z6220,Z1083,Z1083⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z379 u24 24),Z5206,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z6636 u104 104),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,Z2669,Z3517⟩,⟨⟨(R u15 Z621 15),(R Z5457 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 (R Z1844 u34 34) 36),(R Z6910 u104 104),(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,Z2855,Z3810⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5869 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,(R Z7258 u104 104),Z2146,Z2146⟩,Z3086,Z4358⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5069 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z6350 u24 24) u88 88),Z1168,Z1168⟩,⟨(R u49 Z2518 49),(R Z7686 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z434 65),Z5265,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6714,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u49 Z2706 49),Z3591⟩,⟨⟨(R Z694 u30 30),(R Z5639 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z6973 u92 92),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,Z2912,Z3849⟩,⟨⟨Z913,Z5995,Z913,Z913⟩,⟨Z2237,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2237,Z2237⟩,(R Z3120 u92 92),Z4646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4663 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,Z6008,Z948,Z948⟩,⟨Z2243,(R Z7433 u92 92),Z2243,Z2243⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z227 65),Z5075,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2529 113),(R Z7780 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z447 65),Z5289,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6724 u104 104),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,(R u113 Z2732 113),Z3615⟩,⟨⟨(R u94 Z705 94),(R Z5694 u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z7002 u104 104),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,(R u49 Z2932 49),Z3861⟩⟩,⟨⟨⟨Z35,Z4767,Z35,Z35⟩,⟨Z980,Z6103,Z980,Z980⟩,⟨Z2319,(R (R Z7535 u24 24) u88 88),Z2319,Z2319⟩,(R Z3199 u30 30)⟩,⟨⟨(R u102 Z286 102),Z5146,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1324 90),Z6431,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2569 113),Z3357⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5312,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6761,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2787 102),Z3684⟩,⟨⟨(R u79 Z744 79),(R Z5832 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z2036 36),(R (R Z7093 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z2988 u26 26),Z4002⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4852 u106 106),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1025,(R (R Z6178 u24 24) u88 88),Z1025,Z1025⟩,⟨Z2360,(R (R Z7555 u24 24) u88 88),Z2360,Z2360⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z341 79),Z5190,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z6588,Z1382,Z1382⟩,(R u113 Z2632 113),Z3458⟩,⟨⟨(R u76 Z602 76),Z5406,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u36 Z1823 36),(R Z6864 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 Z2824 63),Z3759⟩,⟨⟨(R u15 Z766 15),(R Z5850 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,(R (R Z7211 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3049 127),Z4243⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4898 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u94 Z1110 94),Z6272,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7661 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5240 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1471 u30 30),Z6663,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2686,Z3538⟩,⟨⟨(R u79 Z648 79),(R Z5491 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1894 u38 38),(R (R Z6946 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2883 u24 24),Z3823⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5935,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,Z7288,Z2189,Z2189⟩,Z3094,(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4698,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z6019,Z961,Z961⟩,⟨(R u36 Z2250 36),(R (R Z7498 u24 24) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z238 65),(R Z5081 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),(R (R Z6378 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2534 113),(R Z7822 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z455,(R Z5295 u106 106),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6728,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2745 113),Z3619⟩,⟨⟨(R u94 Z716 94),(R (R Z5734 u106 106) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1978,(R Z7046 u104 104),Z1978,Z1978⟩,(R u113 Z2947 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z6136,Z990,Z990⟩,⟨Z2342,(R (R Z7540 u24 24) u88 88),Z2342,Z2342⟩,(R u94 Z3210 94)⟩,⟨⟨Z294,Z5169,Z294,Z294⟩,⟨(R u90 Z1334 90),(R (R Z6466 u92 92) u104 104),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 (R u98 Z2573 98) 113),Z3378⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5345 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),Z6791,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,Z2792,Z3701⟩,⟨⟨(R u79 Z748 79),Z5836,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2040,(R Z7154 u104 104),Z2040,Z2040⟩,Z2992,Z4038⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4879 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1070,Z6203,Z1070,Z1070⟩,⟨(R Z2369 u38 38),(R (R Z7559 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3242 63)⟩,⟨⟨Z353,Z5196,Z353,Z353⟩,⟨(R Z1392 u92 92),(R Z6604 u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2636 113),Z3489⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z5412 u112 112),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u36 Z1827 36),Z6875,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 Z2840 127),Z3763⟩,⟨⟨(R u79 Z786 79),(R Z5857 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7229 u92 92),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3057 127),Z4318⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4902,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1125 u88 88),Z6283,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2478,(R (R Z7672 u92 92) u104 104),Z2478,Z2478⟩,(R u127 Z3261 127)⟩,⟨⟨Z406,Z5246,Z406,Z406⟩,⟨(R u94 Z1482 94),Z6680,(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2695,Z3561⟩,⟨⟨(R u79 Z659 79),(R Z5499 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1900 102),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2896,Z3830⟩,⟨⟨(R Z886 u26 26),Z5960,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2218,(R (R Z7318 u24 24) u88 88),Z2218,Z2218⟩,Z3105,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z6046 u24 24) u88 88),Z967,Z967⟩,⟨(R u36 Z2259 36),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u127 Z3162 127)⟩,⟨⟨Z258,Z5085,Z258,Z258⟩,⟨(R u90 Z1267 90),(R (R Z6388 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2541,(R Z7830 u104 104),Z2541,Z2541⟩,Z3317⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5300,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6734 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2774 u38 38),Z3656⟩,⟨⟨(R u15 Z728 15),(R Z5743 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2016,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2016,Z2016⟩,(R u113 Z2956 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4791,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1012,Z6148,Z1012,Z1012⟩,⟨Z2347,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2347,Z2347⟩,(R u94 Z3216 94)⟩,⟨⟨(R u15 Z308 15),(R Z5176 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,Z6571,Z1344,Z1344⟩,Z2594,Z3399⟩,⟨⟨(R u79 Z550 79),Z5370,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,(R (R Z6800 u24 24) u88 88),Z1808,Z1808⟩,(R u102 Z2799 102),Z3721⟩,⟨⟨(R u79 Z753 79),(R Z5841 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2050,(R (R Z7188 u24 24) u88 88),Z2050,Z2050⟩,(R u90 Z3006 90),Z4190⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4884 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,Z6215,Z1075,Z1075⟩,⟨(R u102 Z2394 102),(R (R Z7563 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z376 u24 24),Z5202,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1403,Z6615,Z1403,Z1403⟩,Z2665,Z3496⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z5416,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1837 36),(R Z6894 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u127 Z2849 127),Z3774⟩,⟨⟨(R u79 Z792 79),(R Z5864 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2140,(R Z7235 u92 92),Z2140,Z2140⟩,Z3068,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5061,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1153 u24 24),Z6335,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2511 49),(R Z7682 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z415 1),Z5256,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1528 94),Z6691,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R Z2699 u100 100),Z3582⟩,⟨⟨Z676,(R (R Z5634 u106 106) u112 112),Z676,Z676⟩,⟨Z1911,(R (R Z6956 u24 24) u88 88),Z1911,Z1911⟩,(R (R Z2909 u88 88) u104 104),Z3845⟩,⟨⟨(R u90 Z901 90),(R (R Z5974 u24 24) u88 88),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2229,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2229,Z2229⟩,Z3114,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4761 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z6079,Z973,Z973⟩,⟨Z2300,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z272 u38 38),Z5116,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z6395 u24 24) u88 88),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u49 Z2546 49),Z3324⟩,⟨⟨(R u76 Z486 76),(R Z5308 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6755,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R Z2779 u38 38),Z3668⟩,⟨⟨(R u15 Z735 15),(R Z5820 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2027 u104 104),(R (R Z7089 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2968,Z3978⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4806 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1020 u92 92),Z6164,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2352,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2352,Z2352⟩,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z331 79),Z5184,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z6580,Z1356,Z1356⟩,(R u113 Z2621 113),Z3418⟩,⟨⟨(R u79 Z557 79),(R Z5400 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6804 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u63 Z2811 63),Z3746⟩,⟨⟨Z758,(R Z5846 u106 106),Z758,Z758⟩,⟨Z2104,(R (R Z7207 u24 24) u88 88),Z2104,Z2104⟩,(R u63 Z3025 63),Z4230⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4888 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z6223,Z1086,Z1086⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7653 u92 92) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨Z380,Z5207,Z380,Z380⟩,⟨Z1447,(R Z6652 u104 104),Z1447,Z1447⟩,Z2678,Z3524⟩,⟨⟨(R u15 Z622 15),(R Z5481 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,Z6913,Z1871,Z1871⟩,Z2859,Z3813⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5870 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2148,Z7262,Z2148,Z2148⟩,Z3087,Z4362⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5070,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1174,Z1174⟩,⟨(R u49 Z2524 49),(R Z7687 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z437 65),Z5266,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6716,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u49 Z2707 49),Z3595⟩,⟨⟨(R Z695 u30 30),(R Z5643 u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z6976 u92 92),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u49 Z2914 49),Z3854⟩,⟨⟨Z917,Z5996,Z917,Z917⟩,⟨Z2238,(R (R Z7406 u24 24) u88 88),Z2238,Z2238⟩,(R Z3121 u92 92),(R (R Z4657 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4678 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z949,Z6011,Z949,Z949⟩,⟨(R u36 Z2244 36),Z7484,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z232 65),Z5076,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1181,Z1181⟩,⟨(R u113 Z2530 113),Z7788,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z449 65),(R Z5292 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6725,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u113 Z2733 113),Z3616⟩,⟨⟨Z708,(R Z5698 u112 112),Z708,Z708⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z7019 u104 104),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,(R u113 Z2940 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4768,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z6114 u24 24) u88 88),Z984,Z984⟩,⟨Z2321,(R (R Z7536 u24 24) u88 88),Z2321,Z2321⟩,(R Z3200 u30 30)⟩,⟨⟨(R u102 Z288 102),(R Z5165 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6439,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u113 (R u98 Z2570 98) 113),Z3372⟩,⟨⟨Z512,(R Z5320 u106 106),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6762,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2789 102),Z3686⟩,⟨⟨(R u79 Z745 79),(R Z5833 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z2037 36),(R (R Z7094 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R Z2989 u26 26),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4855 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R (R Z6180 u24 24) u88 88),Z1037,Z1037⟩,⟨Z2361,(R (R Z7556 u24 24) u88 88),Z2361,Z2361⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z343 79),Z5191,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u92 92),Z6591,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2633 113),Z3460⟩,⟨⟨(R u76 Z604 76),(R Z5408 u112 112),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u36 Z1824 36),(R Z6865 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z2826 63),Z3760⟩,⟨⟨(R u15 Z767 15),(R Z5851 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7212 u24 24) u88 88),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3050 127),Z4254⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4899 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u94 Z1111 94),Z6276,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7666 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5243 u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 Z1478 94),Z6672,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2688,Z3553⟩,⟨⟨(R u79 Z656 79),(R Z5492 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2884 u24 24),Z3826⟩,⟨⟨Z864,Z5939,Z864,Z864⟩,⟨Z2203,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2203,Z2203⟩,Z3096,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4710 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,Z6023,Z964,Z964⟩,⟨(R u36 Z2253 36),(R (R Z7499 u24 24) u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z239 65),Z5082,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R (R Z6380 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2536 113),(R Z7824 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z459,(R Z5296 u106 106),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6729,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2753,Z3620⟩,⟨⟨Z719,(R Z5735 u106 106),Z719,Z719⟩,⟨Z2001,(R (R Z7054 u24 24) u88 88),Z2001,Z2001⟩,(R u113 Z2952 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4780 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z996 u24 24),Z6139,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2343,(R (R Z7542 u24 24) u88 88),Z2343,Z2343⟩,(R u94 Z3212 94)⟩,⟨⟨Z300,(R Z5173 u106 106),Z300,Z300⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6479 u92 92),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u113 Z2574 113),Z3380⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5349,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,(R (R (R Z6794 u24 24) u88 88) u92 92),Z1765,Z1765⟩,(R u102 Z2793 102),Z3703⟩,⟨⟨(R u79 Z749 79),(R Z5838 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z2047 36),(R Z7157 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u90 Z2995 90),Z4046⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,(R Z6208 u104 104),Z1071,Z1071⟩,⟨(R Z2370 u38 38),(R (R Z7560 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3244 63)⟩,⟨⟨Z354,Z5197,Z354,Z354⟩,⟨Z1393,Z6607,Z1393,Z1393⟩,Z2647,Z3491⟩,⟨⟨(R u76 Z613 76),(R Z5413 u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u36 Z1828 36),Z6879,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z2841 127),Z3764⟩,⟨⟨(R u79 Z787 79),(R Z5858 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2135 u97 97),(R (R Z7231 u92 92) u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3061 127),Z4322⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5057,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1129,Z6292,Z1129,Z1129⟩,⟨Z2479,(R Z7674 u92 92),Z2479,Z2479⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z408 1),Z5247,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1490,Z6683,Z1490,Z1490⟩,(R Z2696 u100 100),Z3572⟩,⟨⟨(R u79 Z660 79),(R Z5601 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1901 102),(R (R Z6953 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z2906 u104 104),Z3831⟩,⟨⟨Z887,Z5963,Z887,Z887⟩,⟨Z2219,(R Z7334 u92 92),Z2219,Z2219⟩,Z3108,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z6067,Z969,Z969⟩,⟨(R u76 Z2278 76),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3163 127)⟩,⟨⟨Z261,Z5086,Z261,Z261⟩,⟨(R u90 Z1268 90),(R (R Z6390 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2542 49),Z3318⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5301,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6746,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2776 u38 38),Z3661⟩,⟨⟨(R u15 Z730 15),(R Z5748 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2022,(R (R Z7086 u24 24) u88 88),Z2022,Z2022⟩,(R u113 Z2958 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4795 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6151,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2348,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2348,Z2348⟩,(R u94 Z3218 94)⟩,⟨⟨(R u15 Z309 15),(R Z5177 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,Z6572,Z1345,Z1345⟩,(R u49 Z2597 49),Z3412⟩,⟨⟨(R u79 Z551 79),Z5371,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1809,(R (R Z6801 u24 24) u88 88),Z1809,Z1809⟩,Z2801,Z3733⟩,⟨⟨(R u79 Z754 79),(R (R Z5843 u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2054 u38 38),Z7198,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u90 Z3009 90),Z4202⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4885 u106 106) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z6216,Z1076,Z1076⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7564 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z377 u24 24),(R Z5204 u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1412,Z6619,Z1412,Z1412⟩,(R u36 Z2666 36),Z3498⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z5436 u106 106),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u36 Z1838 36),(R (R Z6903 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u127 Z2850 127),Z3794⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,(R Z7236 u92 92),Z2142,Z2142⟩,Z3071,Z4350⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5062,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1154 u24 24),Z6339,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2514 49),(R Z7684 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z420 1),(R Z5261 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6703,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,Z2700,Z3585⟩,⟨⟨Z689,(R Z5635 u106 106),Z689,Z689⟩,⟨Z1913,(R (R Z6957 u24 24) u88 88),Z1913,Z1913⟩,(R (R Z2910 u88 88) u104 104),Z3847⟩,⟨⟨(R u90 Z904 90),Z5979,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2230,(R (R Z7402 u24 24) u88 88),Z2230,Z2230⟩,Z3118,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z6083,Z974,Z974⟩,⟨Z2303,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2303,Z2303⟩,Z3175⟩,⟨⟨(R Z273 u38 38),Z5125,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z6396 u24 24) u88 88),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u49 Z2548 49),Z3325⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5309 u112 112),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1629 u30 30),Z6756,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2781,Z3670⟩,⟨⟨(R u15 Z741 15),(R Z5824 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2028 u104 104),(R (R Z7090 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2977,Z3986⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4827,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6168,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2354,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2354,Z2354⟩,Z3224⟩,⟨⟨(R u79 Z334 79),Z5186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z6583,Z1364,Z1364⟩,(R u113 Z2622 113),Z3420⟩,⟨⟨(R u76 Z593 76),(R Z5401 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6805 u24 24) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u63 Z2814 63),Z3747⟩,⟨⟨(R u15 Z760 15),(R (R Z5847 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2108,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2108,Z2108⟩,(R u63 Z3036 63),(R Z4238 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4890 u112 112),Z141,Z141⟩,⟨Z1095,(R (R Z6238 u24 24) u88 88),Z1095,Z1095⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7656 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z390,(R Z5215 u106 106),Z390,Z390⟩,⟨Z1464,Z6655,Z1464,Z1464⟩,Z2680,Z3527⟩,⟨⟨(R u15 Z634 15),(R Z5488 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,Z6914,Z1885,Z1885⟩,Z2871,Z3814⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5903,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2149,(R Z7274 u104 104),Z2149,Z2149⟩,Z3091,Z4366⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5071,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R (R Z6366 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2525 113),(R Z7769 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z440 65),Z5267,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z6717 u24 24) u88 88),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u49 Z2719 49),Z3596⟩,⟨⟨(R Z696 u30 30),(R Z5648 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6978 u92 92),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u49 Z2920 49),Z3858⟩,⟨⟨Z922,Z5999,Z922,Z922⟩,⟨Z2240,(R (R Z7408 u24 24) u88 88),Z2240,Z2240⟩,(R Z3122 u92 92),(R (R Z4658 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,Z6012,Z951,Z951⟩,⟨(R u36 Z2247 36),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z233 65),Z5077,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1235,Z1235⟩,⟨(R u113 Z2531 113),(R Z7800 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z450 65),(R Z5293 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1550 94),Z6726,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2739 113),Z3617⟩,⟨⟨(R u94 Z711 94),(R Z5728 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7032,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u113 Z2943 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z6116 u24 24) u88 88),Z985,Z985⟩,⟨Z2328,(R (R Z7537 u24 24) u88 88),Z2328,Z2328⟩,(R Z3201 u30 30)⟩,⟨⟨(R u102 Z289 102),Z5167,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z6459 u92 92),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,(R u113 Z2571 113),Z3375⟩,⟨⟨(R u15 Z530 15),Z5325,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6765 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2790,Z3692⟩,⟨⟨(R u79 Z746 79),(R Z5834 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2038,(R Z7114 u92 92),Z2038,Z2038⟩,(R Z2990 u26 26),Z4018⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,Z6199,Z1046,Z1046⟩,⟨Z2364,(R (R Z7557 u24 24) u88 88),Z2364,Z2364⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z344 79),Z5193,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u92 92),Z6596,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2634 113),Z3465⟩,⟨⟨(R u76 Z606 76),Z5409,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u36 Z1825 36),(R Z6867 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 Z2834 127),Z3761⟩,⟨⟨(R u15 Z768 15),(R Z5853 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7213 u24 24) u88 88),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3051 127),Z4301⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4900 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1112,Z6279,Z1112,Z1112⟩,⟨Z2465,(R (R Z7669 u92 92) u104 104),Z2465,Z2465⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5244,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 Z1480 94),Z6675,(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2691,Z3559⟩,⟨⟨(R u79 Z657 79),(R Z5493 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,(R (R Z6950 u24 24) u88 88),Z1897,Z1897⟩,(R Z2885 u24 24),Z3828⟩,⟨⟨Z876,Z5955,Z876,Z876⟩,⟨Z2214,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2214,Z2214⟩,Z3099,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4714 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,Z6024,Z965,Z965⟩,⟨Z2254,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2254,Z2254⟩,(R u127 Z3153 127)⟩,⟨⟨Z247,Z5083,Z247,Z247⟩,⟨(R u90 Z1264 90),(R (R Z6382 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2538 113),(R Z7827 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z466,(R Z5297 u106 106),Z466,Z466⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2755,Z3642⟩,⟨⟨(R u15 Z726 15),(R Z5736 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2002,(R (R Z7068 u24 24) u88 88),Z2002,Z2002⟩,(R u113 Z2953 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4781,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z6144 u104 104),Z999,Z999⟩,⟨Z2344,(R (R Z7543 u24 24) u88 88),Z2344,Z2344⟩,Z3214⟩,⟨⟨(R u15 Z302 15),(R (R Z5174 u106 106) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R Z6482 u92 92),Z1341,Z1341⟩,(R u113 (R u98 Z2575 98) 113),Z3395⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5350,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u36 Z1770 36),(R (R Z6798 u24 24) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u102 Z2795 102),Z3716⟩,⟨⟨(R u79 Z751 79),(R (R Z5839 u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2048 36),(R (R Z7174 u24 24) u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3002,Z4126⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1072,Z6211,Z1072,Z1072⟩,⟨(R u102 Z2382 102),(R (R Z7561 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3247 63)⟩,⟨⟨Z364,Z5200,Z364,Z364⟩,⟨Z1399,Z6611,Z1399,Z1399⟩,(R u36 Z2657 36),Z3493⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5414 u112 112),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u36 Z1835 36),Z6884,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u127 Z2846 127),Z3765⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5859 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2137,(R Z7232 u92 92),Z2137,Z2137⟩,(R u127 Z3062 127),Z4326⟩⟩,⟨⟨⟨Z179,Z5058,Z179,Z179⟩,⟨Z1141,(R (R Z6294 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u49 Z2509 49),(R Z7675 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3264⟩,⟨⟨(R u1 Z411 1),(R Z5254 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1499,Z6684,Z1499,Z1499⟩,(R Z2697 u100 100),Z3575⟩,⟨⟨Z669,(R Z5604 u112 112),Z669,Z669⟩,⟨(R u102 Z1905 102),(R (R Z6954 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2907 u88 88),Z3832⟩,⟨⟨(R Z888 u26 26),Z5964,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2223,(R Z7339 u92 92),Z2223,Z2223⟩,Z3109,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z6068,Z970,Z970⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z269 u38 38),Z5087,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1277,(R (R Z6392 u24 24) u88 88),Z1277,Z1277⟩,(R u49 Z2543 49),Z3320⟩,⟨⟨(R Z484 u26 26),(R Z5303 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6749,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2777 u38 38),Z3665⟩,⟨⟨(R u15 Z732 15),(R Z5818 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2024 u104 104),(R (R Z7087 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2961,Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4796,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6155,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2349,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2349,Z2349⟩,Z3220⟩,⟨⟨(R u15 Z320 15),(R Z5179 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1350,(R Z6576 u104 104),Z1350,Z1350⟩,(R u49 Z2598 49),Z3415⟩,⟨⟨(R u79 Z555 79),(R Z5393 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1810,(R (R Z6802 u24 24) u88 88),Z1810,Z1810⟩,Z2806,Z3739⟩,⟨⟨(R u79 Z755 79),(R Z5844 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2084,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2084,Z2084⟩,(R Z3012 u106 106),Z4210⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4886 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1082,Z6219,Z1082,Z1082⟩,⟨Z2401,(R (R Z7565 u24 24) u88 88),Z2401,Z2401⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z378 u24 24),Z5205,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6632 u104 104),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,(R u36 Z2667 36),Z3510⟩,⟨⟨Z618,(R Z5447 u106 106),Z618,Z618⟩,⟨(R u36 Z1843 36),(R Z6905 u92 92),(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R u127 Z2852 127),Z3797⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5867,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R Z7237 u92 92),Z2143,Z2143⟩,Z3085,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5066 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z6344,Z1167,Z1167⟩,⟨(R u49 Z2515 49),(R Z7685 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z426 1),(R Z5264 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6713,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u49 Z2701 49),Z3589⟩,⟨⟨(R Z692 u30 30),(R Z5636 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1923 u97 97),(R (R Z6958 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R (R Z2911 u88 88) u104 104),Z3848⟩,⟨⟨(R u90 Z905 90),(R Z5983 u92 92),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2236,(R (R Z7403 u24 24) u88 88),Z2236,Z2236⟩,(R Z3119 u92 92),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4764 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z6087,Z978,Z978⟩,⟨Z2304,(R (R Z7531 u24 24) u88 88),Z2304,Z2304⟩,Z3177⟩,⟨⟨(R u102 Z277 102),(R Z5141 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z6398 u24 24) u88 88),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u49 Z2550 49),Z3326⟩,⟨⟨(R u76 Z496 76),Z5310,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6757 u104 104),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u102 Z2782 102),Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5828 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,(R (R Z7091 u24 24) u88 88),Z2029,Z2029⟩,Z2986,Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4831 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6172,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2355,(R (R Z7553 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z335 79),(R Z5187 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z6584,Z1366,Z1366⟩,(R u113 Z2623 113),Z3452⟩,⟨⟨(R u76 Z595 76),(R Z5404 u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6851,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u63 Z2815 63),Z3756⟩,⟨⟨(R u15 Z761 15),(R (R Z5848 u106 106) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2109,(R (R Z7209 u24 24) u88 88),Z2109,Z2109⟩,(R u63 Z3037 63),Z4241⟩⟩,⟨⟨⟨Z147,(R Z4894 u112 112),Z147,Z147⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6248 u92 92),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7658 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z400 u88 88),(R Z5218 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1465,Z6656,Z1465,Z1465⟩,Z2682,Z3531⟩,⟨⟨(R u79 Z645 79),(R Z5489 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1892 u38 38),(R (R Z6932 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2881 u24 24),Z3816⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5907 u92 92),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2152,(R Z7275 u104 104),Z2152,Z2152⟩,Z3092,Z4426⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5072,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z6368 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2526 113),(R Z7777 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z441 65),(R Z5285 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6722,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u113 Z2727 113),Z3613⟩,⟨⟨(R Z697 u30 30),(R (R Z5689 u106 106) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u102 Z1960 102),(R Z6979 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u49 Z2921 49),Z3859⟩,⟨⟨Z940,Z6000,Z940,Z940⟩,⟨Z2241,(R (R Z7409 u24 24) u88 88),Z2241,Z2241⟩,(R Z3123 u92 92),(R (R Z4659 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21495 ok21495)
