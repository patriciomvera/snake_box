import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 9002812842170206535722) (lf 57349)) (node (lf 1269903) (lf 131954482479168) (lf 1269903) (lf 1269903)) (node (lf 15906611405) (lf 1117024657037197356) (lf 15906611405) (lf 15906611405)) (node (lf 16175194347) (lf 14967079000) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3178861) (lf 111056580591684) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 918813493921415184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 8707773004689676255240) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 963853888912883736) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 1062926485121859596) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715094446217) (lf 113260637044780) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568800) (lf 123151745187880) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 1062972119552196658) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3342663) (lf 828760193877082162) (lf 1597579)) (node (lf 6509830161) (lf 1135019267223158860) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 981897974504865844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 5460866824533992112136) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 1099005860212703300) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 9298077826646756917264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973401625) (lf 1004392885984198664) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 8707529812508821061644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 981891931351760920) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9150666008041444212760) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 747678907909849108) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 138546787123240) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044840) (lf 1098979471933562936) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408153) (lf 8560118002699601379364) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 1098999267303784498) (lf 10000343173)) (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 1974497) (lf 9150566947541339553850) (lf 1974497) (lf 1974497)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 3506559) (lf 1098999268914397258) (lf 702640716170477700)) (node (lf 1966224) (lf 819738698689347608) (lf 1966224) (lf 1966224)) (node (lf 138003542139091) (lf 1099000913752653832) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 8707610877302113878028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83572884127876) (lf 918820090991108124) (lf 83572884127876) (lf 83572884127876)) (node (lf 94300641436780481776779288) (lf 927827290380206108) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1990891) (lf 91265841004582) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 8707691946493453205524) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230805) (lf 138551552344116) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174300683) (lf 1135043453861691432) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846266603) (lf 134148203995204) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 1062939679261392932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 945857082723811384) (lf 11208351879)) (node (lf 1035927981531652258) (lf 5756068777307456864272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089988771729391762) (lf 1135039055815114816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131123) (lf 765686708007419912) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892968591) (lf 107212047810576) (lf 9003074085033454960744) (lf 13892968591)) (node (lf 64325255864371) (lf 1116976278525018136) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766861) (lf 122604942458892) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599003) (lf 945832893065232396) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 112163272884264) (lf 14429905047) (lf 14429905047)) (node (lf 16980074653) (lf 8265123215508996046876) (lf 16980074653) (lf 16980074653)) (node (lf 7852564517) (lf 1004411579963850794) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 8707809040083765051412) (lf 17249050865) (lf 17249050865))) (node (node (lf 270351) (lf 963877535123947578) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 136347495432236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630956) (lf 120959835824202) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162419) (lf 9002839861568947552294) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 990893084500230186) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 927853684363739212) (lf 1564823) (lf 1564823)) (node (lf 1062970472097464460) (lf 102258876825652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 129757338239064) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 3285391) (lf 115454627168324) (lf 2885804043)) (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038939215151126) (lf 8265123247394833252438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1062924286098604040) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 878297595049787416) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 7600977376260437671960) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 8707908114877520871436) (lf 17249050869) (lf 17249050869))) (node (node (lf 828750302635278484) (lf 123156241842220) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 581699) (lf 918834384642424872) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 765702101170208804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260747) (lf 945853783786160178) (lf 1089541)) (node (lf 15100813469) (lf 981897981551394894) (lf 15100813469) (lf 15100813469)) (node (lf 13893214353) (lf 1080987063388209204) (lf 13893214353) (lf 13893214353)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 42333143965709) (lf 3244411) (lf 9002956972751445442630) (lf 42333143965709)) (node (lf 16040452267) (lf 8265123208911926280208) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 74773166587912) (lf 8120967257) (lf 8120967257)) (node (lf 70926621024345) (lf 738667309266403340) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7748434236364146507923) (lf 1116982327987077144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 85765396987932) (lf 66524279136297) (lf 66524279136297)) (node (lf 942147) (lf 90166329376804) (lf 942147) (lf 942147)) (node (lf 909407) (lf 9002776801278559600660) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 14698111115) (lf 14698111115)) (node (lf 14430101703) (lf 1080976068271767592) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 111057050353732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 945846087204765732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 909828284765208632) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 1080983770423492698) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728595) (lf 1080976068271767616) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 7453223270889304653832) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 107214866432035) (lf 1044950569250914386) (lf 918820095354028164)) (node (lf 32439150206995) (lf 963853888912687128) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003407855819) (lf 1004393985764278284) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 990885385905455116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475160) (lf 1008892084880932892) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 81369766592532) (lf 2105473) (lf 2105473))) (node (node (lf 10805813397) (lf 927848737836482614) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233316286277107722) (lf 113254932578348) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 8707908128071660404772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1044936275599753272) (lf 13356032135)) (node (lf 22542605918217) (lf 8264825971336519286800) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852466259) (lf 9298086866831360507980) (lf 7852466259) (lf 7852466259)) (node (lf 8121131109) (lf 9002812823478508863496) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143082815497) (lf 107212047908880) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 927825091356950552) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890863261) (lf 1098955282677751820) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846250203) (lf 1062926485121695756) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 123156241842216) (lf 31337759285257) (lf 31337759285257)) (node (lf 16912957596) (lf 100059182366760) (lf 16912957596) (lf 16912957596)) (node (lf 15638241445) (lf 122610311839786) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 1062930883168370708) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 1135014320964337722) (lf 778267) (lf 778267)) (node (lf 1679437) (lf 1008918473160097836) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1099000918181838922) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 1062940778772856870) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1062942977796112426) (lf 1335429)) (node (lf 2214830105) (lf 981896879892283468) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 117653516058676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 127558315901032) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3457393) (lf 14764671044) (lf 10403029131)) (node (lf 24741897609229) (lf 1008885487811067920) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 9003074032256896827400) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 878304192119652376) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 9150503878454858579992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 120956211945492) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980549869) (lf 738671707312914452) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 138549404860460) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1135007169977434152) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1004411580903374904) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8560054952304818077732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 1098976173398458418) (lf 4630585349)) (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 16175079631) (lf 1008906378532094006) (lf 16175079631) (lf 16175079631)) (node (lf 17248952557) (lf 8559919828922833928200) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 990907380299087946) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 702645107706527768) (lf 131403384971407) (lf 131403384971407)) (node (lf 12691900407449987498008) (lf 945830694914506760) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643749955258445950812216) (lf 8560027917512914272268) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3556974613) (lf 89620667007004) (lf 3556974613) (lf 3556974613)) (node (lf 66524816023605) (lf 963856087935975452) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 90166329540644) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 9002812830075578630164) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 13086752820) (lf 18143888187405) (lf 18143888187405)) (node (lf 1908935) (lf 1008923970718318632) (lf 1908935) (lf 1908935)) (node (lf 1117024664621465828) (lf 6376063044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 1062939679261229092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 1044936275599589432) (lf 4764803079)) (node (lf 125355399856260) (lf 1080987068958376032) (lf 125355399856260) (lf 125355399856260)) (node (lf 7718199315) (lf 1080977167783411776) (lf 7718199315) (lf 7718199315)) (node (lf 16443662515) (lf 8707601867903835865096) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 734170311808974864) (lf 1098999269451268178) (lf 5301739535)) (node (lf 102816619585683) (lf 1134990677302902808) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 76972189843468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 828739301813977100) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893331) (lf 10939105320) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 7896125283639350624284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 1044926379995160614) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 1098959680724041748) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832378013) (lf 1008913531129298998) (lf 14832378013) (lf 14832378013)) (node (lf 129207314784459) (lf 100059853537324) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 122610312069190) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3228003) (lf 1062970470687408184) (lf 9739988966106397196292)) (node (lf 57727112241161) (lf 7526974222785304559632) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852417045) (lf 8855446073854818779212) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028069) (lf 8707691939896383438856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 927848735286345744) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11363716797751741530148) (lf 1080947480969248792) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1008927827197264028) (lf 1004393986301149204) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020102025499227619436) (lf 990902978091761676) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48932092846089) (lf 138551552344104) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 123151745122344) (lf 516155) (lf 516155)) (node (lf 1099008067021611172) (lf 1099000916034355242) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195139) (lf 9003056024455457079316) (lf 3195139) (lf 3195139))) (node (node (lf 778255) (lf 113262784528448) (lf 778255) (lf 778255)) (node (lf 59928551661581) (lf 981897974504865836) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416012) (lf 122610312167506) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522871) (lf 1044926379995103270) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1062970469747884074) (lf 1335431)) (node (lf 2214797329) (lf 1080976071694614604) (lf 2214797329) (lf 2214797329)) (node (lf 13893197967) (lf 136347495432244) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 1099005860212703327) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624270987) (lf 3252619) (lf 127558113624132) (lf 13624270987)) (node (lf 1433647) (lf 1008885487811166224) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 122605479125012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 666609715228344332) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 918841536568459288) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 9150548914451132366872) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304993) (lf 1062930883168428052) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 8707601874500905631764) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 95668450885678) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 117653516058664) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 105015709204536) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 828752495953510436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 120958225154098) (lf 2483200005)) (node (lf 1351843) (lf 1008923975214694486) (lf 1351843) (lf 1351843)) (node (lf 1679505) (lf 8265069186607118663734) (lf 1679505) (lf 1679505)) (node (lf 2105585) (lf 666607516205088776) (lf 2105585) (lf 2105585))) (node (node (lf 112710479093899) (lf 3383707) (lf 1062960569982320714) (lf 112710479093899)) (node (lf 1966254) (lf 8264843990133075312664) (lf 1966254) (lf 1966254)) (node (lf 12765570287405265141786) (lf 120955406639112) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905775456441) (lf 6789149493632830849036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657349) (lf 878301993364799516) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 1116978477548273692) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1098968476817285156) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431))) (node (node (lf 1279038238836817932) (lf 117660831105076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15570878600) (lf 1117015860944044072) (lf 15570878600) (lf 15570878600)) (node (lf 7315742763) (lf 127550328922180) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 945846087607533604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 909828285704781880) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 1080987063388209216) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 747672310840082440) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 89619861667856) (lf 1062977062656868440) (lf 11745222795)) (node (lf 1089971177395601554) (lf 918817891967926296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 107214597963816) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 7896134290838605381660) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 8707773011286746021908) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345229) (lf 107214866481210) (lf 14832345229) (lf 14832345229)) (node (lf 120410416439435) (lf 113254932676652) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 945866978798223434) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 828753596807315494) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10268778631) (lf 3178857) (lf 9003074058645175894072) (lf 10268778631)) (node (lf 57728185999369) (lf 79167790317584) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852302357) (lf 8043744299713359953998) (lf 7852302357) (lf 7852302357)) (node (lf 136355885498596) (lf 1044909887320522760) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 88520417976457) (lf 1008895936393117712) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 828743701672427540) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756268) (lf 945832893468000268) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 101715094462613) (lf 10939269164) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564855) (lf 100059182432296) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 122607492431922) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 747687702660694052) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 119859854393408) (lf 1319055) (lf 1319055)) (node (lf 15906480331) (lf 1008926169741606956) (lf 15906480331) (lf 15906480331)) (node (lf 7584211023) (lf 1062972121699680338) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 8707908129171172032550) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 828755794488393770) (lf 90117)) (node (lf 1564827) (lf 136352529055808) (lf 1564827) (lf 1564827)) (node (lf 14832738445) (lf 8265069182209072152622) (lf 14832738445) (lf 14832738445)) (node (lf 16175194343) (lf 127550328922200) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 3244397) (lf 120959835652164) (lf 1812045835)) (node (lf 102816082649227) (lf 927820693310373904) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 8855446074954330406990) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 990907375869902856) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 1135014318145765392) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 1008889885857677336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 1098955282677694476) (lf 16980599021) (lf 16980599021))) (node (node (lf 101715631349897) (lf 113262784528428) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441222253865320480) (lf 131948911951912) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257831) (lf 1098976173398417458) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 8707610890496253411364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3162443) (lf 9002839868166017318962) (lf 1335443)) (node (lf 6510092321) (lf 1135019269370642508) (lf 6510092321) (lf 6510092321)) (node (lf 1695949) (lf 1008919572671742004) (lf 1695949) (lf 1695949)) (node (lf 1657395039200723048) (lf 6051162634893771505672) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 3539321) (lf 1099008059235991620) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 7896134284241535614992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 1004393985495842824) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122665) (lf 9002677717688710758412) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 1008895936929988632) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 85764860084252) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 1004396186398179364) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 927853678659469352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 1099000916973879352) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424537) (lf 8707691955289546227748) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 9003056040948131495986) (lf 11074084997)) (node (lf 29140078370853) (lf 1135024766928781398) (lf 29140078370853) (lf 29140078370853)) (node (lf 1843345) (lf 927853678659469376) (lf 1843345) (lf 1843345)) (node (lf 7986896947) (lf 6272631650169745866760) (lf 7986896947) (lf 7986896947))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 8707908148962381332554) (lf 7526974222789667537028)) (node (lf 1466419) (lf 83567179005976) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 666609717040283660) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 6789167508031340363788) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85771907383428) (lf 918823944650850332) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297241) (lf 1008892084880834588) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925315) (lf 122606687125542) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111))) (node (node (lf 10537361549) (lf 107214598045750) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385855918146) (lf 100059182432300) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 134155384815684) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 1098968476817227812) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 990907379091128376) (lf 13355835527)) (node (lf 1035923583015338118) (lf 684626310882066448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 7896134317226884448332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329415221) (lf 7453250292487068925960) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 819738698689445912) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733389981) (lf 120955675074572) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980598971) (lf 76971720081420) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 113262784528424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1523868) (lf 8855446047466539712540) (lf 1523868) (lf 1523868)) (node (lf 6778560549) (lf 1004418177033715754) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 9002956945263654748180) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 981891933633462330) (lf 778273) (lf 778273)) (node (lf 8634004080183119200394) (lf 927853678659469356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 1062960569982378058) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277107) (lf 909818389160558630) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8560118005998136262698) (lf 1106053)) (node (lf 1826967) (lf 927853686511222860) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 1008908577555300404) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 134148203937855) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3375473) (lf 120960372588612) (lf 2885902347)) (node (lf 1053944579064422562) (lf 8264925050528321617936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 8855446079352376918102) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1098953083654438920) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 89620398637080) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 7896125281440327368728) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1004418175557320724) (lf 1843297) (lf 1843297)) (node (lf 17249050861) (lf 9003074034455920082956) (lf 17249050861) (lf 17249050861))) (node (node (lf 828746454143238280) (lf 123158389325868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 1008906378532012072) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 101159633674296) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3375437) (lf 97862441009202) (lf 872488965)) (node (lf 10805780625) (lf 1008919577168183374) (lf 10805780625) (lf 10805780625)) (node (lf 1843407) (lf 1117015860944044084) (lf 1843407) (lf 1843407)) (node (lf 1974511) (lf 630578719186059272) (lf 1974511) (lf 1974511))) (node (node (lf 42334217707533) (lf 3375485) (lf 1098987168514900038) (lf 42334217707533)) (node (lf 11745419407) (lf 8855446040869469945872) (lf 11745419407) (lf 11745419407)) (node (lf 6510288921) (lf 122604673859592) (lf 6510288921) (lf 6510288921)) (node (lf 66527500640313) (lf 7453223273088327909388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 1116999920173121560) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 85766202294300) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 122606552907812) (lf 942115) (lf 942115)) (node (lf 115457138689183988937637950) (lf 801722102096216084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1135014320159031342) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 1117004865827602472) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 122609103093828) (lf 16175145189) (lf 16175145189)) (node (lf 3473693) (lf 90165859614756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 738671712145571973) (lf 3424599) (lf 945857082321043512) (lf 738671712145571973)) (node (lf 11074289796) (lf 1117012567442522202) (lf 11074289796) (lf 11074289796)) (node (lf 6107619411) (lf 1117004865827602496) (lf 6107619411) (lf 6107619411)) (node (lf 16577896691) (lf 738665111585325064) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379332) (lf 117660831105059) (lf 1062964968028831826) (lf 918820095555379332)) (node (lf 63225878454323) (lf 1008889885857480728) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410684874907) (lf 765688908842614796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 8560054939110678544396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 5838675991) (lf 5838675991)) (node (lf 16644513944) (lf 1080949679992602652) (lf 16644513944) (lf 16644513944)) (node (lf 1597603) (lf 122606687289382) (lf 1597603) (lf 1597603)) (node (lf 8658067577) (lf 120956211724308) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 963877534855512118) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385788735498) (lf 117653515960364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 108858027212870) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 8560054953404329705510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1062950674377670712) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 9150269686876188377104) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973368853) (lf 8265105227498765598796) (lf 5973368853) (lf 5973368853)) (node (lf 8121131061) (lf 828737102790721544) (lf 8121131061) (lf 8121131061))) (node (node (lf 10035172900632860393480) (lf 918823943845543952) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 963853888912785432) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218653) (lf 1099000914021089292) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 1098955282677530636) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 123158389325864) (lf 48929945329673) (lf 48929945329673)) (node (lf 16912957596) (lf 4295327784) (lf 16912957596) (lf 16912957596)) (node (lf 16443613413) (lf 1062942977796333610) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281824) (lf 1098959680724205588) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 188431) (lf 112161125400640) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 1080976068271767596) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 115455096979538) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424567) (lf 1098969576328691750) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 8707773023381373927466) (lf 1597573)) (node (lf 2214830097) (lf 981896882039767116) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 119852807749684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 129757136912479) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3482023) (lf 127550328864836) (lf 11476770955)) (node (lf 59926403964965) (lf 8264961079325340647440) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951430) (lf 9150593986731289870426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 6051198665889813790732) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 89620398735384) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 8265069170114444247064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922144) (lf 122610311659540) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980549853) (lf 7748371182666264117268) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 138551552344108) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 1008908577555300392) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 909828286174543928) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 801730898189238308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 9002902918560800620594) (lf 1409392645)) (node (lf 319523) (lf 1135020366734786638) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 1116992771199598646) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 8707493781512778776584) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8707809069770579001418) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 702645108243398680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 1004418174752014344) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 8707601870102859120652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3557007381) (lf 107212853051420) (lf 3557007381) (lf 3557007381)) (node (lf 31339638497305) (lf 981870486713892892) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 122606553071652) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 828743699860488212) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 112161125400628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630345) (lf 1117010363385823272) (lf 1630345) (lf 1630345)) (node (lf 1925227) (lf 14965997636) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 1098968476817063972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 1062950674377506872) (lf 4764852231)) (node (lf 1368103) (lf 1117015863829921888) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 1008923970718318656) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 878285499884830736) (lf 9003074072938827055186) (lf 5301985295)) (node (lf 133603213631667) (lf 83566373732376) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 122604942295052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 7453313345080875483148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 107214061027368) (lf 10268893319) (lf 10268893319)) (node (lf 12550824107) (lf 8265060165114212745244) (lf 12550824107) (lf 12550824107)) (node (lf 7852597349) (lf 1044957720237375526) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 1080971125167358006) (lf 10537312397) (lf 10537312397)) (node (lf 120410282221707) (lf 918834384642424876) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 1062972120894373958) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 828753595465138214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3260771) (lf 1098999267706437688) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 7600761199080276983824) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852466245) (lf 9150593979034708475980) (lf 7852466245) (lf 7852466245)) (node (lf 1135043461982863588) (lf 9002839845076273135624) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971768328) (lf 963877532305375248) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11363716797751741530132) (lf 1134990677303001112) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1135030266232520860) (lf 1004396185324437524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619436) (lf 8560199054298754662412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84628054252200188107210772) (lf 107214061027372) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 131948911886376) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1004403883919212594) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 9003074038853966594068) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 117658683621440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254455082893380) (lf 1008919572671741996) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1135037413930598604) (lf 1044950569250971730) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3326265) (lf 1062940778773020710) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1098999266766913578) (lf 1597575)) (node (lf 4362346521) (lf 1080976073842098252) (lf 4362346521) (lf 4362346521)) (node (lf 16040714439) (lf 138546787123252) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 1099005867393450088) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3408249) (lf 129757136912452) (lf 11476885643)) (node (lf 25841409253391) (lf 7896125277042280857616) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 630578720997998600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 8265123213309972791320) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345474209) (lf 1062972117538930708) (lf 141302345474209) (lf 141302345474209)) (node (lf 1056879) (lf 9002749779680795328532) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 107214061174830) (lf 10537361555) (lf 10537361555)) (node (lf 56630687948871) (lf 123151745286184) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 122607895248952) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424531) (lf 7453313358275015016484) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1062947375842787378) (lf 4630683653)) (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 16175079629) (lf 8265123229802647207990) (lf 16175079629) (lf 16175079629)) (node (lf 1990771) (lf 666607517547266056) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 3408255) (lf 1098989367538155594) (lf 86321394720901)) (node (lf 16107552912) (lf 9150287705672744402968) (lf 16107552912) (lf 16107552912)) (node (lf 12765696389844703002650) (lf 1062924286098661384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956283625) (lf 747674508521160716) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702645114753925252) (lf 878304192388087836) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023593) (lf 1134992876326191132) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 1099000915631702052) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 828743701202665492) (lf 2056415) (lf 2056415))) (node (node (lf 1279039888305586188) (lf 119859854393396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1663051) (lf 1135030259721961512) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 127558314950724) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 990907377748951076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 990902981044551736) (lf 10134560903)) (node (lf 100617059360903) (lf 1135039058432458864) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953375891) (lf 1117015860944044096) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 990883186613731336) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 89619861700624) (lf 1099005860212703320) (lf 13892706443)) (node (lf 1089973376418857106) (lf 963853888912719896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709890977997) (lf 945832893937762316) (lf 123709890977997) (lf 123709890977997)) (node (lf 114248065300118170422165562) (lf 8707691942095406694412) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14429642899) (lf 10939269160) (lf 14429642899) (lf 14429642899)) (node (lf 16845856939) (lf 8043708243428550230044) (lf 16845856939) (lf 16845856939)) (node (lf 7315693637) (lf 1004403883382341674) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 918836589504331834) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 119852807749676) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722466349) (lf 1004418179181199434) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440943) (lf 990893084231794726) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10268778629) (lf 3211625) (lf 909835981346619460) (lf 10268778629)) (node (lf 1400875) (lf 1008885487810969616) (lf 1400875) (lf 1400875)) (node (lf 1531287650886631492) (lf 8265105228598277226574) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 138554908754148) (lf 1062924286098440200) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 1004403881905946644) (lf 794719) (lf 794719)) (node (lf 1711438235534524524) (lf 990907376138338316) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 101715094462601) (lf 13086752812) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564847) (lf 4295393320) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 123156241842240) (lf 1564833) (lf 1564833)) (node (lf 13758980237) (lf 1080987063388209196) (lf 13758980237) (lf 13758980237)) (node (lf 7584210991) (lf 1098993765584724050) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 9003074048749571244070) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 7453313361573549899818) (lf 90119)) (node (lf 1826971) (lf 138549404860480) (lf 1826971) (lf 1826971)) (node (lf 15906480269) (lf 100059853537332) (lf 15906480269) (lf 15906480269)) (node (lf 16175194319) (lf 127558314950744) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 3309933) (lf 1044946171204288580) (lf 2885787659)) (node (lf 129205167055019) (lf 963849490866208784) (lf 129205167055019) (lf 129205167055019)) (node (lf 48934106488855) (lf 9150593980134220103758) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 9002956938666584981512) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 89620398538776) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 1080947480969347096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 1062970467734618124) (lf 16980599005) (lf 16980599005))) (node (node (lf 6789122479188201341064) (lf 119857706909740) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 138546787024936) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 9002758795676143108132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3195211) (lf 891810587452407858) (lf 1597587)) (node (lf 10805813401) (lf 963883583041880142) (lf 10805813401) (lf 10805813401)) (node (lf 15101190349) (lf 1008923970718318644) (lf 15101190349) (lf 15101190349)) (node (lf 1657395039200706664) (lf 6124949611188743929864) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559941) (lf 3187075) (lf 945864779305205830) (lf 15944059559941)) (node (lf 11745452199) (lf 8265069165716397735952) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 1004400582565707784) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 6125057699778824273932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 1008913529116033048) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 918820090991149084) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 974959) (lf 6789167512429386874900) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 963882476215304232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 108858027065412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 9002839860469435924516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 9003074055346641010738) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1008926176385433690) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1974417) (lf 963882476215304256) (lf 1974417) (lf 1974417)) (node (lf 8255332435) (lf 6789140484234552836104) (lf 8255332435) (lf 8255332435))) (node (node (lf 918813498284261508) (lf 13086556195) (lf 9003074068540780544074) (lf 918813498284261508)) (node (lf 32439284441139) (lf 918817891967893528) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139083) (lf 1004384090159480844) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 765688907030675468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85772108734596) (lf 918820090991370268) (lf 85772108734596) (lf 85772108734596)) (node (lf 12416630936) (lf 7527091322972686172188) (lf 12416630936) (lf 12416630936)) (node (lf 1925283) (lf 1004411579695415334) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 909808493555908628) (lf 1958079) (lf 1958079))) (node (node (lf 14832345243) (lf 918834390481076278) (lf 14832345243) (lf 14832345243)) (node (lf 99739700883462732043010058) (lf 4295393324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 1044956070835716132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9002956965054864048184) (lf 11208417415)) (node (lf 1035927981061849222) (lf 684626312492679184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 8043708269816829296716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 8707628889501600137224) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 83567179104280) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766813) (lf 1044912086343999500) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 120955674853388) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 117660831105064) (lf 1253401) (lf 1253401)) (node (lf 2064570) (lf 9298167905236374257692) (lf 2064570) (lf 2064570)) (node (lf 15906709733) (lf 93464864423978) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 120956211888148) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 1008913531397734458) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 963882476215304236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 1062972121162809418) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309875) (lf 91265371242534) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8707691958588081111082) (lf 1138821)) (node (lf 1826959) (lf 963882481382768716) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 112155286831156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 134155384815704) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3408241) (lf 1062964968028782660) (lf 5033517067)) (node (lf 1053937981793255562) (lf 79169132593168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1044956068956667912) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 107212584681496) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922200) (lf 81370236518420) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17249050845) (lf 6272631656766815633428) (lf 17249050845) (lf 17249050845))) (node (node (lf 828750302635278472) (lf 131952334995500) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 680003) (lf 1080963973643681832) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 101161445654584) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 765702102512386084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 120958224990258) (lf 1409359877)) (node (lf 15100813465) (lf 1008919579315667022) (lf 15100813465) (lf 15100813465)) (node (lf 1974479) (lf 1135030259721961524) (lf 1974479) (lf 1974479)) (node (lf 16175177961) (lf 7453115184498247565320) (lf 16175177961) (lf 16175177961))) (node (node (lf 42334217805837) (lf 3391869) (lf 1098999268645961798) (lf 42334217805837)) (node (lf 16040452263) (lf 9150593946049359642640) (lf 16040452263) (lf 16040452263)) (node (lf 8120901657) (lf 1004411577682149384) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950943320) (lf 738667310608580620) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 29139004497941) (lf 89620666974236) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 918820090991181852) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 1004411579561197604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 7748434233061047418900) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 107214866432052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430036103) (lf 1135019264605519912) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 115455096930372) (lf 16712016101) (lf 16712016101)) (node (lf 3490077) (lf 120957285466148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3490135) (lf 101160975892536) (lf 1105927)) (node (lf 15302172834) (lf 1135026965952036954) (lf 15302172834) (lf 15302172834)) (node (lf 5839151123) (lf 1135019264605519936) (lf 5839151123) (lf 5839151123)) (node (lf 16846332147) (lf 990882087102087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 119859854393379) (lf 1098993765584666706) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 1080947480969150488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 1004400582834143244) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410180968632) (lf 990889783952031756) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 1116978477548437532) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 120957419905062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 1044916484390289428) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813389) (lf 981891933365026870) (lf 10805813389) (lf 10805813389)) (node (lf 120410416455883) (lf 123151745187884) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 122608834773062) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 801731997700866086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1098979471933505592) (lf 1122313)) (node (lf 31338833174537) (lf 702640709660016656) (lf 31338833174537) (lf 31338833174537)) (node (lf 7852417093) (lf 9150548943038434689100) (lf 7852417093) (lf 7852417093)) (node (lf 8389566517) (lf 828737104132898824) (lf 8389566517) (lf 8389566517))) (node (node (lf 1224988445433233416) (lf 918841536031588368) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 981868287690702872) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053652125) (lf 738671709124853780) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846119099) (lf 7748542315054057996300) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 131952334995496) (lf 48932092846101) (lf 48932092846101)) (node (lf 2064540) (lf 112155286667304) (lf 2064540) (lf 2064540)) (node (lf 15906676901) (lf 1062972119015325738) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 1062970468271489044) (lf 3162371) (lf 3162371))) (node (node (lf 516119) (lf 112163272884288) (lf 516119) (lf 516119)) (node (lf 42336231399437) (lf 1117004865827602476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 122609640079442) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473719) (lf 8707773021182350671910) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 990907378151604266) (lf 1138823)) (node (lf 4362346525) (lf 1008918477656555596) (lf 4362346525) (lf 4362346525)) (node (lf 13893198023) (lf 123151745286196) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 134155183489119) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3506545) (lf 129749620555844) (lf 13624254603)) (node (lf 59926403964941) (lf 8264979093723850162192) (lf 59926403964941) (lf 59926403964941)) (node (lf 999917328870719638) (lf 9150666047623862812768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 6272559594774731063308) (lf 16577880247) (lf 16577880247))) (node (node (lf 82814444134824463330082835) (lf 107212584779800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 9150512885654113337368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 1044916484390510612) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980484317) (lf 738671708655091732) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107144219) (lf 878301994572759086) (lf 6107144219) (lf 6107144219)) (node (lf 6778626117) (lf 112155286831144) (lf 6778626117) (lf 6778626117)) (node (lf 62129454243881) (lf 1004413779926663224) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 801730899531415588) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 9002920932959310135346) (lf 2483134469)) (node (lf 352291) (lf 1135020368882270286) (lf 352291) (lf 352291)) (node (lf 1843405) (lf 8265060179407863906358) (lf 1843405) (lf 1843405)) (node (lf 17248952553) (lf 6051198663690790535176) (lf 17248952553) (lf 17248952553))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 9002956974950468698186) (lf 81000834017453136196747268)) (node (lf 16174669969) (lf 702645109048705048) (lf 16174669969) (lf 16174669969)) (node (lf 67626072694859) (lf 74773166751752) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 6272640659568023879692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83417800140907063963435012) (lf 878297595318222876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 1008892084880769052) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 122610311790628) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 7305739396888977145876) (lf 2105535) (lf 2105535))) (node (node (lf 1279039888305635348) (lf 112163272884276) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15637995657) (lf 1135024762163740712) (lf 15637995657) (lf 15637995657)) (node (lf 8255283307) (lf 14764728388) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 8560199067492894195748) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 1098979471933341752) (lf 4764917767)) (node (lf 30239724216359) (lf 1117015865977405536) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 1080981565829988416) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 747672309497905160) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 129757136912472) (lf 11745239183)) (node (lf 837769598262853778) (lf 819738698689380376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 891789698409218060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 828739303156154380) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 10939170856) (lf 12282175639) (lf 12282175639)) (node (lf 12550824091) (lf 8855355975473992138780) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 1062972118746890278) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 1116999922186387510) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206375243915) (lf 102258876825644) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722712109) (lf 1098987168514957382) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309867) (lf 7305739406784581795878) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 3309923) (lf 8707908139066776682552) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 8264843985735028801552) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973254165) (lf 9298167931624653324364) (lf 5973254165) (lf 5973254165)) (node (lf 1135043461982863588) (lf 909801896486141960) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 981874338628845584) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741415444) (lf 819738699360550936) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1135028616763637916) (lf 1004400583371014164) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1711438235534573684) (lf 8707773006888699510796) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 84628054252200188107210760) (lf 13086654508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 136347495268392) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 97861098790962) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 117660831105088) (lf 1319067) (lf 1319067)) (node (lf 1495254455082893324) (lf 1008923970718318636) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1135039063399366860) (lf 1044957723190165586) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359035) (lf 1098969576328855590) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8707908131370195288106) (lf 1204363)) (node (lf 6509830169) (lf 1117004868713644108) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 927853678659469364) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 1099008059235991647) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3424633) (lf 134155183489092) (lf 13624369291)) (node (lf 61026049810471) (lf 8265060158517142978576) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288983) (lf 666607518017028104) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 666609716570521612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 963859940656201752) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 8855446045267516456984) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564941984) (lf 1098983322371915796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 6789149498030877360148) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 918841538044854318) (lf 10537361547) (lf 10537361547)) (node (lf 47834057990151) (lf 131948912050216) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 120958627864632) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277077) (lf 828752497295687716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 1098976173398622258) (lf 4630814725)) (node (lf 1400995) (lf 1080981571400237142) (lf 1400995) (lf 1400995)) (node (lf 15101173905) (lf 1080966172667019322) (lf 15101173905) (lf 15101173905)) (node (lf 7852679251) (lf 8707529810309797806088) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479126669) (lf 3441023) (lf 1044956073385853002) (lf 112710479126669)) (node (lf 16107552912) (lf 83565836828696) (lf 16107552912) (lf 16107552912)) (node (lf 12765696389844702937114) (lf 1062972116733624328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141303956283577) (lf 7453232280287582666764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 702645114753925252) (lf 89620667170844) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 85766202359836) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 990893083023835156) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 123156241842228) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 1117024657037197352) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 129749620613188) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 120957285629988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8560199078488010473528) (lf 11208302727)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 1135030259721961536) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 107212047745040) (lf 1099008059235991640) (lf 11745222791)) (node (lf 31339638579237) (lf 1008889885857513496) (lf 31339638579237) (lf 31339638579237)) (node (lf 139103322218715) (lf 1004418175020449804) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 9002839847275296391180) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 13086752808) (lf 12282159239) (lf 12282159239)) (node (lf 16845856923) (lf 8265069172313467502620) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 93464864260138) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 945837291514511380) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 918841538850160698) (lf 270363) (lf 270363)) (node (lf 129207314768011) (lf 123151745286188) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792233005) (lf 111057050468426) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457327) (lf 8560118003799113007142) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10268844169) (lf 3309929) (lf 108857557303364) (lf 10268844169)) (node (lf 32438747504683) (lf 1116971880478474256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531287650886631444) (lf 8265123242996786741326) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 138555110105316) (lf 1098953083654275080) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940489) (lf 1080953530431176720) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 918817891968090136) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 81370236354580) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 8707809035685718540300) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88520954912905) (lf 112161125400620) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669792) (lf 112155286732840) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 1004418177570586674) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 747687704002871332) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 123158389325888) (lf 1826977) (lf 1826977)) (node (lf 130306960629963) (lf 1117015860944044076) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449960495) (lf 1099000918718709842) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 801734196724121642) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 828755795830571050) (lf 155655)) (node (lf 1237135) (lf 138551552344128) (lf 1237135) (lf 1237135)) (node (lf 130306960629901) (lf 1008906378532012084) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 129749620613208) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 3342701) (lf 1098989367538040900) (lf 5033271307)) (node (lf 129204361715851) (lf 1008885487811002384) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151174) (lf 9298167932724164952142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 1044909887320686600) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 107212584583192) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 1116976278525181976) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 1098999264753647628) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720660063086346376) (lf 119859854393388) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 100059853537320) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1098976173398679602) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 6789167521225479897124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 909824986230325298) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 981897979403911246) (lf 10805813393) (lf 10805813393)) (node (lf 16174932173) (lf 1008926169741606964) (lf 16174932173) (lf 16174932173)) (node (lf 16175194345) (lf 6272523563778688778248) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 3219847) (lf 990907380030652486) (lf 24740957921293)) (node (lf 11745452175) (lf 8265105194513416765456) (lf 11745452175) (lf 11745452175)) (node (lf 66526426882073) (lf 1004403881100640264) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077753) (lf 6789140486433576091660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 1080971123154092056) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 1116978477548240924) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 1004403882979688484) (lf 942187) (lf 942187)) (node (lf 974943) (lf 8707628896098669903892) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 1008918473160097832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 122608834625604) (lf 16712016103) (lf 16712016103)) (node (lf 3375389) (lf 909817289648930852) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 891813885987291192) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 1080983768276009050) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1080987069697327248) (lf 1008918473160097856) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8255332403) (lf 738665110243147784) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095555379338) (lf 107214061027363) (lf 120960372637778) (lf 918820095555379338)) (node (lf 63225610018867) (lf 927825091356852248) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510733373595) (lf 738667311078342668) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 765688908372852748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 918841536836894748) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 918820090991345692) (lf 16644513974) (lf 16644513974)) (node (lf 1990851) (lf 909818390569893926) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 945837291111743508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 918841538581725238) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291179273090748661770) (lf 112155286732844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 1062970469345230884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 120958627807288) (lf 13355901063)) (node (lf 31338833174565) (lf 7526956208386795044880) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973368901) (lf 8265069198701746569292) (lf 5973368901) (lf 5973368901)) (node (lf 68727597867061) (lf 801715505026449416) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 89619861864464) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 918817891967991832) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218701) (lf 1062926485121916940) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846315707) (lf 1044912086343778316) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 119859854393384) (lf 13745439023113) (lf 13745439023113)) (node (lf 16912957596) (lf 3490021416) (lf 16912957596) (lf 16912957596)) (node (lf 16443580645) (lf 122606955724842) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 1044916484390453268) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 981896874993221676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639757) (lf 1098989367538212938) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424565) (lf 1044926379994939430) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 9002839863767970807850) (lf 1204357)) (node (lf 8191210140627507527822) (lf 963882483530252364) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 113254932676660) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 127558113624159) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 3441009) (lf 1098993765584617540) (lf 9597722763)) (node (lf 1053944578863022218) (lf 927820693310439440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164759) (lf 9298167937122211463254) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130775) (lf 8707908112678497615880) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 878301993096364056) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 8855355973274968883224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315872) (lf 122605479329812) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 139104664527069) (lf 6789140490831622602772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 131954482479148) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630403) (lf 1116992771199516712) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 122607895085112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 990885387516067876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 1044932977064706098) (lf 2483101701)) (node (lf 1008894837687255184) (lf 1080977171206242382) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695889) (lf 918834384642506806) (lf 1695889) (lf 1695889)) (node (lf 16175177961) (lf 630578720528236552) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 945866978328461386) (lf 80999653353768227677749252)) (node (lf 16040452239) (lf 9298167898639304491024) (lf 16040452239) (lf 16040452239)) (node (lf 66526963769369) (lf 909801897895477256) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 990882087370522636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946361877) (lf 107212853018652) (lf 1946361877) (lf 1946361877)) (node (lf 35737953542169) (lf 927827290380140572) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 1004418176631062564) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 801722103438393364) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 10939269172) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 1008919572671741992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 122609640030276) (lf 16712081641) (lf 16712081641)) (node (lf 3522845) (lf 1044925280483311652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 120958627643448) (lf 2617319431)) (node (lf 125355399856260) (lf 1080987066810892384) (lf 125355399856260) (lf 125355399856260)) (node (lf 7718264915) (lf 1008919572671742016) (lf 7718264915) (lf 7718264915)) (node (lf 16443662547) (lf 8560027915313891016712) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 123158389325859) (lf 1062970472432238674) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1116976278524985368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 828739303625916428) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 9002812825677532119052) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 7600977378459460927516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 122610311807014) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 1062930883168206868) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 1008906383028650038) (lf 121506840682637) (lf 121506840682637)) (node (lf 129206509478091) (lf 131948911951916) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 120959567388742) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 8707664934791293583398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 1044956072177893432) (lf 22541666230281)) (node (lf 57728185999399) (lf 702640711002193936) (lf 57728185999399) (lf 57728185999399)) (node (lf 5570600981) (lf 8265123241897275113548) (lf 5570600981) (lf 5570600981)) (node (lf 139104933028083) (lf 8560117987306438590472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784716) (lf 927831143100301328) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 1008889885857579032) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135030266232520908) (lf 1004392886789505044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072701) (lf 909804096448970764) (lf 2072701) (lf 2072701))) (node (node (lf 48930482233353) (lf 131954482479144) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 117653515894824) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1098971775352168490) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 1098999265290518548) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 113260637044800) (lf 778263) (lf 778263)) (node (lf 59928551710733) (lf 963883575726948396) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152652) (lf 120960372695122) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3506487) (lf 990907377883168806) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1062942977796276266) (lf 1204359)) (node (lf 6509830173) (lf 1008918479804039244) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 131948912050228) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 134155385667700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3539313) (lf 134148203937860) (lf 11476787339)) (node (lf 59926403915789) (lf 918813493921579024) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951382) (lf 9298240000213807661152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 918823944382414872) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265105198911463276568) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 1044957719029415956) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 990882087907393556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 878304193596047406) (lf 3959644179) (lf 3959644179)) (node (lf 11953940561512599404548) (lf 113254932676648) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 1004418177973239864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 9002812838871671652388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 945853784188928050) (lf 4630618117)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 1974477) (lf 9150503894947532996662) (lf 1974477) (lf 1974477)) (node (lf 1974505) (lf 6789068426640514777096) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720907) (lf 3359103) (lf 120959835766858) (lf 86321394720907)) (node (lf 1425552) (lf 7526974227183351070744) (lf 1425552) (lf 1425552)) (node (lf 50033349713947) (lf 122604674023432) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 6567788564747913576460) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86321931657363) (lf 107212853116956) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279119897) (lf 1080949679992438812) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 7453313349478921994260) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635340) (lf 113262784528436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1908873) (lf 1080987063388209192) (lf 1908873) (lf 1908873)) (node (lf 7315742795) (lf 14967078980) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 8707773020082839044132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 891813887195267128) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 1080983764853276736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 7453232278088559411208) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 878287698908119056) (lf 134155183489112) (lf 13892722831)) (node (lf 1089973376620322978) (lf 83567179038744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 990893082486964236) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429659287) (lf 13086654504) (lf 14429659287) (lf 14429659287)) (node (lf 16845856947) (lf 9150503880653881835548) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 1098969576328912934) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 990902978628632596) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345237) (lf 1135014320695902262) (lf 14832345237) (lf 14832345237)) (node (lf 129207314800843) (lf 112155286831148) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 1099000917913403462) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 7453313359374526644262) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 9003056044246666379320) (lf 84122371432583)) (node (lf 57727112224777) (lf 9150287701274697891856) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852466197) (lf 9150666036628746534988) (lf 7852466197) (lf 7852466197)) (node (lf 138555110105330) (lf 74772696825864) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1187983) (lf 981891930814890000) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 1135030266232406172) (lf 828743699524943892) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1711438235534573676) (lf 9002920912068589207564) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 84122774184073) (lf 107214866432044) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 138546786959400) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 97862910771250) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 6789149506826970382372) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 119857706909760) (lf 1319063) (lf 1319063)) (node (lf 14832738507) (lf 1117010363385823276) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 1062964968028889170) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 1044956070969933862) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 828760192534904882) (lf 1335435)) (node (lf 4362346513) (lf 1117004870861127756) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 1008918473160097844) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657386792662171752) (lf 1099008066416705644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624500363) (lf 3449251) (lf 1062977062656868420) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 9150503874056812068880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120901719) (lf 1004384089891045384) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 990873291277369356) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 9150593950447406153752) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 747678906567671828) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 136347495432232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 1062972119954849848) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375385) (lf 990893084097576996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 1062970470284754994) (lf 9463472261)) (node (lf 1466531) (lf 1117010366271782998) (lf 1466531) (lf 1466531)) (node (lf 16174915729) (lf 8265060181606887161914) (lf 16174915729) (lf 16174915729)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093893) (lf 3473791) (lf 1062970471895367754) (lf 112710479093893)) (node (lf 16107552912) (lf 83566373699608) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 1098953083654496264) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 8560036924712169029644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85772108734610) (lf 107212853215260) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524279021593) (lf 918820090991247388) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 1004403883113906214) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 8560117993903508357140) (lf 2023647) (lf 2023647))) (node (node (lf 10537361557) (lf 123158389325876) (lf 10537361557) (lf 10537361557)) (node (lf 58829979623499) (lf 1135039055815114792) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960235) (lf 129757338239044) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 1044925280483475492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 8707773031077955321912) (lf 13355786375)) (node (lf 819750800901554310) (lf 1135043458626453624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 1117024657037197376) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 8707610875103090622472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 1099008066215379052) (lf 13892706439)) (node (lf 31339638579221) (lf 1080947480969183256) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890977949) (lf 76972190007308) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 909804095509397516) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 112161125400616) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 122606955561002) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 990907376675209236) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 927848738104918074) (lf 270359) (lf 270359)) (node (lf 8634058124478226456770) (lf 131948912050220) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 122609103208522) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506479) (lf 8707691956389057855526) (lf 3506479) (lf 3506479)))) (node (node (node (lf 684626317392527492) (lf 3342697) (lf 945866977925742660) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 79168327221264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531287650886516756) (lf 8855419053356566134862) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2023543) (lf 8560199052099731406856) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1080971122617221136) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 927825091357048856) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 122605479165972) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 120955675017228) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101715631349909) (lf 112163272884268) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320504) (lf 117653515960360) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577798375) (lf 122607492595762) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 990883188492779556) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 131952334995520) (lf 1269911) (lf 1269911)) (node (lf 121509793849485) (lf 1135030259721961516) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 14764728408) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 990889785965297706) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p32289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20343b787d122aa401c14a8281069a0b6a8aac03722d9452e8a5918322aa41aa8a8c5350a6611b48a8515587d2419c31987150be1452e8c1906b209a0e1c2b68f9d0462205c040801d002a0414836854f0a6a14bc6cd9147101a1dbc411886d228a3b5404a809320b2401c2de852d07920f1c2bc84b308163f642bb9057075e14dc29a85330a5e0994231913ca28b153c082906d102e41348a388130ef61f1440887750f1a15b47ce823122e2007400a85370a66451482c917f200e452c12382e522aa40828bfc8130ef61f14406876f0fa215b47ce8231209a020400a85370a5e091414885bd04d609fc8bf8fd8a28b08c4040801d001a36646cd809f013a02648038291016a44fc0d791451e75460e40b810520da153c826838722c2451c406876f10da460c82c809f200e08d42dc852d0aee0ecc82b5147870e0e5c01b8ed50122451a8c1c5b7102e41341c3801d0a9e21b41d990570aee14b48abc235046e455c803518191022294436517f8532098a40bc817209945f61c585b70a59457e29b85310526457a8bdc231006a0a5c12451798b6e178a8bbc10522ee41b28b5c03f22d5205e082906d102e01048bd4817902e041483685370a6a45e4013517b88f23cea8bcc4791e7645de236811d20c145d62dc82950bc545ce1128188a2bf0a3c80348178a6e002c12588171f3a00d48af8ed4a2e315b47ce803d209945be06081bd038e083a893c05b00b2002c07c8359041d205e40b904d224e3e740058537049545b62a78397101a1dbc436852d0c7e455e8ab9020a2d703f40625169872e17948b3c81122cb226444151638c2a0aea8afc05b00b2002c6cc8d9b22bd03e60e680f90181457e07d80c1039a070c107512780ba3f64119805b00b2005c005810520da153c29b85331b32366c135824705de0b9479d902105b60d4c1aa9007041e09140be81c9224e3b52888c2e522c6401a40bc05f20ae013400b904d0f7a1dbc40b85770712041483685350a660e94240846d08c24182082c56b20d644448af91110ade3e74826803d046215ac835854f0a6e14d42978d991b36459412490ed04d609dc7ec8e6d00ba452c13190070556041479d82e32042459c013812708de41828b3c5b9070e153c29b8533001e00fc16d8ed5069a0fc40428281072e45368a687d0820b14dc29a8041004e44940be810500fd4596888856f1f3a413401e82310ad641ac2a785370a6a14c46cc8d9b052e0a4c76a9007051a0a3c15282a706a63f64810826b048e0b8c79d804503a6449c06090fb045603ec0c65163851e0d4c810514b8a6e14bc135914aa22315bc7ce904d007a0e1c2b5906b0a9e45841cb856f1f3a15ac835914901020054826803d0462153c29b852f101a204c3b7877b0fa21f14876826b1fb2098c15282992222401a8b0c3eb07e2416404a8ed4a2bf1f143bd88130f7a1dbc40b856f1f3a413401e83870ace41a42a785350a62457c79d839707d20fac1f8905920ce3b540ea8045018603f473683e30816105482b857700a20e8a8afc7c50ef6204c2b78f9d209a00f41c3854f22be41641f58396a2bf413429a853122be419c1fb83e4a2bf11bc8aed067097e41828adcf9d052e174c01a906d0462153c29b853307e215c48ae915b227e09248108f3b02360b6c1a68353200e02142dc82810fa21dbc440866d0bc945761f883870a6a14cc3de876f104611e42368f3b20ce418408e8463096612fc82c80870b6e0f228adc2370a9e15a42b38f9d20da0a5c1728248a2b31a6c0b08310a2af14dc299915586a60b6a8a9c295052241ac2b68f9ca2a3418425f8462a29f208c8a6c8a51019452e7ec82a504c545261498297200e024c76a4245806e08d414885630489451e1c384791e7600740068d991b360e5c01b803120ce3b5473681d5011e451609e914382fa05dc10751418cb21bb416d513f8ac20bbc124513d8d36058424b47c38f861e76444879ca277208c452878aa2731ad435d8746a26f1e9443488a0a26b1b8426a41458ad2093209fc145001e04fa899c093018144b61c8912ca263160c181806504c944be897817f027544be892820f02f204ea896c5cf013e0f8a895c09322530a9414651278276007489280ff0181449608c8117041d448e2cf9115a22a1f22879c23f21e51f3e43c859e8efb1df43e751218f9a207e42e881ea20b44143e8511f8e56188c45b911d9172222a88dc8a5104544663b78816a22f205c88ac8a510f120be449882e9f1716e42db8f8aa22722943e851118b7209fa421c157041d1fce3be87f28eef1ddc421510f8aee0e8a886c77310f5442e31b82c08fc71ddc3f148198ee62062014c029220521064138899108144262b48250a20f00ac7545105914a22023e5c8a70f95440e11c824aa203046c0a150ff914a1f22128c23904a143f6079879590ca17d6449879482bf056c0af80268be317d429885f082b305740ac8026a1f7054c0a88026a1f31b840d084d4a1ef01a413250f586de0e0a33ec11b05b119de33e85330ced30ce619833106320cb45c74c33a1ea30cc18d8b9ea1eb0c7c19a8b86963312ac254849d163143ce08d865105b143c682783ed20b543be11281550319417e877905f07e24122877c3ef07da414a876c231048943ae2258a0ea1d301140a150e788ce3d7a872d0d507e23bfa871c2230701) (ReplayFast.packedGroup 6 0x46940ef8488a44f1d542549219244b085c43581b50f5f202c3d752238446480a910c1990db2112c25d4f179e2e3eb228ac4fb0a29487e254849f17612c5e25684a9093e2c5a300c6030c02153290ec37902aa0c3290dc863113b227c44e521989f6085c2885217867a257290ac5830b61484e02e804100fd4846156862905713bde1f583f11ded483e7a8909708d6423a906cf6f213a11bc868520b8e5e1cdc38b44618cb61182904c5070d2e0eac24c52079a3e37f42378dc288c3049c2305205877210541d7520389f61d74288911121e948060ca844b097147fe1c885cf0a9947f60229132a3f72c7c5dc806f155947e629e801b04c947de281822d0ec614728fac04300ba01fa8f9c22d0a3947c62dc80850a5a09fc43b87d78ffa1f5a8f7c11d08c547b6009801b00fd47ae8f091e4a3d3010409e91e7802e01fa8f2c05d04c9478e282850708b947862c585870e8d0b3611b82cca3bf08940c251dd872604742304f179e2e11bc7dd51db872611828ecc07523af21f43c3c85d0f0d4756115818ca3a7246419c89eca3a308ec2c18260a39f033c15051cd8b9e027c14751cb8e96199c37a51c98aaa167a8e3c60f0c1615328e2c235010a0a028e1c3b908360eba778cef102e205ac74b4ef19daa05a474e4ee59de23b941f58f04a383105c1f351bf8e6e1cb436551bd82ae125a8ddc3770c9a19441af51b987da426a8dbc1f503fe061a8dac235011a0a02409c85d102546ce0fa81ff031946c62b78674a35f18d431487468497011c12551ad847e054c08f82650a760b628d5c7130ced43de2c690f6a35304cc0da51a78aca160c8b651a5895214428d1c5fb06ea033c14f51a18e9a1b4c2eb86f70c42467e45688af11190e0e3a7836f04460e0a8cec4fb0eb2144a8cdc55d0b7208d4042917b04fe466688987bca32f45b43af8746a32b0e3c2848507075d464e35c86c10e8d4646159809901c20f8a8c7c08d04fd1f8645287e0a31b46342ec85db18e946365f485d717fd093e11c8049049d063e0c7827304da3de20c7cfd304d23e620c5c18b03ee063a8c5c12708c90be61b982f8a31300c41cb807101f2203a871c36f21c5461e0188396a30b0e3c03180e1075d098e11d8069055a098a8c1c2fd21ed460604a83e0a2ff06840ce83e08fb322e43ec517d89f6144c0d9917790c21ea645787a8a2e3055c0c6511da23a20c28b6c6df0dba1532065c5c70c25031e063800d0195458611d8262a2bf02541f150f7847643da8aec5cb07c60f7c00f86e50a99456e2b386bf0b61455e0f380eea2ab065425e51518bf6188a8a4c09507c9451e3af87470dba172c2a651298aca170c2f7512789f6088c87185132223201c433c86910cd229e023825091070dcc19090e290f701148928026902f1b640cc834e8fa314141bb86ed0e8d1f2632d812705b11e0629691810bc91dee19c8327185d1dd62ab82468cbf15ec02b83a48a9f43b4295c073020b1efc07cc8a70f0102062a7808120d215a47ce904d046200f429580f90eea092207cc08120d215a47ce856520d6159c826852b0cbe456c76a85370a6a14c46cc8d9b05264524082915f200e3f64146835904d20a9c736803f01f2449c07d820f21f601fa295c08120d241342b2906b0f8a1dec409852b010241a43e2877b102641342b483871f3a00f42a783968a570fac82c9161010241a482683870ad23e7401e85670a5641b23bac08120d241342b485670aca41ac8ad8ed51f3a41b417782e51e76408408d8773808a074c0a1465f810241a482685691f3a00f4118856720da1594835854f0a6e14c4876824705264524888424582060312082c5370a620a4c8a49129200d02060408e6d0cbe3e7413b8231228e041483685910a9e14dc299904d0ae21dd43b9824705de0b9479d902102360b6c16c835302c2401c1228ed5008a074c09d818d04560db42f480ca8ee71dd40408e6d209a04148a3881720b20e2c836854f0f8a1dec409839707d20fb423c846d0ee63b548338f3b20c201140ea9177091a04f40c6822b01951dd6826810520da14d4299847908da3cec830917708c11dce040876f8b220ee232fc0811cda41348a3881720b20e2c2a7856d20d60fac1cb88110eea220c40787730f0220343b787d10f9216dc32f85df0c2a21ec7ec82330af209c4027825700e60a648a5c0e5057521ee29b824b0016452a32fc0811cda41348a3881720b20e2c2a7856d20d60fac1cb880f0ee621ec406876f10da1644082906d0cbe3f648a8915380d20ee28a8c54f020a41b40408e6d228e205c82c856d20d641341c583eb072e20343b7886d101e1dcc43d865f1fb21f448a5465f846615e4138917d0cbe167a8a5c56d20d616dc29b852f0496098c007804705320a948ab8ed5200e021c8a9827e8d9b1b8c3a346c98d9a1cbc3645147806241328a2c7610e2d205e40b904c904745943e04817820a41b423c846d1e76419c830811d22a114ae2a785350a620e5c1f4846d22ba0f92294c27721d902068269067020a41b440b801d0102454482c4525a2322032040c817001a149476a808107d203f40ec80ca8103205c082906d229618f483085290a4e020400e854f0a6a14cc8a3880d0ede208c1e484b308c51496082906d229618fc810852b0a52149c2928817010200742a785370a660fb48a2914720d6)) (q (ReplayFast.packedGroup 6 0x4a9602280c2a54743d493c80eea4ff49fc950d2670c411ece3d487b2a53f1ebc45a4ec783321b641a84c2b9d8e0a5c80b4c199856306294ec1b70f5603ba94dc19909794a660eb818b24e349c40c3529783f2081c0c3529582aa0c4a949c583252301748b05251a4a20f1a615c44118554a3e93c90f4a51b052c0ba528b8ada0932944c1a109ad4a1e2fc8410a50b10e41605283852e45ec940c8230bc918960d586ed09ad187e312871b0c3d49fe10a927a985749f460ccc19185549f622182c0a4f71d6c87a52798f2e201a60ccc192453088c91452778eba43d293ac04304a145de8bb81b6a4531d749145273831649c60aa8346a4df17e49328622a4db2244311526b836e45dc1e352698dc2135a933c809112d1e860da87a90f41499692e8514a4c71e9440352618bf2188a92fc3c724bb219c44a525b90621e4a92cc5ff0541495e2c191e4a38303c48e086228f5717d43d552558da612ea929c2070319494637b924f91122182926d24524971e54078524988ee3c3a91dc0bd03b548a687a880710ce0f1a910c39710261eda3dcc7d70f71483e024910880b701bc05380f280b3016402d820ea40b00243db52018aca16c28f8c1eb01e1455e8ab81b6a1fb43f492251eb83e621d28e7c0ef0c4247063cc8896a373005403f51ad8aca48528d3c3a90931469606880f0a337010c88151918e9e14528c7c1270cb60b6a8c4c00b002e050a8a3c391228d45be022916ea30f0e44902517d846a47c28b4c391238145761c39168a2ab08ec91d513f8d0a48a2895c23b23d5449e10b917ca21f0e1c8c448c387224642460cf21241d22fe27e9200917b1d548d248bb86de449a45cc4fd244122de1f791b8915f0dd48e748ad82aa46b2452c23b234d227e14b919a91330e1c8c348938b7a463a441c4fd22a921a61c4910e90bb00e489f477584621dd242cc75d1105202e1c8915c8a2708f4895429f86ea0a7a140c235050109fe11a827e87970e2c1e543c789f6144a1cfc389073d0e961c483a485f70dcc17d42598466096212bc23304ad0a861ba82a0859f0e2c1e342a386ea0a8a123c231048d09261188248846f08dc167438186de0e021bfc36f06fd0df61b7837c872f0e1c1cb43a187120e821d1c38907450e9e1c483a688af0e3422b44b989fa12e225ec4fd0979104628084108f63202c3d84809901620223fdc80b0ff51fc640587f08f33202c3cc41f390d207ca3d6c8690f5920e643488388ffb21a442c479790d21e5a3d2c8690f491f1e3fe87c68f231ff43c847898ffa1e22004c85d00111e3e42e878e9123224c4484837912620da3eec8930fb9045644f8114908b227c42247e7913e1f9a425c89f1095222645788ac90ab22bc42a482d915e20b23fbc8af0fed21c645c88708ef322e43bc48539172214a423c8b9108d20c645c88308feb22e43fa47e991721fa2428c88910a11b6e44c86da904f2264413478d91321e323ddc8a50f751db6452876c907b229441e472b917e1caa454c8c30e5521de45d872a90eb23043954873917a1caa438c8b70e551b6e45486da8a5b21cc296486f90e214b2436c86f0a591eee436852c8f7321dc29647b790ea14b20f9c7b903e51ed63db81f28f631eec0f9479b8f6a07ca3bcc7b103e504563cd811480131de400447718ee200223b6c76d0011491e20a83e6869f0dc41a7435186e20d4225dc4fd0975121e27f8486891313fc24444138a02104a1e2c38b07890f261c583c887870e2c1e1450d89f61432287c4fb0a1d439e23a90e68a23088c28851358a0a44d28f9c50323e5479611d91e4a37b141c8de51ff847a47fa8f7c39323dd460e2c69182849708e4125524584424672871c75d21c546d62de91b4a2ff0e448bf5181872246028c5c65b231545261c89148a2f715748bd5141847e450240bc371102d051611c8144a2bf0e448af465f8712197a87cc4e521f1490e024910285670dec159424d84720932210c50908410a2611e8288851b08f4146428b847a0a2a268c50509a10f9e1c883e687c30e441f043df87220f7a33ec23f0cf90c3e1bc830e86270de4189431586f20c5222ec39308b90d7e1bb835e84cb08ec132426184760982147c23d051d0b5611f82d485b308fc16c44658726119222fc39308bd097e11d825e8937141c24d44998a0e126224bc507092d0c361bc830c86230de418842d7847e0b5a16dc23f05b50ebe1c783ae87c70e441f143e587220f92231c39308c5124e2838492892b141c24a451d8a06147226cc50509b1135628284d489a7141426944d78a0a135a918c38f246147e62b688a6a3c70e4c8f151cd847a47322a5c54b23f1093e2b7824ea27b141c89e47c9847e1f228acc37922b144c611d9130a483159c33a523f83ae04fa91ec17310c61e8e44f87a2a47743dc1328583077148e615b84450571098e2c682628f671ecc0f94f1f9e3e3c8c7fa84751fd548de2b385b10a7619d2426c86910991fae44f87eaa46b01841075233845a06328a9c05d22a548c6034858d075d48be06e80d9004d4226009853504a13d1e29e801b22c1144627d875d0a213c86790846908ee11cc7a34f219e4211c42368f489e433d7423c908888c30e4c2304f1f9e3e3f9423c8f209e3f11dc2398f1ea45b055c904522b88e2422a914c75509fe4884225885310aa22e4457885f1092) (ReplayFast.packedGroup 6 0x13caa32c21728ba0f1aa31c47908de386ca228df4a8c31d6c2fc821f28af515c1c0545f8eb24914a2ed25d0c45516e027910ea8b31d6c1bf5457a4da2012a2ad2bd0de9512e670944b28a7119ca238cdca8a301740208181289f041c03f544d823a1192a25ccc5289311d467054478a0e1414a2154458c9e478aa21c11d08bd51061c9918aa87f1c540eb84f299af335c9188cc8a87b1414284943b8b860f7aa1cc5030a0a1c5427754378e9e1beaa1ac76309d64d32a19c07d0581205e1738816a863486c358542f8eca1b2a366c7610d9950b6983859ca8571aac137859ea853015c12b47f18b06501a2fec25704b217f434387f0a84f0a44732542586a64732a11c715283d508637084d0a83f17142f9541d8b8a17baa0dc7150be550662e183e2a82f14e48b054158b9e0f92a09c08707de02ca041c38d0222020c3b6541189de068427b540f89de13dca06c1a109b1500604385b72801502e2bb8051074550262dc82952389501e17e8264a80b15e499854038aee167aa00c3ef059d4ffe17e82d8a6831a6c9a053fd807a09229fdc035005e38aa9eac04527aa050a9fcc64f27ef12fc8f753f5803a03129f9c37706c54bae10a92eaa7e3040c06353ef8e1e4fb62b5867aa7d70fac2db85e4a7d305ac03a53e79012228a8a4c3ff22914f963ab86b1114620241c053e38eae0e029f0c531276d4f7e87f8256a7bb005406253db801e007406153d98d7e0d1a9ebc5d7239d4f5600e810301854f4e14b90ec9047208c2f153d180e6475c2ce53cf8aee16729e6c64f23b54eb69d68246a797075406153c9903e1eda9e3c279006220544078789221a01d419591c8a29b45341cb479b8fd61e6a9e2c63305714f0e0a58ee5226f44dc0b953c18c2a16729dfc56b0e1e19ca9dec4bf08b94dd69ba8b78a777014403a53b98d4e30629dbc5410ce90d260b28348a76b002c00b8140a7671c4433d53b186f6040c15b53af810a02ca9d6c7c510260e5a9d5c5b90f754b362de82ce8eeb155c9668774a753041487653a78c921eea9d2c5af0d854e8e00a80c2a5d34ba40da53a182e201d29cfc0870f8a1e3c05a539d882a44b29cdc577073d452625f9148a733021c05a53978c5e17c29cac3f1072d1e963f787a502e54e4e2e185eaa72303f420180c285130ddc1bd8288a71f14c40068250a5830ddc1bd92c0a71b194416b52dba5b602d29c5c08501694e263c687c0a70f075487453858d4a3062144c09305110d2634f8348a70715dc02883a4a703100c063537f823a05029bec37b24714dee299800f04a14de631b82bea6ef193c8f75375a6ea0c841938ae4a6eb2afc1918b7aa6e7010c9b8c56f04a14dbe1bc837b26db017412f5345894e4d129b5c3710daa21c29b4c75b2547087c9515367901222a29b2d2b321d94b461c989ed13e227d44fc844b077a42c232cc65925a11bde36a86f6a6c708b40ab851d0e5e126298ac591262a0ee29b0c5c50bd54d7e06992d2a6bb0fc47a4535b82ae061a927d24f25854d6601782730ac20bac03a8105048d4d5e10e935582e61e8c4318514a6a706ac37684d4a63f1d3c98f53518ece4d329a7d27907014d36114851ca69708849735349844214529a3c689029e0bea9a2c14b0d0a12223fbc7f710ed46362fc862090f7024c11e887a992f325c8c68bfaa687085c0ca9177a2ee145264bd18d192e177463848a18d0a3b944508867109a14540ef8488a4c31664930534182c2126a85fc21d02e93b9634286b0916f3b9445b908307e242fa090c1250242083a85cd0b91e020fb484a50e5a1ca424299fc21b0ea20cbc1c0533d86ee067c107531b829e4c6a99dc27d1d8d4c269848396a4ef088c93b529b8db24a6a99cc6510cf14cde0ca91a8a2af084c3cb87ad22ad4cd63ca80ee8f6b1ed40775333807e0302995d32b034a0b52998c04f04b14cae3e4932b05ad4cbe2e6828ea65b1e943f7532b8cb213528a0c73722820c42994c83710c94c9e1628816a64b046c16a532382c21262990c15709314c7e28a924fa49e1bd23f8c2f90fe222a2928c74f24a14c761c9839109a54c6e34482f8a6331d3410985d9014e473a98bc7b110754c5603680f0a627496c0784c418daa1b4c620531181e21eac0da530f84f2188a986c04501814c2e0ca84baa613167c983d10d101d4c160208059004d4c0e02c807ea603493c28a52ff8f46200c1c052fd82aa062297dc5310a8219e297cc56f04994bde881824d001a14c414652f58bf20344964d2c908214bce2b38678a5e3215443052efa4f2438a976c21900de03c2975d0f5036e4ba63d68806a5cf034407752e5908e217c28a52e38336067401352e1829205d296fc64f23b91ed62fa87b4a5bb215441952cf8732104a8d1c5fb019e217c43287d90bea22448d192cf01dd4b6e3c88886a5b31d4495d52d78d261d1a96ac3bd25a717fc20852d18caa1d1a14fc5ff053d4b3e14a8620a59b167c965d10d0f7d4b2692d80eea58f033c07752c58e7a0aca961c74f078d22be43288910bea217c3ec80cf0bf64544457827101e14b062e2828a9087141c42152bf8ea243d437b92bd9112200295dc21f01564a8a95cc139026e009a95bc83910e94ad69328620a4ff1d6c93f52b38f8e2052958c7950a294abe3ec8792a55b1b641de84bca5571bb426c52a984a60bea953c1550621))) (q (q (ReplayFast.packedGroup 6 0x14242bc85771ba5114e2ca94831ada00d42ab82310a0a142422985b307be0fa43318cbd0a521f1440988991b7d198e28285090462155ca418d6d0b2a114c2d983df07d20f9c00e800d006a198c87687c510260e5c6df466384ea52c46cf4595810a520c6b680350aae1414284878b0f7a43b4294827504d632f46cf8d550082060490980e5275e02bc1f481af07c2115600e813a88a70e3488987bb238a192431e834d1b02520470f439d9ad200a4a41948b1ada345c2ca84550a12141c1dd8c99293e342c2298cf12462340c2dc8085006a155c1188d1307ee0e741f88cfe88a70e342dc8085006a155c118850709f21414284826b21da1ef43df91130f76443413f86450c82167414d829d0c321cac41b92d317e2114c5f744558b2a35a40148d170722141c282918b290e33d41f48cff293e00d42ab8387072e16e4118880d102a444c3dd87c728120b2c8bd439d871a141c282850917ce2f8c5f28455073a114c90245959ad216e40149483291635b401a8d170aae140c28285090b2a521c1f083df001a005400e8539232a1fe444293d30a5209d41358663297e178c30a8447072e039440a8791275d22162dc85030a121f143e0878f22ca4ebca4a85e28ff30fc401a85570462369ca4c8daf07121fe43de93d30a5209d413594be8ff316e488987bb2812192431e834d1af252046e14663810a220444291130f1e09fc9c58299035e458409d8ca3030234fa2cac3e91ad200a4a41948b1ada00d468b85570b2a4e2c3c8878f102a1f14a5345958052522c6b483e90b72520c6b680351a2e155c1fb88870bc617942ca87c510260e5c6db45958b7200d42ab823127a645ec294827504d61654a5f8387072e203488987bb28121b44165866303260d3c17987e70ff1221e01a8557110a221c40987c7294f4f4c294827504d60e5ca5f4d698052520c6799483294e35a41fb94af8a06141427854a7a906075c6b454a580ba513a6b6c297052235b2a45d43d005151f60c0813aa623046c09d4ddb8a061414a5c405f84264c42014d4c32916017ca5294a7295e376c1f785b7010e0e2c0148d170aa2511ca3e94bb27a609d413594c9020e53040c08da31b3611a46cb54c98a5208c42a894470a06141c282850919663304651863d246232b40eb857709e61bbc3c054bba986017ca5d94c7a88e53166978d3b08d234caa61d48b28d6017aa3ec5030a0a1f143e0878f28f9530602091e7028152fe6558d8f28a2350a6edd46b288e376aa5ec1d7030204faa5dd24300bd52e640a88110f2251f68b280b50bca06bca3e42578af2013c1388256805300d401b80291a5514a62ab8528a96f155c87654b583ae050aa59c6ab183152c60c08140a95f511c6fc8e09295b119c6df54ab8082513a6e9cdd324623552a53d4a52916017ca53944728d637e470f846d1b7d529e02f948b052e490ca5354a98d0e21c2a53d4470a0614146958d2f03ae13cc389846d1a75529602f943f2915528e0c0807ea87f140c282943ea94334849188d2ca91319449f753eb87da0e5a6edcddb1b5611b46f447b384461a8e3ae80b187024444288405fa916341c02f8cff006e345c2aa83ed072e203488d86a30802346ca00840f010e16dc1e4881122ca20543c49119293e326428184f90a0a02c40d7819509e61bbc9f585df014e18541608107193e014403883a50422052c3d981b4816333fc01b8d170aaa0e5c40a87910162039495bc43705811a8e67f80371a2e15541f683971022459440a8791010e140c282850909e213bca1c81af0dde346c05885b7292a177a0a6c71309dd017e67f948b1a0e017c28485071a0648c467882330716345ca4f8555006e0fb41cb8813029a346c2db87b70c76478c2278d0a829b140c28287152911017e6818cff1a2e053464f805f256e465468f852f0a7617f6389867a829b0fb401b85550a12141c681923119e208cc043838b293e326427c8271009e1a8c1cb8d1f101a203ca2290ff22361db48868d0b04b20f240a681130b3e16749e385bb0ea617f295bc3ed1a2e14242838d03246233c4a4f8c9909f21a8c1d98c9e8d47154c02782710056021c1cb880d101e43fc88d910d04b2095c1e483c50b3e167434380d30bf616ec35192b70825522ea458d12a93f141c28485790aee33c49188d02a62f4c5c208549d8aaa09dc2cf549b81a20884958d2b101e1526628385090af215dc6a192311b4d525ea238dae9b9b141c2848d4b24623732a49c5070a1235649188dd6a89b141c282944ca917522ca49549581ca18542235493a88e37c470b84691c0152462368df0a91736dca42d4451be2119c7005469a23620341cb5463806e02d43c88815072d4ff62e285eca4bb49743104e1182360b6a6fac56327f936ee28285092909345e6dd8df50a061414a318d1728d2384270dc7b110d6143a702c0570af60e8a6face1b1bea345c23b8e049beb386ca23948b1be9523e90d86b2a91b017c8ca548b88d23812a44c40109dd521e28385050a120f841ef801d0a821192a42c3fb23010d9e1a68366a9071414284809f0b9e0f9aa40c11b28ff194416d543d87f250f2a3ec6ef09e551ee00a80c0a8f3140c28284eea8ef1c6c1e354758ade229aa39c5070a0a5102a38c35306c551be08d8140a8db194433d429f81a60a7aa35c5030a0a51a60eb94678e26) (ReplayFast.packedGroup 6 0x1ccc36582f706821fce2338d2e86831aac69f850304ea472443f87f3068235569148bb89a9f15546708d331c12366c6dd803d04ea377c1f58397102a1f1c876829306a6359a69ed4451b5d346e1668db3073a16440148453059e334c69594471b5e120c1ce87e3073216441dc885d1b661ccc283873f0b2206043658d8f0d5609d45d946758ca219d266bc1d323f9332632486628b8b15ac2e28d1a9883059442ec03f00ba31023f2c1d5027d1f8e3f18cc91a9e16442818505080613c40ea82cd059d1f8e2c882cd005114b6118885d2332224a166cd3d05990f062378dec859b335c01c855704620e741c48d3f0a0e141428487e51a86370c17784711b5e0e4c8c5845f23c635e4085801d002e14ec31d854107ce36ac1e08cab23ca0bdc8b082cd0fc614b415285bd1abd1f9666b80390aae08c4095839d071234fc28385050a1211e49038e171ab20e4c8c5845f23c63624085801d002e14ec31d854105c60f9c6f487e5059a0bdc13243c18aae08c41c480511ada1ef488c876d0f760f04a0547e58fca1f8c409852d072e16dc1f494391c3d335e66b8d3d1aaa34ac23c8d3a9aab04ac28385051aaa11e46a2cd45240d355628385051b5e351622f937b23c534f666b94451b5e11d46f64cd788de11ac6d94cad903e1f121cec591073a22142298cad1b992216283850929410e761ce85910052335c16785030a0e14142848d3d246222146e84d3d8b220b3c0148cd70a0614146a7888583aa22121cec39d1b9934de17e8346995b11dc2358d54873b0e74656816b04ee04ac0fe820b030e140c2838d3595961274564439d8766369c6e6847507660e742c882cf28d6374268dc7110bd9344e0e9930c873b0e7429e94931a360ecc6894d1b8a0e141431e863f1a6e462c69e4d139a6a34b41188d452926154c1ce853b0a7234fc2c88d1b1a2600a41678cd7289a190469b8dc7071a1eec2de85131ac1344ea498d351a5a0bbc399873f0b22344a68dcd7b10f2346c2a98d3f1b9a1a942cf4d1b8b2200a466b82cf1a8a09d43228d1a9a6b0e742979274873b1ccc39f8591291a35c469e8d691a360e74696845326e6524c36282ed27710e766b88d3d291a35142c8839d1ac634d21ced48d1b4e35c469e8d691a3609d42ab94731a6e164401e82470f8a1efc409910d1b92335c237839c9b9300f46b88d3d1ad2346c13a85571a7e140c284839707d203f46c8d3c1088d35c6a468d4500ba082c39f82c31ae20c441324d71a91a35c26bdc4771b9935c66b88dcd08ea369a6b8cd450b2200a4167864519ad35a6a468d689ac70b8c1748d3d1ac6346a69ec5070a1234f26b6c277048d35566aa94929a7f15dc2bc8d3f1b9935a66a28d6380ba501a6aad4451a6d34fe2bb85791a7e524ca228d3708ce526269fc5770af2164423484771a7e34da6a4c1d509e134fea2382ce9a7b35ec9188d3c9a6f141c2848d4924623722656c5070a1232b49188ca29a6b0b3c08d80290ee6335a68dc5070a1236449188d3e9a271b0c9c28dcc99af141c2848cd69a0f43fc3bf4cf384d609dc6514cc5823601140a04cbd81260a3264cc56b2765310607d807e97e31e2441044f980522fc427c8cd297e300a427c944a8fef512c6694645830203ec90942cf805233141678d1b09f3101427c457585fa0b5a27cc5030a1218cc62042cf8052331427c845319de08c42ba82cf1a3e2fc468b949f0aae0e2c3db881319fe00f41f58396859f15d416746418a0a142404a83e68aeb16dc2dc8d07290633ca167c57508a633bc0148cc51a2e33fc16784f99b76341a167c03d071a155c118949f193213e41f58397101a2054408911322361eec3e391650c761914320864919ea344c65e8d2319e6023414991b511260b3c1e485e303320d3c2ff86190fed348e04982449a27003c01f82db193e14a4149835319e532f62018d129883040c2234bf18a0e141431e863f1a16510467a4bef83aa140c2828885880613c23fcc11b29691ebe11090fc8cc708d42a893aa88a7490c229459585b20d7a293c32f25fe05ca229c02904963312014c029287a00a468b84530a4e1654a418cf30aa233fc01b83f1110916562938d128aeb5114685452788a60e740148d170a4e34d4a418d230b720a542a88d2b006e0fc45f845279a2e114c2a88029290614142848663288e1fe429385751abe52646d78235052a16e41c6886d22fa206414c83f707c20f7c00a8539232a369c241865f22c2350a2bacd170052114c33187f9288e520c2ba84671ac515d668b84530aa200dc1f880290cc60e5c4089165102a1e444069113070e149c39984f90e7e141411a8085052a16e41278595281202cc8ae938b0bc61eec3618371069a31040c982130c2e18642ba81b50f5e22a2293d4470aa2520c293863b17de00dc1f88397101a444c65e863d0c92093c6c48d71023650241a682da997b154401b83f12906358c14a8bf1a2ba1bbc1fb947897df511c6d7863d28d6370a3fccdb329061fe41f880370aa222161cb85b9052a02141f880371bb51fe644287f8910f4c1c8e44885a88e11b46b147f9849e35c2331d4470cc652446db4663849e385a2cac5b9046a15441c38397101a20443dd91650b26178a229c39d1a3634dc6df94471bf2093c2368e1e873b00a468b948b1ad20e7468d859508a6511c6fc45958a0e)) (q (ReplayFast.packedGroup 6 0x1d3c9aa552582364e1a309c53b0a82184aa91c12d294d21de28092350db221daa53c2110702200c40387a30f5a529aa90c1490d0e44daa8fc32f183154769b587fe82bb0c44187815d22c15466a8c8314a9e753cc57084ab17f9546e0c991a8a6ab0874255813126a954660ff835eaa2f16fc2f65515847608fc18755138422145443188610f461ea4a53d4a702e5472e8e58514aa231b54a87c8ab0de921de42a8876aa1b16fc2f74d69805e14ac294460d8c1a35a2a85c74b0cca1ac27b0cf6108ce3d3aa84c01300420322a83c66b026602a47515505a0d641341f88ed4aa0704c43359136aa03011409e54ff87260e3c24954fd847e0e4c32d854c931726244c5854ca9f705541a191d49f2b0b9c7ca523d89560874097923d243153e6255814b0c823b942389354a9ef1b640cc84baa9eb057c24c54f3895a12a456e535d9ed24d7474e54f18e9e1432a77c1a103b553b636a86650de929be10b8a6ea8631d543359430a9d7138426b51cb90c6218444e88890d621c7c8e5487f842e21fa9a1c0ad268521fe2878861015a1ea443f54cd8932533424954e9812e0a32a73c21d08f2535a96ed23525ba4ab2a72c4d903fe126a94fc6f5253e06d2a71c66d18311a8e19e86a2a9c3538419e833115a5538656b8337178950c6a18850ca9bf087498054dd8ade428aa5fc0ad297d536e2729288a26f44dc35847ab8f5606e2a6cc01d002e038aa6bd23d0a1d50de0b08314a6034c04a1b54d5829e1222a69c4350be15346398873d0d85489691283c6a99f087410c8a7a94c3089c53054cd82b6118a6e4c01d033a37223b8c14905f103e607c8770a997135c26881a523b5247e931891ea9931d6428a54c38eb21432a5fc12d0371058e89281629da7417c76d8ed107d63b4aa5dc57b074d51360d581a308c54cce1fd9332a85300bc29480510a554f7e0b083128f2b4f7c3de41dd807a0772075c79501d54ebe2bd9428a713430c78483ed213d4d96091944c83bb4d948f141bb806a4ebc9c490ec837306e40ee81baa97304cc91354a783ca06d2a50c44908f9527e0008396a9330cfc582549580ca09929f5c09127d5524e7d88eb307da3edaa48cacd09562edaa47c5d91899514ea298b2109563252a45cb070956316aa43c1ab06bd520e0349160a78701949e1547b8ce20db25d6c5d90bb62eb2a3cd3a7269a031a88ac57904ae44542ce5453895a12a458e544d86aa0b6aa25c21d095e1a1c0a487550a2a218ca1ec7a30fd6227417c817305ce1ac2a1cc5db015a3a82a16c4af17f5501e3aa821d095e1452a02c00b28f54fee1978b6aa7d7070c06053d387d622623e6c7cd103e197a9e1c30304c94f0640193b98fd64d1a351c21b0d454ece0988172a7571b5c1e446a3895e1a8a9d3c1d9018d21be8eb80728db71b6c437538b8242119290dd48f0a293e9e90d85149d573aac7d383ef1d513aae1f883eb1d55431604980c49e17428c86283ed1e154e1608f82d89a0f00c402782571a0e01ca9bdc03f01894dbe5b98ba90bba2efa999c41722bd4ca614c8256a64750b41cb530d8b6e4572984c01505194c1e2aa9308a5ff129c9e148a18946228202dc21300b545f614a917ca2d3171c8b4515d8ab64572972c03727d544fe01b9394a257128c89f4dd1a6de44aa461c37b118515f62be8dd096332c5c58c4d678442359a6b6c5571ad94b5607d93328c83128c32052d3806a4f4a366c3770d994ab606992d4a46b066495648bd89f622f28f1c56323c543f614a90fc8a5300bc294521384e25012902c03d27f547f61169170912708d444950f98256114a6a9c50521f11f8e3f18d52a3c700f41cb51c5847e08f48ccc365232b0db40cf835ea317155444c50fd810a16e413f4df1897e0f926f4d1250285377e34d932285f31a1c17c4413878e4ca420941cf880600740078101039e030a6edc1a109a9374e0ff81f703b537462df85650a993736031820e9b9305040ed4dc7a3c209940a9923494c3142406b820e923f086c0b9491d923a247c2a64a53842a087c10d8a608fe7128c3f94a3f947e12945294dbb8446086c58f4c8d991a04cc0978ae4991b2ad40988b3c96332c6458f8b19094232326bdc2c505e535c62e7809f09da13941f24d698c1215326b3c0cf266a491245dc75d1175358e2ec874d0c41358606885f90825357e1fb809d098e0f926a7c7310e721c5a6a4c75f0d8534f62fc945e9a3711ac23b84751a7a370a43fc19510fd335e24e88b925e2143a620c217036921fe10b81b68fe71d5477246418eaa0874972934489f30bbc1738d2486830e741c48d3f0a0a14242c88d1b0aaa0b340148453059e13e4a2383410fe633846998e091bda35fc118803d0c9219043dd880d072e0fa41f591811bbd19062d985b70c82377a3f9c591059a0b3c0148d1b28a60d042c882cd059e511c1ce84f908a6346c2aa87e307120e6469f83b91b761fcc118803d10fe2034407910d0c8a310413a8d971b2a35cc6cf85b7274d310669f85030a0e487c8e4487f8a0614141cb83e91a92119c6f8473b8e76081466b835e8683164416682cf073a13e422980291a361f8c1cc90f329020bf41dc8d4f28a6310468d8591059a00a422984f9059e52043f190f305fa511c6a7834108ce365a1a0c5911a360b340148453059e13e4a2387e321e60bf4a408d4f0e7e) (ReplayFast.packedGroup 6 0xd0c94a55c78b5e50baae2c21f00de4d3e9a780f0ab7f169cadf55c38dc21b7439b8d490ce253341d5916cab831d649a443d987b21082adfc5ad22d956f63af8716ab77007c1f255b98cde3522adbc68f093156d62c487468dbf14c42a086deab6319acad855b3a36e076aaa5c139026e0dec917820f033a4ae236fc6df2a9556c660c866d178156be11d82b2ab5b087c96652c5a58a0c523efc21f21e90a862ff935f0fbe0a82868c44b21a11f0e9a780ee848f00e412387c3026956ae40991e2a76f15ac9db85ecab53193c22e528fa51e03caad3c5f92541569629785390bd951563a89455267d568e2e583deab4317042f6559f8b5216948b6559d82aa0d2a3efc8390fbd566e1a08d16a5431d6c950837eab17159429c85c1232616c2a32c75928c9186e1de85f90e9a175c369861b112a1ff441c84bd03ce1042ac0c417225955ce19c832115f555a63ac874f18c14b962aa92e4a27f156c89f55438ac6562aa6ec1d52b01536e3a995428ee30cac3b854838ada53726b6c02f1ad94b4e2ae92d2a7bf1b84a6d53338d364f7a98bc58d29054b462e39332a567140498b51c387224b4285bd56923853e363088605057130de7c68c37216e312a61bc321067630da85bc329185d41beab994c89f133e2413a826f1ef93e267df82671fe131de7c48c769f6b4acc8bd4a399f6a41bc51c8c4aa0df0cec19f8afc9f0f0a5c7c34fdba1223bfc1f690b69f1331c42578b0e9eff09bc13a8f7e9d8b3f6c837826b1f3d28fe246846494730ce45884929947228fc4944a399d8a248c2538a389d8b12bc251891c95b712742558ada9d533aa414b82951f113aa676282931d51566651e844b1491565e2e383dea03b3f2480e8f08ab1b0ea46ef4f6391823c8423a84671ec5498e0ba926306f9161e02e8586a75b158c01e93aca65b42841358feaa02f285c3d989ec9d5b3ab480b525d86762c7a7eec75924ba530a726ce4d1fba09dc1348ff6a4cf499caa7531b894a315292fc14902e64cb498d47b98b7a1ee444950058eb2497c3104fcb89422ec275ac5b70b724012721ce271d6a390c7e5500d97ae0c845e94b89958a2e541918b889f1b2eac5ca83251711397e72f8fa31f1a394272fd00d1f1a099c72f500d9ce209a47ef4f8d84e609b47c14edb9f463b6c148900c9d6b0a5c75a4e879d0e39641358e4a9c870a54ac64e279c86389a75ac2691d693ab66158f8d052a3ab2acacb9511762e9a721c295052e390a80bd0171e020a447e04f819f023fe47e482691d1d3e067c08e5104d6397a7c0c2771f01535e10e94d6aadb10042f75267a4ce55b2966d2cd24f5564e966837cab232e6c5c58325177155c65b587b316e14b3693395709d1b02349664e5b88ee38e2726ce5b1c9a09ac7464fe184e609a47f0558f9c4a09ac718558d9d6209c47524fdd9f8a09c47bf4fb5958a2eac19e8b949ef73ed41388f7a9f033e0c1388fc89cbb3ccc7a1846d1e71394e6fa8e41a566478a13cc2791ca6393c720826f1c89394e729827504ce3972729ce531cdd09e67ee827904da09cc7c04fdd9fba3ddc1388fa09fbb09dc1348fdcab17156c2aa8fc8ab13155c2ae8563213d161e2c39160ab0f161c15691609ca709ac729558584d61dd2683c2711a0d560eac1847908de4192ac1d05508e2412a295c2690a555606022954caaff3ebc7bc82711c8d55f67368f9d04d23f627e5cfcb04e209dc7ba4fcb9f2209a47e54e279c4e0a4c7114eb585263ad280ec2912039509e71994271ca114ae027852a98570a4c615452b805e14ac123441f883e032aabdd0fb03193a1623384731d0955e6abb9095214611a48465577aaee119c23990d2aaef437423690caa5030a5c94055578cb6555aabad00305263e62a9fc32511752ae655c953eaae71d64a2e5551a0ea0a5c7d0552186565482aa0d57318e54ad63ac92b4a917522c2569550aa7f5504a9f5573895a2c32a95c4ab156d1d0e3a287430242117a95ac5db25692756a9589d49ebf3d7c2368f4a9883065462041dd8ac60772aa8c4a9160554aeaa8833d2a5555c63ad8620aadf1d6495a5277a22249daab6c75b0c3955ae3ad861d24ce49ea0ddc291037555a61c783b89573550410d8215157127564ea892a9f4f1d542518fa70fe5559e398851d09ba558aab2c1ff040e028487d55638b8e105c1ef434f85f207941a7526b844249aa98fc66509524c7a935c0a924d5558602b82589807137c94447ed81a2033c60147dd8fba1fb2aafd3e71dc955762df85eaaab7088c28a555991121bc2075c0eb078d486e3aa86850946486aaabc12708c552ee02b94baaaab1d3c20953a9a75201d2aa9c011003e030a9d1c00b2745539639c873d29c95546a958325121d2756501832313a9553e3ad8380aa9b047409e554b8cf21c5aaa4c5d721bd551e1f68f4eaa8b194416c55438eaa1d5c62c454f805e153aaa0c223042e087455a54f5a9fe53d2a9fcb0304222d228e1d1c30b0a0ee2a9ec5c707c554ee32891b0aa730244047820eaa6f048c1aa82d4aa6b17241465533858a4c6aa18c4a9286154c655c813315dd54be0058015019154b625694a78eae0cf4a5351cb8cce1d548e5428b8b920a2aa53c12f294d540e0a58685247b12b419b9502a44f48f40f2812f244d50f60a48687287954ae48a832b138554a612a9346aa4f)))) (q (q (q (ReplayFast.packedGroup 6 0x35e481683ef204e0fa436080cb0faa1e3c00480af021606bc09d800b001a0d148b09651055a5052065c58307e218dc6bc902d07de409c1f496592caa4744b289415082e032a0d6c061041e131c0d6477dacb20afa2f0c4bf08c908be11783f10bc23f34034902500ba399cb2d965c8c774df46bc90312c8644e490a422f87e20424816851907de409c1f4822f204a0ecc1d884151cce40ac81784470056154430a887c845f094c2f083f1021240b428c81f903ee0e64035807903a208ba2cdc3e9088e0f841f1953d0c2a18e425f85b30b3640a22f0c3f12b46399c1d990250c763f3402b83b7205e15dc2a8902b02121784205842d0746208488c877d10f250ac80f818300fe0afc02182991f2609ac9d745e187e218ec7e695a31cce0edc81783b3204a40ac084902d0a324df46bc83ef204e0fa489684471ffa18543158639052a16e42cd9029097e194caf883e08b3715dc2a8937d1af211a424190310cbe192c40d911922ca21e42f093cf0b361bbc135869f23623e4a31dc3f102124df46bc902d07de409c1f4863b057e458421686390a72478426283de8c770fc4ad18e67076640941db902f0aee15441c4902b021240b428c83ef204e0fa414c82a52cb23ff43ea87d322fa207c886863b277a102c22386150b361a7c355901f03060d2a9dec577073e120424193bd2051568ead1965d82120b029d0c26d2741568e015806d07e24df46bc902d07de409c1f486150c6e18ac2168639205e1544b2d9025205621f47e6923122aa1a6c89e8747097e568a43ec579009e09c42ce887910fa43fc3c3921300ea0bdc0b28171068a407ab2dc63700da0e641dc51d7a3ae167a890d40b2242095ab2bc3ef07e2409c1f4840b054244b4b2b565987e20a641529657a1fa3ff2b2ac3ef07e2409c00a809f22c23ff4b29c29921f959462e584c507c9593e04f85cf051959363298462ac97026420c83e0ac9309a49695647898a568ab22c64f097e118ab21c5672061572634895c8a51f087c053928e8f3705243cd8770ac0b1d7c3139604a85314c42a0867aa7af09dca1452d78a82118a42bc50725ad20de3a693d683c30ef436c8199246a12f442b81e1106e1042af4c583282f0aac8b04513808257a2079c2a5282e144a076c0ed03c203cab20c37302921ec2b1fc1fb0412061ab1ec0d126d14c4e1de84bca5e303449898d60897b0f1c97884bcac7710dc063530987a2532a130c52f0a7619ea12fc26104be14e4984500f852a403ab1cc4010bd558de31985f0ac6b0cec87156338d221b2ab18c5fb0eb25174ae051a38eb2468cae055838982117272ed5831cb958be4f689eb004d246648c8917004d58b639e8587062558ae57e8c2f063a30320b1c163041d58a612095db20620b8c7a856278ac6155c82856258ab615542af90e0ac474134830846f1e75526619d9498ac432c8419c8c5ea14b14e429885b0a0fb429483e561f8a7a14d42d8561d8a7e14dc2d8561b8a8614d42f555af847a56bab0cd13d21ed585e6ef93172665573e3488310aa1f1a4494a50119d5240447d882911dd152162ae882325a5432e2bc859c9ec344940208de9028207048a14e179c2e3da484a846f2195385e7b0847508d64232700c21b043e29a26dbcdb71c02521470b4e0188e63802a01c10705754c063a885d92b9e4a82855c74f26014296855846d21494ce62ab82770a524b2ca0147958f2a43b21a7c31f058a1b543a586672a1e1fa43fa834ea2235704888954ea2ef1a3c249484990aa2122307c37b0c1e1d1a89bc21722ed06a628084fb16ba059409781a90d7e2ebc611813f066633e20d4c50109f6321427f8c7b0cba1c9c0f181ef0e3a44dc18b961718724ce48ac41a58352069289bc12f095a44dab0bc327175d58560ab9613844a061ab08c6f5257a4f8ab07c56b0bd55836372854d07ae135ab05c64d0c9e376a9f3cdf708de36f28d3c68f234d1abe9f386aeac1314dc2a48672834b06940135607ac0e11cc2348db5097e36b2b03cdb108da37ac25f8dfeac07580c70155bbab761532b02d59f0e8d580e2398db8ac03081c24d55ff8dc21362955c1ab25551b9637286e90a9957f60088023027911560068454abf7175c6de457f8afe1a4c2a655f9854a4c5a001c50109fa000aa34c03728d257aaafbd3df18dd023628084fd011a16f41e555f58a7217baaf9c7650d1e1b0a001c81b2232209c40683c500060e5aaf8c4bf003a118aaf5c50109fa57aaaf7d119074157b628084fd0b6e0f0a9cdc50109fe4e6aaf5c087078957a608e8026abcf44649c1428180a20e820cbd11301160a040cb876cabcb130c231845f0d264c8203bc07723a90f262db83c8a78f00ac03953318af2013c40693c721fe4cc2af1c76723e50a8606982a08f7308d43dc541586f21a443a345a9813e50522d2c5a90b4a15329fac00f27e95786008801f0189576eaed82ef05ca3caaaefceaf05ca3b32aeec69709314cbe1ad932eabb73c441738f92abb3196416b4a5fa9c6297c33589c0a9c71994a7146538cae194c3a355d78b060992325c64d0c961d1aaeac6bf2355557e10f87572abe0e02ae9c56f0cf54966371835e9b37034c92c4d999b36366410740b18eb6088c05855d18d1a1a2c2a655cf8e421bca9a7c21f269d5736830906d08da4132ae5c21f01a21d6c2fc91c0ab93) (ReplayFast.packedGroup 6 0x44d2813c5af2be540961a192fca01f089499e4eab9d56524a7fec22529dd3f362b585ee9f731054a0c4fb1832602b489b4f93a286076a7b0c217244904eeaed813a9e030cbc18e8b868b8316fc2e087469dfb0cdc5bd4e678cda12ac8554e058ad6193c33d4d759ed63c541728f2e9abf1d7c36547cf8f9e2b325d9cb0526363162093c127227928fe7d58fb908de3c52443c75f0cf521f63278462906b025c04c85d0903f1cf439886ca8faf5624aa18fb10aa23eba3e9c66f0ce215323e7cbbd066e2e0a3e5d42d15bd1ede112954b03111e6e5d38ac5095e2eaa3c6c4a9093a2eca3c1d04b08d241523bfc7132ba51df63be8f6908e63dca3bec47508f243723b6cf0108ce3bf231ec5890d1e0eba31dc11d008252c230ecf4d08ee42822f0c0870165166e2548c468ad300ec1cb45258aaa15e4991448582c20eba22fc70f27251146387960e889b055c347849687bb085c1e3430b8bb6401214ec52523c50a6e04085b120d108be1948c0483631bc48cf861c835b0554a4a41978d3650da0aec887231504eeb148fb2822312fcaab410ba0f2403c76e40cb809e4e82038c22f07e24df46bc902d07de409c0658e67205604448148071013211ac7b08f2a80e3042c09d83f10196399c1d9902520560444814848300e240bc2bb822f26fa35e41f7902707d20f8c2058419073e083c41091190f8e21e40cb8fcd02ba010c7c9826b25a5065e1f880cb1cce0ecc8128071205e15dc81581112052120c1f7902707d2042c1f1840b073e20843eb842f085a1df2085c13b07e2032c733902b022240a411783ef204e0e449be8d790a72151408583dd032e3f34948846b1e564c141559124832f0fbc1f8902702160f741eb85cf1ffa0a542e585c70a8214c40658e67205601c4817855107664094088902908d240c4241857726fa35e4816865f2232041c43c859b2856145c26e901f0e8e1adc339410b87de0fc4813853926fa08bc0658e671af204ec02c83b3204a40ac088902909060fa4b25820f02160f8400681971f9a197c88b815c832f47940aa944e82bb0fc49be822f0196399c6bc813b00b201c481783b3204a15dc81585512856407c083817b00fd042e1f883ef204e173c7fe80cb1cce0ecc812902b022240a42418071205e15dc085413b87e2032c733902b00e240bc1d99025022240a42418577205a0fbc81383e9098e02742d483e11ffa042e205842d085e042c1cf411187e208bc9be8d79205a0fbc81383e9097e592c090811125ae357a088c3f107de409c8168d7926fa08bc1f484bf2c9604840658e67041e016408883e507be0034217807f02ae117a088c3f126fa08bc0658e671af20fa41f79027205a12fcb25820f0242558c2d483b30a7215042e584651bbe123c8f287470566041c31c82be819701c411783f126fa35e481683ef204e0fa403680cb205212fcb258121077210541f083df013a150451f820e819701c403683b907e2032c818838d089200ac038902f1aea35dc1f7902707d24e7420a902b1ffa045411a8295010a3f34138804f022204ec228876c82771dfc3de80750a5205ac7c9824f1e55044602782710af216e40428235071a00ac2a8866322fa21b43db877f10f20a6c3e5800900e601d42cf9213022203a43cd40cb871a11241f88071205e15441f7902707d218f40659025273a10548158ffd0d4a04547e6857904e2198c3e74115ac3248c2065c63d07e201c481783ef204e0fa40658ffd225a102cb278299054a44847e640cb80a215dc1c6802b0aa208d404285b910da1edc40c8009089a4e0a038c3f1205a0fbc81383e9205601c42e7809f1be240a423483f1076e399c81583b1204a0fbc813902d00e2173c1f4809f1be240a42358f2b225a102c0288483074220843e3842d2ca25604818863b049e3f34b248f9280e30fc481683ef204e0fa47fe863700e203940658115097e558cb2582b3057d04561f883b1204a3ff40658fcd0af601c40728637076e399c028902b2052120c1d2810b90421f5c87e8299057d032e1f88637010a08d41d8902507120edc7338051005640ac117937d1af240b41f7902707d2032c3ea881f0f0e00240858115055a04ec25f84c5205211a431d413b8b0618dc1d89025076e399c028902b02764554a4a801507c20f942058541214a0e84adb848308ca40a209dcd7926fa18dc08a82ad0556160c11d83b1204a0edc7338051205604ec898830b203e05c403a82731f2615a42d8914702ba0034884415d87c210ac277413b841e02746af9651214a464cae741158b0647448b0801500ca0184b28820f098e357cab190a5282a1b04ae740cb80e2039431b877c80e316e40428295046a0fc41d8902507120edc7338051005640ac6ba902d07de409c038877f0f06444c88c81970eda1e3487e9409021602bc14c834d035e04547e696570b06474406583a11bbe057424186950bc240a208ace050cbe0a6c14e935f090a120c959883503620452065c22f07e24df46bc902d07de409c2c191312caa06b48b0407187e218dc1d89025076e399c028802b205608bc9be8d79205a0fbc813807300e205c40b5901f1e56483c7c982691f9a44c406590a51abe083c03095e881970fc41db8e6720560ec48128051005601c40b8901f00e605ac795920f1f2609a47e6858302ca021414a82350712)) (q (ReplayFast.packedGroup 6 0xe4406288dd116e42e4b18924d1316264c21584eb0eda24ca122c38f077218dc29a80210a86004c884885511d217bc4ae828d048a3ab24aec0bd218e14d431b85430bde16441c882c10886040c45b8a0b142e286c111875d24dd24fe2fc945c91d30e3c1dc86372509220e2bd956090ab0e3c1dc8637250a21541c783b90026442431b88831d5a00842a1828d017a0a9416084432c3e23a449f85db2446294249fd01712c20c5c19091d32a1e271a474c3911fe63a247e090b904d22582441c5350a8655b242ac0210026040c20180c490670e4c7909097105f3dac23790cc8c37275c9a08a42887f17ec95a43dd887e009400d8021002610bc1ee882e87eb13844e143dd8c3627f41fa8a0707220e4c1ee89f92556354c4ec893f042e20cc28788610f52546c4d8483387ea281c37b81ff0c3627f41c78393093a42aa1eec61b13e227f41fa8a07017a266c1de92ad25ba20cc41889d910aa217c1ee8361127d0f76441871907b9186e221843f817a0afc00d8013004a008421f861b085a27c237bc391072657fa30dc44113fa23a411080bd13360e441c9897b01564b1c816879304fa20c44ec92ad228d0fd64ae83f4887f10dcb1743f58dee27f43a783f5087e23a4110924e887f186c012801b0042004c21f8a010bae20be21c962e887f186c21f882f13d9257633689b0911b088499a83c68c371bdc4fe83f524a21bdc4fe861b1402088422288e88c371bdc4fe888d08721bbc30a961b0c35223605e899b0bf644d447446f7888210d44f686ef1402586c2eb861b8dde151c29a83930cf655e21fac39107261b548be40bd87ea110c05e430b89ba270a05ec0bd127e431c4f883f513fa085c4bd861b13da111450085f90615186e21c83f4817b0fd415a83f512f602f45038a01218e27c429a85430bda089c1c8839312ba422437b92ab033e27e421c89ed24b6176429e8391077a186c6f28fb704ea0a9470d81031db51bde4bd8a0714021d342fc89d91ac6223444486f6817b0fd41c893df13f225ec86389f1056a28044ae9089253a02f47f689ed054a176c1de8fb72026040c1488ef4a53b14d42a184390bdd3fb61c893df13f202f408389ed0bb60ef47f68fb704d23a0292dd08912ba28044bd85350a8614f41c98a070bda17640838f811cbe456cabc40bd872202f42768408a49b17642eb897ea3831d4c06885f90b3247028e1c30504c944d611090049dd310d4511488b93a24d0451d4799a682271a3b6c4dd09ce14d42a18391072617bc3b68983130e222c4bf476d89ba139c1c88393014e1db45248a3114360ef43cc476d814e137427382130eda176c5098a0b032a034494e476d87261db477446f78bb21bda471c8e3268223ca7d8c755280e143446984a3122a23ca783d45d0a1929667838a550eb22962783c7530eaa294270dc37b05564f0c1074a0392724d044a449f5abbe3c1a4e1c39107265082259c5f92add0fd61fa860709650fd61fa89fd088212ca415c68f29fd0fd6474913513da08844158a070e9e0f1c430888907260e441fa89f92556276437b882f8bba25ea415c39307220fd44fc92ab13b20dc428288e90442431c4f8913513da12cc068850106f61d846a986e1127e1d1c0c9882b14061d542548fb112f520aea0a868f138627d424e814f1c350fd64748221218e27c489a89ed01a20ef48e185d310560fd4055897a905720ac417883110ca51dc20851c3a26a27b40108013072225ec062895d21123aac12189b0a363219489bc5f5269544d621b84b2a24304cc336929ea15712544fa44b38966257276fc4df205d34f606883ed07e24a1c88e918c922b0e3c1c9872b82ae1252259ca010966281c3a6872b218e27c42fc838f07220e4c48a8435077227b42c885d70c36188c4fc888d2556222437b89d8922b23a42598a071402431c4f880d1071e27f411092c310ca34f42fa93148967431c1c88393096627e437084d109c2137422344b38e56280447490c713e20e3c25990ab122a27f41dc85911a792456474802100260e441c991f7086a13ac4f680c3127e222e1de80a90f333bb477784671dbd12ce2598a01218e27c4068838f226e27f4445928710761e640788213043224fc48a84eb086a4d8c8e1488b804a006c0108013077a44d2395ca0111d2431c4f880d100da47b43958a07111627e489b89fd286a10d449f89ed04260ef4078925b250d222e1c8839327be1b8449f84d109c213744f689fd01521eba395c06d1402431c4f885f901a214041c7839107261d3489089f9255627641b886d52362222c3958a030cfe1a1499089f4a3631d34012801b0042004c2fa889101e2188410985d7127e58bc8cfc4e3205d44860368a01218e27c489089fd0e9a17e4369919f111610d444889ed0bae18828cfca01004a006c01080131406166430d9135886a58ba445c74d00da431c4f885f90a020e4c89a844d111627d41a189c306e61a2439550c78c22431a445c74d072611344fa84ff00da0e442fc912113fa140c21a83b713da207c8df86cb0bae505433f918d1386222c448837326d61cac8bec9d90da6451e95589f8a26f088492651358e621d9c86389fd13e24486110911781a24932863c38f0722038421050ab91d22454037895ca0f30e4c863909108da435a817c1a1263940b69a592af053d40a6a3f918f0246) (ReplayFast.packedGroup 6 0x10a435085f90bf6267c89580bd13921e0619287b28d43296436c84fd06e2287c490912b0a1a217c43886870d42166470d46a192423c1a25ec87110be1432227c6d909fa0dc450f912b11c61a1c227887110be3ec2227c5f90bf623c486388de819f066436c83710442335c50f89212b82217c429822109fa0fa437784bd0976113c06788cb0d421a1c43885f90bf6289486389a08d432484ae088651122217c1108385249e21c4310945f0d0616dc2cb86a10f0244448d180bd1329033e49095c110d6217c110838f0726451c92788710cfe126c0a387b1019e0344922524f8bf217ec922c9c9218e26528a3c9212b82217c110868710e217e42fd9147017a0c9488841e194b20dc450f838f072607845258a17143625cc50988ed225613ec36c924524de283a525c92124950786217924f24ee496c0f085f90bfe26a20f0ca59124207845258a44939b0e3c1c986850d0e273293bc50114b20dc450f8921071e0e4c50b8a1b12e6284c89586d9141e49bca61525b885e493c2808a5906e2287c1c78393017a496c50b8a1b12e6284c89582230db2283c45e926fa682217ca5489c6a4b702f4217924f14b2248492d81e1148a292411192b5130d07860f08371143e222c43b525b8e4217e45288a4904460664989524f94b20dc450f8921145a28c451484fb22561b644e4850d0d0e219c43a85fb133e54fc05e524d9242488a52ac39107261364a0884d0943f287c8408a54a19f24842864a1f8882248421a924b143d426e867909b08da437a925d1ed048931060968c40a3ef081c21051ed87d2248429a80210a860e442f7916b1385035e1c7839101ad406e3aa9218926b02f449a461b871e0e4c342861a9fff3ffc172901aa34708848d1517da00e0a4476a51098662438a873c3ef01dd43461c8839310e24dac36991eca173151c29a85430a7a0e3c1c986850d0e24749a0890ea1570ccc19f8c18a0cb08849254fef856a269a445c38f07261a14343888a946f13fc27e8a3693e324841c889f09f770344067917c93930e3c1c989c926822892471c38f0726238a3f9c75512420e3c1c986b10fe6186e343861a932b0e3c1c989952682268270dc38f072625949a0895894070e3c1c986850d0e280a4e6ca3726822732525d22307b924aeaac88609243292c4908915105624aa525c38f0726248424a81f71c3653fc397851d122a20ac49284ad14a9248649080250026050c70d83931483439c7a5846b2115248652089211c364d445258a3b1f76272c4b289b9063622ec1ee4fbb92ca57247a380bd13720cb445d4a4b9c364d448178a4b1c3614d40098393093a29144df844b12d609447dd83432b923d1c05e832d20c53eee4b58e1b003614f41c989d104ca0c6c8318fbb1fde06041348e829497386c9a8902f072612748738a450896422a520c9211482127470d902f0a8e14d41c98679093e295452591f714be4342520c9211c36151c29a8393249e28ec8fb84350882290c33991089243386c2a385350a8614f49268921123a28ec83293511481419649089490a8614f429a8547123a386c0128013072604f40979061a1ce3d2a490ce1b004a004c83290ab217204f43b3842b0a3a07d421a931d0942009400d80210026248448d9061123141968558e1b26a242e2830c3910726112c1de906108ea3d52520c4ad14811e0e3c1847308ce4192495c4ab1255493e2548a40a49b142c2a385350a8614f485c84ab1239035e06b8420a4671d449a7437586de0dd405e89a6a3db291495589e4a3a717e42fd917d945a431c4d351478846267a4aec0d1019e2572830c38f07220e4c83045eb886217aa776c3bd1dd942ae24f90aaa26b10d448c492b895224aa884ca3d2c36283c2eb9578a17312742508924a1673bb41f88633216542ae250892aa10348a41ee507b832a3d82830d07f090641ea816d2e90fbd405e4f092ab146d404e3a8837e9fdb10d427a4e1b804a004c1c98e1b296a3d8a7dbc2050e8d3d7614b8ed49c37151c29a85fc9bcb18cc160430f8d220c3a4bfd08912fd281e08391ec940307649c8445789fe13f422b497f848a00844bf83e922d625fc1f485350a860e444e1941b1fb525ee1c8897b212d27c6b0d89c3a172270c84083ef1dc525fe4bf89f10a8e009429a85430a7a2804503943506c213b416d897513160f7481c82dd0f65281e2a385350cf620cc4ce90789403151c01285350026050c500867b106528060098025028620cc122802107221c4438992d5081127f681082e520d927e6122839320c206047ae49f187263ef44ce8a3e93db008400984032795270e1f589c293b3041c1224823805e157441190ec93870fc477749b1a29a43f24cec025002652d24cdc55b27a5260e2b190ec92f73c0c1f690ba92e717ec2fc895d933a431c505493f87220e4c840846d215d24ce2ad82950bc6459c44c48e98e6e1cb436348dd82aa0d0c919428da4ee556a122c38f0772164431b82450a8e14d42a1853d131e0a3421a84390846262c46e898310ab1d6449f95c0851b263c2a385350042150c29e8013072217bc4bf828d218e02f44c1875b0bf2188c44a88670f2e20e4aad898b0886031446e90b9043e034407783ef250d0a3629a8543131e151c29e89730bf60a34221898b0eb23c1a146c97312fe14d42a185ef131e151c010853d0026))) (q (q (ReplayFast.packedGroup 6 0xd461a783e9143e151c29a8391072619ccb0d83510cca175c0ef90a321a611bc7b9810313d90d462a385350ce60d3c1f480cf12420e441c989e9255612f427a434f87d2287c2a38535072a19ccb0d834f06a2176c4c9439587d214d42a185ef07290efe8788ed6872b0e541f48391116e0d84a844395819e07841ca83510bb625da1cac5350a8e19e20f0c3e903c10d9e50f94b912e90d461c9909a869f1994aa4427d87d624aca7841df9e163bdc84383ef1dd5033e1a7827d03be287c33283670a8e14d4067867312420e541a89078872b1d2c4908a0312720f741928848869f0d3c13e81df143e19941f485470a6a033c33989210042004c1ca8edf019225ea1cac38f07264d040ef8a1f0cca1d2c49083dd084e53b451d88b1113a1ec47724351924210ec4bd434f871e0e4c9a082f704fa077c50f866507d2151c29a80cf0ce624841a786850d021a0c4e688cb06a213bc84b8921072242ec1f489210a6a150c1de83eb139217ac86e4351870a0e3c1c890c1213a42b41de83bf072a4f241cf434f84fa077c50f866507d2151c29a80cf0ce6150c1c8834f218242741f585f321bd0d3e1c783932682077c50f827d07d2151c29a80cf0ce613d4277834f03b227c21a7ca370e961b541b88431069e28a41a888710bfe268c05e82b511ee087c30d833b12cd0d46332874b2a210d3e332874b069e289491a88530ff50d3e36a83910726112c45c908f216a214c1f588ab0de109f650f81df0a8e14d4067867312420e3c1c9827d06a23b7c3c08a130cca0d3c9a08a0f089643321a7c781069d2126a85889b111253b2419c2192a411e0621a827c8c3719943a5961086a309f41b38435128d09f613e8367143e077c1a8894a84fb1e04817861b04fa285a3c0c781143e077c1a88a16869f287c0ef89c7069e26d23c0c4e3143e077c13e83518daa0d42213c6d504464c7a13ec1df143e09f421386d506e229144e884fd0f0210dc52847fb915653b23c0c88b0e9624848e98873113a2454a85832b124909f62138a1f124209f451d888b148a2744350c44f109222e213ec1df143e109c13e89cb069e26e2213c38f07264d0451b8a1f03be1d2c36a85470a6a033c33983710722199430d8a3b1116291445c844b0ffa42d48548875081a474c516842714a1186e0ef86d5143e0d4698f822307b909f651b81df143e44ac34286650e961b5498f86f50442088c45588f7017a4dac21489a30bfe28a20efc367019e287c1c78393129e09f49a08a4303be288c21a8a572256467c52641df819e0e3c1c9827d2682290c1b3894f143e151c29a867312420fa41a88a4d2256295c0ef8441097b27c421dc1d510650d460678367129e0e3c1c9827d2682290c27f8877143e186c1b889211dbe0d4452b8a350eaa143442f886b10e220242ff89ab0f0202f213ec0cf13ae0d9c4a78877143e186c1b8892104fa3b7c52b84fb0eaa0d4451a850d10be21ac43888090bfe23844d54351819e0d9c4a78a1f1dbe295c3aa84fb10ee186c1b88921218e26ac286885f10e210b42fd8a5c84fb033c4eb8367129e287c46f8a57149a09f43a9875714ba02f421d84311356288c96e8a3484fb12f44d5827d0bfe17ec51a843114b909f60cc84fd10ee186c1b8892111521fec1a8827d12fd12f630d8371218e02f451a8325097a1ffc1c0821f12060ad421a8a5d0d42288a25ec4fd10ee0dc44298871246a17e425e8a2291bf033c52689d7143e237c42f87f5264e2702470c0bd064a438a46fc755219d21de1c883930d9e1b64a068a4c8f03438c19d8970897b10ec52e4367819e06bc1b3430b828648320efc5470a6a19cc4909078819f287c067830b07ea1bdc0c881df1242151c29a85430a7a0f743ab92eb2446285c056898a83bf077c06783931aa60c2c50f894b125e1d54490850d10c6219444e8891097a11144a644bd940624842cc86b322a20cec49a41df819e0e4c6a9830b143e077c4a58a03126e50c419a892e83bf033c1fa830b143e24840ef8a170eaa085c90c88610f52546c4da41df943e077c3ab83dc83bf033c37b819106160f7410a81df0256489481688fa83bf008406783f500260e4c6a980c30dee06441858a1f0a8e14d433c81df137e49ac47041df866222eca8388fa819f033c25e81df088621dc21a81990db213f41b88a1f071e0e4c476821312ba110450d87810ffa07cc45c8147092a283a43bc1df019e10d4a1a894690b710ac21a8a0a83bf077c52547998436553a3c0c753071e0e4c4b988750d0a1a1c3cc8a0e8d4317e443b44bd819e10d40ef89212496284a0f0c5350a8617ba0efc441019f033c8408a44819f42040ef80cf142e078425e8433145a4b747f744bd943e1d5c21688fb142e28b491a885b051b20243ef41e1817a269c50b92dd085a28b20efc437019f287c1c7839314b207840678a51149244ac51e934113a6077c14680bd135217fc2118a30851b24843c041df871e0e4c8958a3d2682274c34386d909f60dc449084bc819f078452c80cf148a0f74490828c819f29641b88a1f12420e3c1c984fd0db20664067888b23a621c443a87ff109a1a844e893411476112c24481df07ba553c3d8c331137d1a8627e8a5923a6287c4458875109a22a4490844f147610e447d8fbb122a249410c9640889f112ca6a40cf94b2287c49080cf089e) (ReplayFast.packedGroup 6 0x24544f0403b807619ac4d6403b913a21140648a1f12420e1401d41ed90c622740db8a1f1242151c29a85430a7a0e3c1c981ed03ee1d541518351923a42e49a0835113aa1ac21a8ca1f0cd62432151ca1f03da218c48a894905460cae33589b885472114490847d046b04cc4dc41f7924a245451d41ed90be214c431889d108a212c06b81e107ea06dc0648a1f12420e14342848703da233c4a58a45117e4c2c2dd87190dae07dc01dc6ad08fa11ec2bb8555007648820fbc1b7143e19ac4df41ed943e1d540fb80cf01ae07841fa892110c6212c50f8685091223340f681eb090e13fc42f8831113a1bbc1c284370846292451485f9250e0e6c43885bb046a1ab42cc8966846b198433486da83ef287c490886310961a1424481e510be214c25c84bb0b7607dc11a82a30d4e24841c98245076e4322151c4791242009400983931e4227e409e42358726422c50f86690cd6078406b86ef01921004201908d1dc24a0c8448fa883ef248450f868510c622743aa884b090e1ab42bb885f10a612240f284bb0dae1c8425c85bb03d621ac40487d9108a03241c2847d08f600ec2aa8397101a1eec11982350546231c05e9635118907860db80c9019e287c49080250036008400983910726277450b89192556245450781e10d0a0cac4768221117a218c42581f70912251c27880c303ca3bec0538366865707dc195434f86c2035a195c01b002603240128021123201f40728a1f122a283c34281e1036e285c3aa83930722033c4ee92ab12420e3c4a384f12036429c8458e8310c60144887889d0abe15543564329924227620fbc0d70192033c0fb427d836e035c0678a1f12420d844d6830b13c907de1b089dc836f0324012801b0042004c0db8915226a0e3c1c981b701ae1d8c064802100260e4413e9435092a53fc22081f7040e1cf406084350a3a1084476876d128d09f61c78393036e4d0406b80c9019e287c490843d13ba0ca44e3836102920cac4a38211025e06543d08172836f06dc21a81e1819243ac19441b781ae0324067843513ba06dc1b08946836f032422188ed124200840098393035e030c4bf80a71df1035e0f080d714ae032477440d784fa035c369839481af24842a385350ce6287c332827d1c1606dc06b834f081a1d2c28086f5115621c433f868529fe03241a84395886a0ca21bac3910726405a1a8c435141d0d3e490838f072641f213eca1f0cca1d2c0f080d70a02033c4908391072627941ba888b2556291436986f5116222ac44e90d12a1617fc4d387b1017907860f0924d017907864908a1f03c209f4430888910c6227452f8755069e0d44a85434f869e248450f81e104fa21844448863113a297c3aa85470a6a19cc1a886ad1e8e255c1378ff486a31c7c37a434f9242287c185c27d10d6202488483dc83c3297c50f892104fa218c44e87f313820cd44b840d7943e035c332834f1469035e06b80c903c20c2c2118a1686170784185834f8192108c511430b83c20c2c21183298192033c1c8839313ba4aac509430b9242287c13e886111121d5436986f483c3035c0678a1f12420e441c98a3513be28b4955827d1452218c42f884b113a214c0f089c90d0a112c24481e524a9078649086872a160ca44b140d790b6032606b85470a6a0e441c986790616032483f908708e226747a240c98192035c29a85470cf20c2c1f4839107260d3c85a84791eaa0784859434f87d20e44236846f1eb6078431981de86170e441c99083216211b4860427d8eaa14320f0c1d52a1106de49083912175035e06b84410191035e06783910726035c95589e503c20e4c1c892ab019e354c49d82170dee064450f87551242143443087a907260e44955893b12ee02b40db41e1943e033c1c9839101ae4aac4f287551242143443285f510c2222406483e914aa27a436786650de20fbc216844513be4d2c47240d7819210b41f480cf01ae07844ef8a2906a2287c3aa89210a8e14d41858673146a1994369827d21390c2e06789df143e151c012853500260e4c33c89b70cd60d8418541e1877a0d3c0f04351884e13c20f0ca1f0eaa248428688650bea23dc0f08986869f111406441e181564d2a06bca45077a28b2064c0cf143e24841c78391072607844f392ab149213f41a78a5914a20d44acc934113a60dcc343850d10be21ac06484b5096e0ef44388a310bee035c210891511fe033449382212c81032650f81e1069e296452883930722033c4f392ab06a25664490850d10c622741ca80c907d2109c841435183c20e4c1a88a3d069e294452c80c90722033c4f392ab07d2287c490850d10c622741ca908b084f0d842774395871e0e4c9a089d30d0e248448a892702920caca7386b086a307841a78a5114b2032406789e7143e248434283510a1a19044508863124e0c5c4258845044a122423e8147025606221a8c66506c229721a7c1e1069e10ac518434f819207841c98391019e279c9558a491242151c29a83bd286a24fc33990ba81930fa40108013019207844a68921069e02b44bf434f83c20e4c1c880cf13ce4aac524834f14620ef44908eee869f07841a7842b14a10d3e0f080cf13ce25341c9839125562924490887f131d07864908391069e07844e1434f86a20d3c1f480cf014600840098103018613ac1b089e5088e23946b390c7132d)) (q (ReplayFast.packedGroup 6 0x27fc23d8487082601b488b4487ac3a0ec423f849d13e511fe0ab95b6882748a421d844f13fe0dd41b889ef0bf21d64068822107720e64209447b8956244a227d229087b0dd44bc863312b60dc411c801f0a8a10dc1f189eb2bc23aac12189ae887748a447344338b22188a218c4372bc1109e1b6925906c510363a887de87eb03449a743dd9fbe41d41358fa287373f641359068803310d400c4395843e553a066c33b0b32008200cc3750032110406643938e3610421c8ceb91d4e09a471441998e5a4d32066c4430a8a0dc400f83e30a6e57842f7819907220e4ca1a8395073624c405580cc87370dc40548213019a26044c285f901a20ef4964439591b6235405680cd8bb60dc477a8395077a23bc4f7821f019a4da21cac371144e23d4b1e89f68727137445b43918a8a14dc2f795e1003e0f8c47e8a2f131a02ac2a48023047208f44e188b72022119c26e8a4708c63bb20ccc37107220dc40cc8393073602ac77a8395146658f4502439581560dc43a683dd13de17e40688395263224f21eed2d9043e033606692cd0bee56ba1cac5f901a20ef4b1e91cf13ee086460184df072a244a1cdc8ef11ce24042fc927f23424b3446a88f50436300c26f88d1072b1cb48f9439383320dc446d898113221d348c6889710121f7c4bc439191fa28bc4ff898d14b6034496c41998bb6175c4c84019888623ac1ba80192aa6250c0118239002225f405389b30286257c12181331d25006647583710a92008c0cc84df09d6284451084630da6110450c874d07220e4c4f58917043e00621c9c371141203444f5895f06e70ce4ae24019941217e40688501003208ec29f844d2b9228341d789c50d120dcc88f88750f2e4c521c8c4eb09be152401184632c12075c07541998332110450c437181c21844ad7419991d6007c2a283e3141214042fc80d1072606641c895ae833308fc11d8197141a008c00c801f047a00441008207062a19fc39787370d2247cc601835f143a246450889db0ea6052c10c83710db206648f54393941217e4280822911d608fc11d823d138a0e4415982010a3a50d49a887490e5a288450e89eb06be1a1c10f8325070254744ed43918e624d321c7c6890d410e168ed8dda86eb0ae44cc8441245226921b3c74d0bb21bca1a8c60b05650d3e3ab934e86570874255851486531664122430b83ca1b24348834485f71bec38c86f8854712bc8e5427d8026581212ac2d106bd091611185f9004108d613882771ef9085e15282b883ef075404a92a483db11bc83141b78c0e58b20d9c68d0b1d03ae79088c11ec620ba06bc0130dce1bac2d240d3842e08541098a98817b085c05480ea804b136426986e109ed00863ad94568027004c30a83290581006e7ce906b0526401a009c0d303da06cc01083dd01ae004c21982b5036e110c00d89d1134e0954012401b8036248411190e310061e8c3f580bd13964a3448740bd8036151c29a85430a7a02f448e9529121102f600d892125c1009600d802512420e3c1c98a2d1b361f6c3d187eb268e28ec226868f093624940a3821b02e9008605e88ff0366274c06981ed0036248406b81b7088628f44938a510d12053c85f879f0f461fa4401802105f502f607280130581008612a89a910b202f2009c9210042004c1c88441086e18cc1ee80c5249a270c50b40d3836607b44b7895901a624840108013072210dc06289610c66270a069c3730036248421982b512c6254c28080d301ae06dc2218965120e25ac0a58689217e08743cf87a3108e1de4431844f032246444b386f712e107b6490806d048907963b293a4836706cc4908a070489078634895c68367009434883432b8e24840f0403b8d12113a00dc317004a248400d8767048a422422091ed086a0edc36589611f121a442a5401b836600ec01285af062e248400d85350042150c29e801307224224ae386c90d2210dc13280c51f1225844e18fdb0e1e17ca01dc92100760786a198244807700ec4908907124a234c49395c104421d6443288af11222424863891b019e17e498741b388860f740d981b7924201f412241b380762484911892481af20ac01240cf81a24ac2064ce27284d02963b282bc80770f7419c832f12ad00960648393019e00ec052821d143e1d540b28921004a004c13e813d140622f4431889d1e421ac2067ca1f014a1d5401d83dd067a489a064c03b143e0cfc90b40a5836e035c01d80cf13ca287c49083611296529c1ee403b83c210e406b81e107ea06dc0678a1f124200842a1838f07220e4c05284ed019223244f289e311ca2444151828f0eaa088448a90b1214e405445e89e10b7a218c42f86851096214c24481e509761b5c01d40c9869e02960db8a1f014a03240fb81b711f6287c49083dd03660c5c4df866b2abd06ce1ee81b7143e151c012853500260e4c33c8143137e0cc472e40c992421d5445e92190442235a052c0a503da112c50f81b701ae07841fa8a4512420c2c4dd40a590c6227406780c9122a02941ba40c9943e06dc0fb87551242151c29a85430a7a0e3c1c98350814b24544798949032a0cac11a81b703ee088450f875510ca224443087a910be20c4431884503c2035c37780c9124211fc0d980a5014e10dc2118a3d144a03442fc8621261a4a1a195c32b143d0a8e06b81e107ea033c4f189110896) (q (ReplayFast.packedGroup 6 0x1a7c1da871309de0fa469f8251008635e40ae8ca4876b36dc328877e85d746ac6db42e185d6235c17088e105c2511446f88c5076a221417485070a1223bc9188d0b0906340a1dac26f04da099c68b8d2f1942120c1da8d2c91bf23141968333062e082c28381fd05d6062458042eb91c20b8647382e102360bac02088de910b34bc241888491bf52d46db42eb91ce2314a6382eb04e63302462c8c511ce511ca6288c511ce0b8408d82eb1b6e075c2818505287e4e1c2788e1f19d60fa414b81dd1b850b8617088df1b11231618b873f04162314188865111da1c4c6db48c591ca566ca2283170416141c0fe850911c20624477923124ae23146878d0b1a06327c241817115912316472959b11c223bc92b831703fa082c0c494450a0e0ba46998d2f110a23142418ac891df33c41748d2091cb36dc47288e70e2623bc17482dd059e33d42b3946c91df0c5c4728db711ce1c4c67782df1a4a1944476c7330e7e19dc41586ca91d711bc69548e791ce34ec1768cee91cf0ba41758d1e91cb0c5c39f88e10e661b1c18b873f0416094c1898c3291c701040a148e1a8d636da46dc5070a12236a46fc2eb1a490b8617082dd1a75236e2c083ae91b30c7461848c9841a082c0fe82051191235e69982e91a1d235690790f891a718bc90048d1996e328c659865f8906197a467cdb31a9632dc13481dc919b141428388972882226c68548cb8a0e14146c094411bf123266cc8cb702d2343a463c5030a0e2c6435f88c519f605c464f48c582d605b465348c184a633cc1388ca08a87150c8c548bf8052337245ec0392b0922c603c8026915f1b1c58c438584360e12455cceb05ca3332454cdfd05ca35f2452c49d09562c2a450cd7f05c634ca44dcdfd05de34ba44bc4f91a3e33bc1728cf489f313e46c482e31a75222e2a085330bdd0e760278051073921fe5dd8667177121ee00593dc90ef36bca398d7890e70d0c34895c90d96160c9489161031643bc8c446898d125352435c86b095212ac567486b959612b45dc485ba62e377a349c4ad095632120adc69302b6125242cc5670d7e19d242ad59d0629149e27287168693443490982f706910e160a585268047062c2a48023044a075c8b88384909341847b248478bae564a1a4c59f069201d2417c641030d1f3627181a10f9920ae2b3867a8ff72b6c56e84a117e91fce0338dcc8fd316b42d3854c8fb702a48ab47d38dee076a3e6c22724751ede2fc85db25990c2e2d7830a8f63101486240df81be009a3d0c0b7017619023cfc5670c9e1afc33c46938926377c34982d88f0304c419784a10296247c1be476d893a488a2d1c7cd110516862d1851f0b411d2e01693e88e931614ada401380261eda38fc0130fa5144e00985128df7004cadd46f980265832372c0130dc915fe009857e834b004c0d246f780264b8a378c0132b7d1b6e00995c28db3004cacf46d78026574236ac0132a951b3e009957a8d63004cab2460d802618322bec0130af91a9e00992b88d43004c43d46818026471a339c0132609180600986008cd3004c45246618026465a32bc01322d9056600981588c83004c87d415f8026057a013c013004d1536009854c8c374af417d45ff89564eca1fec3fd287500460118011028117ce1f783f11fc517ae21683e28bbf0fc47e9437586fa0dd440345bd9e7e09ac78743758f5a0dd215ccea5052a3dd215ac01905320ad415c45bb8436498a2d2c5af0d1e50ba2c7ceb904d63b62101c2031f6d0ca619d83288a9700fc500454787da51a22a1c26d266109560d182548a7b00f44c145378cae560a29ac6e129d501de0a9807689eb088c70044eb880e4e9a25ec68b2b7112e63ae9568896f024c99744b580260a6400c922e89370874a7c4487863e50f221ec74f29bd10ce2e98c2a88631d549134413865e548a1c9c2771ad10dd610a933686e30cdca2542b78ab6177a15ac0190532111415b40cf8156176c8e7401f8532458a00cc019019e27ec1ba8433056a10c400f8019019e08ec1ba8433056a23e410f8371145603444b48637082608e411e8e4300da469421b8ea90f2628541f5883107264aea00fc019019e08ec1ba8433056a23e410f89690c6e18cc2098371145608e400f8545047a3e0403691a5086e17d41f18a152bc22014755901d04ea0df2219c41300320dd41b880cf145608fc11d8a4f0bf20b04083810312d210cc10d8923087a4a8418b8321243a273a21ec0cf0032293c2ed8439142910ce3ad801906ea0dc40678a2b0bf2104c11c823b047a49ec96688051c862244219441380322624067c0cf245225e2067c41306ea033c08182b5087208e429b8545047a17bc75644138826033c1ba823b047a040c08382b506e208e429b801f0a8a14fc91489ff08720f8c4f585ef0bb63e0472f915b202211cc0ef441386ea033c06a95af0bee0ad44b6895112b6088c96685db0872257a067c0cf11b20884209920312b5033e20980cf0b2218dc911841306ea0dc447389ef10aa27fa067c413047208ec2438279062e1ecc473822106ea0dc44f7843d13fe1d64ae085f9019e219411a926c890f104c1ba8371047208ec0368f890f66239c4f78221019e10f43ac89fe88f709b47be444f8b32188a21dc23f0476065c2a485370a8a14fc90e830f1251104e1ba8371245210ec11089ef089e) (ReplayFast.packedGroup 6 0xedc0c28ded08de36dc687802917de33820c2c13500865114a238e0d08f2343a09ac135030a36dc20181fd03aa346c16741fda95e36da0c2c043041a119c68d9445117d05762558c24808736cc106804311c233fa09ac3b7000d010e68d8db2800f001c6558007196e061418b820b03fa063439985030a0e1cfc4578007196e51142338cb2800f061409a82730086001c1f48205275a36ca003c73f030a0c5c39982eb0d8e082c0fe818d026a09cc0218db70a06141c2828b1909e238340d7856105da05746879359000e091a176c1d71b6d0bae6db8185026a09cc02185030a0a0bac9d683e902990bae6d98205830a05c418b820b03fa06341764135826a36dc1028cef28d604d46998185062e082c0fe818d0e66140c283873f115d081609a8d33030a0c5c10581fd031a0c4c1da4185830a081465b81351a6600bc0218db70a0614241758db30ac60e7468b8637088e0fa42018401072e33847da8e08873b158c02185030a1234fc13b8d6d275a1efc1f4910d1b210d063df910d279d0bae6d9844501ca32dc09a8d330086141c28485630a56352c91883b90b06456c706846d08f237b4a238d0e840b0614102839d19820bac09a8ca100861a7c35f8d17068234fc3ba803d19550e761ce8477193d0e76a23846919650d0609a8d171182566a11bc649046d08160c2820505d7010c60c80430a06141c254849f18490b3629985b0840b081435f820d9a3608346e18d1f08ce511c6fe420d9a3611cc234949719fd081634f813500861ccc39f8d170d8634fc1a0944511820814697846b05d508160178774830b07f410582cd02560614106820b03fa08146cc831308d6365a189c7330a06141c39f9445115d0b36106820b03fa081467d8d991b6e082c39985030a0e07f439f818d163251ac363415d82e2232209ac8d503fa082c0ae8185026a1ccc28185070e7e1b1c58c8e0d1a1e11e46d94135859a04d468b815d041a082c0fe8205031a3664176824f118d0b36166944502ba082c0fe818d1bda0c4c12788c88627010c283850515da112c57542cd82ba082c0fe818d059a05c4176c0430a06141c170caef05bf127457542cd849e5114659846b193d04d60ae859108a643e41668d8f0b2243e422982cd05be51146d7859108a6043c0b4834104e20e7401680431b6e140c28280750f0a1e7409a81af28cd0b7e2c8845321f232ac166c341288a0b342378cb2859b15542c88271110a0f020aec8d5041607f40c3814502ba1a7c1a5415d80861ccc39f8c19020b4be436140f98a7619e2021c04311aa03e416f85070a0a057402188d505c20b7c238847910ed010e02180f91b6e041491f88cc820b010c6db923f059a041423380f91b860bbc67f410585da0b32021cdb7041607f4082818703ae04ac16680f900860c4c08d93870286002c27984731bae0ff467544f399a6369c1fec8db00510c4e166831307f9010e08282cd0626010c176c31301f20bb469d404387320ee402183fd81f20b7c6c484691af9010e28285031b6e082c0fe818703ae13c41f4943f02ca010c08d93870286002c3f880f905be0ff4a5688ca87fb13cc1fe8cdd08ce334a279cd5908e6350a1fec3fd195636bc3c68bf10cbd0ff68f188a9101a09a488c88d0859b041402182df1b6e140c2828d7f1a660ff468781d7023650fc2789387028638241f48ce100160a5c01487f1119d041602182df1b6e04141668d7f1a1e046c0eb804128f90b3608280f9059a23342348d1e859b010ca5e8db6820b0edc1fe80f90e661cfc361810505990ff607c8e0d05de34ca082c73301f21cfc36184f90086041469b87e2820b345c13580f90626226c2388d3a81f3511442c80f925f223ac69740f98e76225cacd8d1709e6216401c82311b6e51aca2285050a1204141fe87f7114232ac6d78db31b5605ac1ce838d021e021c07c878c820b09ac082944904d6385c454c29707e20772082ccab19a636cc6df816b25a604143c6473b912e566c68b826b09e651144508cd31b5e36cc39d852f0ad652346df8da725a632b432f473b91420b7c39d8d7891432164a2283c11a36216244bcdb72baa010a279cdb70a0a1c4c28181d909e521666db871328d6010c16f82cf10b233d2442cd17073a34fc10585030a0e07f416781870e962c5c8eb478d805e013c134807486271124a2294471199010e02185050a0e0b7c6b994411b2e0c4c6d1846d1b1d0c4e02182df1ae636dc105873f0a0a1424328878d1a2e566c129831305ae0b6400e88851a4e1c4c1a9826b1ab651b4298856b07ce363c6cf8d9507d60a4c0ee488580860b7c6b9873f0f1a36dc39987130d9654ea3c6c04305be35cc2b3873b8ca217f46db42eba88a114c6978d3308ce34aa16fc2df05c604ac16182eb112e511445083b588d634ba175c2df25f20b9c09585070a0a351216fc2c3008636dc16f8cfb059e0b84aea889685c3051416742df9b6e51ac16f82e105d6483c699920f288e0bb62348d2e85d7483c69d42e185ca36dca358e0d0586511c4548db728d6119c6e142df805236dca3582c305be22ac6db81d706c6040c39d42df9b6e51ac87c94c6859b140c2838251a43e1e345dc404385c205141708d1708a60b34170845305be0bb487c85070a0a010c0aecd892882481a021c2e108a60b7c2b78d1704de36dc281850505d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad42e8495988e625623bdc46708ea3ce224bc77b092d25f64be89d686230c4411d830c93b7276c4ee8331135e2eaa4eecb95066a312a4edcb7d135e30324ecc01522c125f64be8339067e316a4ebcb9b17720cf4565465b8cb651348c749d5897e510242bc85706470c8c577831915f50c8e191832f180d274e476871f0e6927465d387b31729273e1f5905a8b2b048c107449795fa0c8457b41a7803a069c2ca415f82be125a2e8c6010ba1273610e8afc91b3236471683eb1c6523661f883ed1d011fce90688d924561fca4e5c1210da927263478d5e938f5384570951f17c11a5e34b82ec938b1b641e049c1835a08ac032889b22c126fe19a89af17c126ee04e83e091430db445083649373130427749b786720c8456a49b5862e1eca4d9c64b25e526be196833b183108d674382351fe209a47df49ad96e212ac55e49ab8eae0dfa4a8c73712a126a64d48bfd093e2fd24d4c4a9093a2fda4d3c18f1cd526967ce906904ee39b24d1c27304ce3962229d37d08a526861bc869104fa352425e87010ce2180449748d591aa0d9242dc85b032d1e0610d8780933f027401346f38ea21bcc95e933e933b1184075496192c22e6a4ccc03d1d4d265e8058ed905223e824c8d0ab13220cb419a8b069323264460c49959fa63e641359050932709bc13a8f7893230cfc19d8ae48b1f163c753498f86ee083a117cc33045d26360338157075d262e1288eac930f00f42bc898693130a4c14b8eca930f09ac47548e584e223924c2cf7b1c91256e4ad86ce930719040138313031126068298ed1052a400a15cc96b019209cc13682b91cbd25fe60f87b3181925f692e8b0292f70a5c82949779d620a547c84975849a440c298800d07c525ce1ef938f07c125c655f8ac306622b3a4b7cc1916f62e043518abe8e932e9c9118b94845f1d2460c833b045d25ae76d896b052a3e1a4b5cea705263b0a4b3d06b1eba3e724b2cac5174e2eac3518b9492c71154689431189ae0c4248fc20703f2062248cc91f123117462e8854c8137026c1474961958612945cc46e78dd61b9c3f4495f8aca17ba4aec93b04a9256e022818a8d671d4c3594959921a3dba3f1c3530f921f8c2e84957812a17424a9c73d0e621b1a093c12722b125462e8857e929f1b5c361494d8b8217b2376c6ed290d252e2bc85771fa917a62f485e709ad252600383ae928f194c8ed47a582921e924a1c01d01c524fe32586790a5e1a7249ec22703b524ee39b8357062924e63f188b692371c1448d4937a9961172169c36505a6465249ac43722d502ee14c8019038602ec47b492f8ebe197a495c607053200641bd87650dae0bb2494c45304c9249e18282ec82b71f240ad48d98fe611e49064857982a2364581469790ae1a5c2a648c19aea23047ca8fc2924b11e478141fd83fa12ac2508c52924708747334921885a48c20b6c21d14c905a60b48e3d02da3a2248fcef11c4205b4717491d8242476a48dc70d05d924667788e28922f3b543528ed8922b551c7ac49139d323a841f58e9a9223413c23c9072921f11e4848490d88ea11dc84e44d78d321a542a64359853200641bd828306b2190410741a5834a135a484c75f0532006435b860f0e3d241e2e582ec92071df484a49018d6e1af41764733844a1cca47fc35906c523f67818e9d08f23b8a47dc7030e160bb247cccbd0a62229a47bc37b0c82226a47ac58b238523ce47685ec82d305c40b48f6891e3009427848ef844a210a476c6d7076923ae2aa93228ce7060c0bd867291cf060c0bd820e91cb013c2bc93d091c319cc06248dfa85e1b242b586d691b71bdc10748d781fe03d410748d5844e067c0ed48d18402081c09446578cae1c5a467c64122e523360d284d49197057c24a45e1806a178239ac7410e6a1b1a464c09d01321582267c50505b1133626785cb07cd080e2668202918f1b9426b48c586ee035c176435d86ba083a460cd7505de0b8c81e48bf85c60ba481048af9f1e3abc14a8fc68347069c0d180268a3b01140bb817d0ce6147406181bd00b122ae1bc8155041d21ce1a186910ebe357c36385a70b5a1c7c1da860b10e522861138502913708ac06a820e912f0d4c8c7451d856a19cc02286a70185139e3b184e70a39221625a82b290ef0a94b27406580ca01841074859803a05023fbc659037a083a3f9cf5f1edd1fc604d820e8fc70f8c1f085cb09a919a62b286692b411e7634786ca8f1b0ecc24c47758eea05c40b58f0e8eeb39140b68e348e9330cc5bc8c19064a2dea003c0070fe51d1e00393028e7f001c3a4427d800e09f239dc0072bb11cce0038f928b83001c2e046d5800e5932366c007201d004e003801282c7001c0b1460f800e183a350c0070da919ce00395388ca7001c329464b800e192a330c0072b15197e00394148cb3001c6f44561800e450a295c0071b8d142600391ae8a0f001c3664505800e1962281c007267913e600386a08243001c09044f3800e19ca02cc00700b111c6003916e88a7001c8f043fd800e37421e0c00723250ed60038660873b001c89c4375800e44ba189c00722490bb60038746841f001c10742eb895a5482167c21506e908361128dd30311082e00386532715081619d84a90f6507f6581849d1601061669a84ab1f9504d638a8043880217c2014c0412945001e09a8043000e) (ReplayFast.packedGroup 6 0x4df49088a5f873a0ed4373836494bb23a44a9892f2472293e51e82c085c32f3456e8bdd17ea0bbc1c2415d85c21b2497c827902ba277687b83b882bb0b8436492f904f2057440f91bf0d2224bc91c95c705560b0452687fa8cff1a0415d45fb8bf65192170c5a70b5a057417086b50cfe4df433782b50e0d26f606a8350921719bc383cadb076919fe17087fb1056193c1d8917685c305744c885af0b220b845e68bcf178a0914160842f17910b860ae82e10b5e2b7c4c88ad715ba088caa7880710ce4672170c15d05c21d7c363868f0ff50b86170815d1322169c0a287fb159212ac5ff866d1ce63f847d242e182ba18243fd42df887217c20aec15d05be1694ae3869113e50b7e0ae82df0d92207c8df92f904f20b0491c821705560b8433f8ae506422b8c4979199060e2282170c15d05be0b048df881f065a0c6c1998af5125e293c24081fc85bf05749be82e10e0e242c5778ae506422b8c21d82de92170ce41938c15180a129421d8c108e0f0b849be815d065a0c6c1998af5087607f2170c59102ba23a44a982e10cfe2bbc5788ae506422b8c4978af314be0e0a33fc33909563052170c15d065a0c6c1998af505c218261d88dde85c3057419681fc82bb0b8497c937d02ba1114ae385af0eca1cdc3488279125248e41528a5c82bb0574170937d0cba1c1c33f890b15e22b9452b8af30ebe19bc338849d15d61e7434785910b4e1fa41da82450c122ba233fc4ab02b910ee2d6843b2666585c8ac8127227a2774a3f860b0dce0e720aec2e125f24df43838aef182a05746169013100620043f5888915aa30a42d295c70b5e309433f869104f2052c9548c0682bb26f43af866f0ce205743ce84e7073a2b6e340923895ab19749808c2c85c31c1c56a875f0d8e1a3c170875f0d8e1a3c0ae4ad58d9216bc2c8870715aa2bbc5788ae514ca2bca56ac6c90b5e0b0436485af0b221c1c2558c15185230b410d85d924ce10bc2fc8c22959343dca4a95b694cb438c52fc8051122292a383c707088a571c2d787650e6e1cf43a086c925f209e491c82a5140e29760058015086e18cc062896a8e0f0b0452e870714ba0ad49be85a70b5a48e452887390552182c340871f0ca24662528c6bb0d6a294252ec2430d9205147d28f9f247e4922383d2f904f2085c97c8439085e040c4b583b922a618f43834a5b9cde05ac79f4505a0da27f432f82ef0a0a0b6408d8f3a94b30d4c75644b79f3a12dc8354a57a1c64af49804a558d1e061225bc29705263b5425b900694a30ed4325882a949f0cb4199831b15ea48e458080d5149b05844504a499492358a525c5d90c3d29263908366948f020412689a4948b2e049118b7a88f711ec7254a43971a17645c84a3d81aa22841838217233128ee5688acd15962b1c56185d9044617e4ab54a378eca0b0250cc63320d5284e2ca82da932328645098990946b2eb49b74a33888628c622082c09273553c1c094db1929226e8cd889a821f043408790369137226c1bc834491370d2c08389d7058210dc8b586390c6618ac220842d0766231415a831714621adc32586e912020d146ef89a1265e0db41b2819f0fa2118c277889b12721284756489b8ff6226a518c10706160b024acc9591e9127ae23b86fc92b33eac171902a921b40e47b282e31f791d1e4ac890c839715044f541c18082072c0e08746933f0d7c12a899e945f0d6c1b24a2d8aca169c4794a29826604c455b48a585fe0d5410744a1914a31ac2508b0c917b3d247f288bd212507360e881c5041d070e0e681c3041d165608f8594944f1b5437282ec8ecf0c4c0a047638ece1d8c33b4a258ece58ca511c6910d85221e297853b110d283e5608319158524561f18ed292270ccc78046fd922624541f783f11e8917b62b585c10dfa17b24c7ca0f131d288648383de943f15041ef4a1d96f61ecc5c04a1b8406272a50ccbc515a60ce45b3498f95ce0ce46064123aa8a1944091811f131e0b5a50bc79d03090f9648383e494270ccc1968ad694230ccc196831b15e9171e2e385cb07824292362c75f0d890f9eb2284bf003a50a41f34a0f86660cb457e4a0d8c26192a483c5c7120d26469fd8abc92e326444b88a0d067a547a506cefd173d282e497834494131c044f74a078cbe24a20aec4a102b9281632f83448e0f17c43af8d5f0d860d141bc870694073adc0388fce94033fa42f98eba93ff1c8495f46e9aa7a0f8c1f086e9120127ee8ed80ea93f354f4b2882ec93ef16fc4af46998d324a42088d15902224d023e7c7cf293258824f9c1fd030a55cc19c8321093a2be24dbc9b717a20c9c56b49f1a1263d9c23c90da93df1cdc39686c293db2fb456c8bd70d462fa2166c53b0599125e24b8b8893d714cc2f6493396aa16645ab47078ad61c1c2e085ee921f14bcafa48c5801e479a3e5c7cb1801226e4e189de90e71d9446246f186f221ca2ffc21d0bfd1b6e1f889328d43089435040bb88ee243a05bc0b70175139e37886da87ff139cab3437b86f6226a0fbc3ff03ed06a62b381a893d3084c81641b18e9a06c2499c5b91265126e3aa849a93cf1d4c93049e5852e52123dcc38b0f71278e09295e48cc30894ad945bf8b7e19824f0c2712229277e5f487b317ad22f62bc88bc93bb456412e94fc93af00348dc490da12224347a5477b8ef63ccc235904a8ba3)) (q (ReplayFast.packedGroup 6 0x5bc60c831115e210cc4b89243028a4be4194443382ba25c4219443b88ba03aa219c15d02de306408f831115e216645778433095241a2219c11f02ba0e140ae816f06222bbc2548c18862305740b78c19023e42ac1888c29095e0204126836713490c4608f815d215605bc60c8599062209040a2924314b60b92188c15d02de306408f859921560c4483482791cde12bc0378a91077257e408189968623047c0ae90ab06220e160408367a42a55f2188c15d02de12b460c416f823e05740b7831121560cd4590431182de047c121815d28a60b920b7c15d12e2047c121815d05ca05bc188910304964be4126814524860034298856d06520b0421c842f122a2c42194c59920a241dc23c8f3e8623047c12182e502de057418882c10b323e8421c82e11f46176c5868afd065210bc5844311823e090c172816f02ba0b045838dbb08722c443db842f16290b96040824d1f3905be256811f048605740b787752206092c126800d123214c42b682c1087210bc1f1905f054712ac639416f823e090c9218e4502de057416084ab05450b86852895e8547316c21c842f18e61edc642411f82ba25c40ae896f02d20b0491c8081049a057417082e5177a2b341518755023d0b960ae816905c20b943d98ac285cb05740b482c124720b841c2875901020934172811f823e10ec14c80191f3a02049be906d13fa0bbc79d8cc51daa0a4414b900720d60aa4a0e85e911f5047e10e8f9d0622197408f95210d462e1a08fd37d117e5514a9b86510e22047c16b906b11ae0d4c21943119f3a41b44fe82ef1e764c94662835322f90b9610e923905820354040824d1f3a0e14188867720da29341724311810209347ce83672b620c4483643858f662e7a170d239010209347ce937d17722b2c5db8b9b05c21d4c4d5821b100622742438b8b070a2ec434d9333042e0ab480388fb052641aa1c2c38505de3b92151cbbd043a0a8c5df43118eb202049f08675062222fc0a3935685cb199c17282ef17221e943b843678eb20874040824d1f3a0d9c21e906d276e19d483588bf2a42290a21ec66705ca0bbc5c8925f17690d9e5c78bc10292549a170cbb7170221fc5dd906d0bb24edc835416990d605760ae82e102d22644ab8416985c205a436492f902ba1a7c1b386152b8e1a4421e937520d239b47ce85a1259635b221ec16906ce571c34882e102ba1c1c30a86c925f241a47368f9d0aae48e414c89e11fb20a94803829314310d9e170815d148a05a48df881f02ba0d9c21e892f0e0d10f61b382e102ba12da1b3c2e102d21b240ae836708770b0497c8f9d0e2241ac14b81031da90d9e160836720d610e451a4383a37e207c365865f0d1a1b5ca4a828506a10b860ae866d02ba26b40ae82e10b4a0612170c15d02d21b2421d865d05c210f45658acd15862b441c18801100a22244488a48887b0cbc2558b9a88771d7c50b42e182d21b2432e815d05c2179c56542e182d21b240ae84ab05c10d9e36481cb27d90b8632e8bb717362eec2ec821b0de61c84ac9416982ba0d9c522843b06ce4df417085a70b5e16b40a2815d0e0e1a44a8a87350d76242c9be894d0c1219741978169173a2e842ec843c8e6b057421d870706ce0b842d788e912a624bc25b47079226283a25bc4b70c132b2c9118ac2896f0cbc5ce8b9b174217644914169976e2eec2ec8fc102d20b7481d9481198a296221dc36705c216bc2d6814502ba28747ce843b0d761d7c83689fd05de0d941b68f3b06a6074c8be443b9f3a4df421d86b5096e1c444a644b79f3a4df425b906b073a0a5c1498ed5200e024c282c2a92a6910ee9be88e912a614121b3c2e102ba0d9c21d8b81157e4dd4252860916fd10ee39a843b15860c6456083790e0d10ee489832f06f210ec4b047358b5e164447489530e6a2b0c18c8ac1125e28ecac681848e6b244c197860912c11c1e21d818486cf05741b3866d970212ac55f436782ba0d9c25588bb1585179e5668ac314ae2b421b3c3670d6a197417085a70b5e16b42c8815d159625a45db8b9b0436553c40187e70bce2eec337818502620bcc1619159171635ec5c983770e0d179e10d85d90de61c8493343678e6a254c17085a70b5e16b42c8815d06ce24145658acd158629945688a5507690d9e39a895305c2169c2d785ad0b2205741b38b8112aa2e0c5bd84a521c62dfc402868f11220ed45258b8486cf05741b3875f14aa1b1a1b3c2e10b5e0574255859117362edc5dd821b2a9e1764400926711121c84336836685c326440ae9571135a05760ae82e10d924be44d28279064e46fc40f8691125e48e4ae38a4e85c3057417085e713460c9e508832715ca0c84571432786720c9c60249a38d2205740a282e10bce11ec11d85a70b5e16b49be82c12422297c4a988e9125e11ec51e92388bcf169c2d785ad028a4df4abe8f9d0476268caeb91d1292a018415682a5200e0a4c148906b1daa28b40e194052a5e179c45049a3847605143488a5d24221aec9be83b5073a253425b42e1934626dc4d185a70b5e16b40a2815d26fa55f411d82532bae4744a4a8ac9055a0aac00b8a5120da3e749be82c105c222843af84cf13fa2b4c5e78bc517862f2c10e93c12a9d0b865ee8bfb0eb60b824d1c15d13222b5223dc9a308f52b6e328868095ab16bc0a2957d14ba1a44a8a85a70b5a) (ReplayFast.packedGroup 6 0x50bc347868d023e063c112818d02a612da0c7c127004650bc346881f0d920ad491c947b031d049e23d8445023e07ec15c806b031646cc09390ef11de0944921835b1d5a2dc45ba8a7916d22dbc5b38221063e19ac7d3435b823e062c921806b057207ec8d988ef04a243bc23d802304be48e4117829912ce39b48348f9d1fb241ac2a8802f0af2013c3ca4127823e062c921923906b601ac31c83690c0e047c15c82b308f6008c0fd806b1d5a25ac27c825d024d13e627c959089af08bc4b3435b823e062c921863924720a94035811f28e248741ad836996e248a45b5435b8c0e11ec08f81fb00d6062c26b82ed06b60da448d86e10dba47bc8de825108f9135e21b912d08f601ac26b852b2b2230dc27c89c28a57259c7698ba51756128c5d344d7886e44b423d8023023e01ac8d984d7077113e691484a9173d135e26b8c372b29135e24588f1116d11f686a8fbd052e3bfa23dc11f0316074c122c4452c7508260ab8ddf2bba099206ec2911ffd008e31b8023085e0b02011c11f03160374885839123aa082412285a70b5a10e423d880b08fa15142a480230df511f606e910b023e10e412285ad031608248ea839108f653ec03b95d70c6e075c91c816f12a61a04b05959688f704e415a86b081bb442c08f824529f601dcaeb82090c6e164403585ad08f648e40b7873912a61a0406e866f233111ee00c896d12d217ec49644338e2613da1c8c10322150b865d3849d17490826885811f057201dc0fd818b048a53ec12f823d0b4e16b491c82a904121a9c143828311da0d92104c2450b4e16b491c82a9047a063a0fdc1fb04120632144c23d008a024c144864108e1091608f818b241e164415c806b0c6e0b34b0e9239058201dc8ea815502ae575c12282b30afa040c4c58b7116ea2dac5b48b6f04460c9490d4245823e18dc16091d502ae0554115807726fa062c2c882b900d613e4217843905c244b412889c3175230dc5d38b95048a2e8a15cc1f924a509e68d990ef044a06342958887292903562d285a080d7035408f806b00ee47540aa915480d7047c0c582c10c66490c91c80d504f2097403582c1055a4df408f8639024f055411d818b0b42049c34d913d05da289c2b8914126ed09e606a806b13b9035608f818b04f201ae9be811f031646cc907806b08f6160c06a429b935e26fc5e2418f86c60db414289d281bb2b6c4a9406b80d6047c2c191b326fa03564e0910a80d7047c91c80d502a603741d8806a81ab047c0c5920f056a11f415c85af058248e406a85ad0b2246cc21c85cd1cbe063c081842f053640341c8912d086605bc3f489530cde46ec1b243919d56099c13985f31c490a6e4d3842f07220fc45f58be317ae09145f4418f8316483c2d792390b5a0b0406a82b50b4e10e42e691d508fa059414d84d702de1cc40c744d7831648e416080d5045647540c7875f06da0d9409c8358831f05440ab818f031511f691c818b02aa4a5490e91d5031a1cf434a82c103f216ac15984d7050a384215cc11f0572055c31b89a90316483c16082e102ca08bc14d42e188720b8214dc1031cbe03944d3829b0722156c14b8f7728b6391215cc11f23aa442a0c7d5d7241e0ad49be8e5f0ee60ae423e82a914a2251c0c78e851c8d0a1e14382b284f3490c13c4385870a3ccc23b90548bd348a45eb447b88f655f22f3c1d906e11736a0e950d0565168e30880e10565168649083b88b030acc91c451580de2a7225bc3b9085a0eba243c3fb0189097e152825e84db0bb439f869c831f09b40c784731f0911f61338273052e389221ec5550ab641d2219d239137a0b021c2c47308ea3d0a1b8c10327010d9e7a08f25052a3a5a194c7e90b9217341ce4313880a4fc2188c1d708a90b96a478c48827b074c0228963027a03d607a80ff062505be160816f24710a8e0378219238105be07b82b282d3040c160415da31a44746b0411f82ba047c0b489c702de0a8c31b8a46854705740b489c702de0b94736811f088a18545ba8b6716e22af4a6782a320d214a42ab87bf221a16743419430854716441d8837124362da46ef8b6e82df0574a79816982ba0a8c188816912e2291a0b4c2a302d2047c0ae8acf15961d542228a63044210dc2168515158a05bc56342a382ba25c40b4811f02ba10dc21682a30952057408f844502d210dc21682a3065218dc5778a69161a2c4c05580d106ce092c97c89171db90d9e2228a69161a02ac1218fa10d524a8c581432994c62b2c3cd8ac701564d2c2fa880521c62b0a151c445163e29ac5888b1501564d2c2fa880521c62c1a0b4c15d12e205a20b7c0ab236105a60b4811f088a0b9421b863320d60a5c76a93a720cd05a60ae8971095a047c0ae8c1902d2090c0b791030496093400685310ada10dc21683e31da60a8a0b7c11f088a05740b743118c6e047a0b7ce45095647ea08fc15d023e271c0b7824129e60b920b7c15d023e271c0b78abd15c22b7c2cc831101020d9c834416f82ba047c4e3816f06521f2c4d28b72865305bc0ae811f138e0c444d28b7516ce2dc41948b6f06e2501c5b48863227a2114224866b026211f2194c21d0ea6540a0b7c15d023e271c0b783850623057408f94f28537397c08189a707e20e420b7c59116ea2d9c5b8821d095e020414d92150b023f6482b83712436168a08fc15d023e))) (q (q (ReplayFast.packedGroup 6 0x91e0bc865a821f043c12340b7816e48e2144c383045610bc2788289077214bc29d8589032113c634c842f004a08ac0c384f10f4214fc43544f1870608ac0c380250cc2054c94b9615085e0ee443590b70c7a14ec48d891d04c203aa1c1c0250cf610bc11584f122e243bc144853b01f2477411783828cf7062c278c0250cf613c234cc0250cf705e411580f70cb706fc10744f1845649c21edc77b2c450c361868699254d026e04d82b286ab157494092d2804b4df4012418d831a0cb635f80f922b50096083802483570f6c2104025804a008a0c8c6c91abe19ea012c107087200942178443020603dc11581ab025605e410788ff028a11144fb8317065a1afc0c8432d828a0c5c2228923032106ae91c8299003205140c3804b02aa20bc1a386bf124246dc9ad899d084d009621784390886009407b822b02f2083c8c483b9088a06ac487888b075e1134a268362835708ac0bc820f11fe48e4115817923124f540958445035653ec8aa816f06a21ce4a68890906d906ae91c820f11b20ee418b834703564b1413188f5022a286c3b58709032106ae32d82fd089a42dc0b7419183220d8c0d58355137613c445b88d101ba0cb2012c22b085e23641dc843908860c5c222935b030e4a5c8db8859246205440a9853b0a7e243c2c2891d0206012c013816f013e009427888b71c9a0b844e848d9a486093429788588d6305e4358432d865a2fa2267c8d9099d1c36386876a924b021c1e44923888a0b3497941eda09e07b479e492185060d8a48cc09d07c50cb65968beb0eb23d8218dc32d06362f4207cc52f01f11ac602586b08ab30ab44934553ac4a154c8508559213d154e2a885532145245e1338fe68e5b131c4dd469d8d3a0fbc84245ed8e6e1cb42f6490b92163b1248acc17117630a2489cc7313ce319a06ec9f501ba22ba488d01d12ee262480e490b9f8a099c7fb44f59f8e3db4171903e82db13d40b648f789ea23dc10c8a98920b2dec9148b8088cb0a9c1ac420b8416536423248f789ea05b458143df86f228841f083df060a0a1a478cbd517b248d45ed48ef89960f82476ce3d07e23882443c0371c411cfe1f58f56899f39ec73a83ef1c55056e6ef815a82db08840b640c1856a009c44380c085ab0b5426745fb818e01142fd45c18b821cfa470c44129a515f65f48be3150215f45f648df8dda0c043e8460f89f613fc2808c7a83eb1c7c36b860e825304a40fa81889003119c78941e79002305205ec0bd03ce449a468cc0d1176307a3b9c773183122c615988d11109221e37b8128850f036414345c987f23ee2158c5c90561133604e84cc8fc70d543f1487f8e7a25423fbc0450fed141628282ec90d758fc42c44918922083a42cd1b707724d6c4a4445daaae1174231819705560482158c2b129d10af615782bc871f1ecc6058c27184a0e3c603485580f622c234bc72f0d2d20061108a8c8fe308845374289851206323b9cb3d067a2aca32cd18524620aca050c19d014115fe254849f18d5123e9b281da88ab30246098c05071e3042092c125004d0b561bb82d482bf1154aa6815e862b15fc990425b8e4240120acc7530c41050e12d83468283462432c8943028503d6a8080f5091d046e3b9814102b2046c18a47cb873235823dbc8bb16f5037e06d80de8f4b1ac40c3479b90aa0d1a3c1d03507da3b3a3bac4ab15cd1dce00688588ed315e43ca444d889a44f41a347418342134a309cfb31cfa09a47f5432788ba184c19346978e6e1cf43a086968e7f1cfc2a6469d87da0fc4861429b85361a722fdc1c711c1178e2fd85e28e6b2f5c383c8bb17d112de0278579096d1c0e54380a916691bee54e80a716a51aa691c862b05651a765b58b7506622d9a05fc0970fe102e605f80b90c811a5688291748647488c19146839c7611e47454675924a3a72336c1d52549192e4888f3c8c13100c9d345fba2ce0e5a2f9d04f1dae0fc483845cd885a44b22d5c6e306c515f63aa949a8a8b41c44e7904e8a5755d482944f9aa8212ac2548b1089af025406244b7a3b21672247d3db2a0111ee8df865f04f10c3e187827887071e0cae643278ca6117215cc64b248109e6193870726e9010e387804284db18cc0b442518882031ca1a85f083f71da4222947883970d641b2411f8c6604d2011ca33004503564f581de8163554476c4077891e2472035c103274d008e011806b00ee46fc3648711238a1b249f6942911be072a03bc11f03f602c403b91d502aa01ac12887030e16055c22280230872222c06a425180d602c40c7c44505bd02c605882c081ab42dc13640b18c6601ae06a82c1023e07ec035802301aa02c487782b9236623bc0c5924303a609448df86c904f2207c09c8225247205bcad7835911ee0a1c0c7836484a3094411789672ae1063e6af86710d1a274a058c0230162207c364811f0572063c8ea92392b5e0d8c1b6875f0ce20e0a0c7c0d5058102c606a806b023e0b048ea815502ae063c5b88b7516e62dac5b48b6f064a128c058418f823e035416091d502ae062c921806b031e040c4c5418fa4720a6400c811f01aa0b048ea815702aa062c921806b031e094426b426d84da0ee21adc93f05d90a264c683b8831f0ae40c58289012608ac4ad412786c60db4142871e81ab10b4093818f0046207c08f82b901aa16020c7c1270046) (ReplayFast.packedGroup 6 0x14a43de9113112640d40418ecf012a155c1558d851b0e360c2c693c301ce41142dc827f000a022c04484f10726039410c84711e62059c3da40e7812a1722041c2571f2e030473482770aae48e41529001055a0a646c28d871b0620bc14885350f7a1f143df911310264434275827f208a148c2ce8615010620dc81990f7060a23ea060d239054a400415582991b0a0d5407480c101ce3b3a060c05d047600fc42e80fb0c8a05ec0c186730182049410740e986aa48e415290010532408c07480e71d9e052c0f9d02324720aac12b8f971b0a0ba40f98f3086ab1e8482241f390ba03ec9f585608297408c2c8903d0d9252ca073c2571f2e00d407340e984ae3e5c01f80411d9e3cc4174889e81cf095c7cb855721fa01c43ea8813072e40c2041c5290f7a446413b802f0aae08c41c4857700a24f5c99c884728164e0c07480e70ea617e434284a70296020c44a8875231a16d403887bb0da20d52041c84d03e6020c24443418aae09dc1a08528908f155c13b805109e120de2f883e9231640c2400c6910d891e2e3c582571f2e200482284eb0faa204c8f190308f174de412b8f971002411401780e504ae3e5c14b882f01661e2c889923909d70a6415284ea905f021c042903510ee4002400c58304ae3e5c6c2862f11a61594400882f04e6408c2df8837087227da41bc23b05760ab4479482f84ae3e5c0ee90309003095c7cb8291042e4002275d0fd2001101e27584070e2a11142f847cb826a410212bd28b04ae05148214257a08a092c7678071233639a42a890312472226414c880d222643fc87e825720020dec7e846738ce6275a3d2c3e907d645ac04a90348f43041c6f2478d872e2264443474d87ca007436a4745882a0ee23a1cc092536304a32bc34b0cad1cfea66843a8e63013c13484f08caf25c458c80808a7314e429892fb0cad1ab67b6873f1e951a8615a867e822f045c46b4621806a4e7c29a42b1a65e0ac417646118082062203bc077041d112e7628f7f121510465ee8c47015a2d221dec0250696288c1a242df9bca18cc16f8de5004a15ac2b2870b077a0ffc511834a87ff00941a243bd9bca0cce0838022813708040cf809a864f05dc35042a3854611d440042a39f5211ac78842058f924d4c995415d856a1ae44e2887306c903be0778b35040a057455886150513009416040ef82ba2ac40128a6d04420a24254849d16722cc423f8157234e0e6459780d101de2cec3a79555078e1c842fc8861166e2224813865d0de903be34780ef12621d7c27393f305d905760ae8332845b086c2538685067a4f920aec441166e110c536842b165e0344595875b02b908162208b3682bb0dcc59141598bf2211a077c73d01de2cdc2208b3502b22ce4ae383170f4905660778b37088220ba077c2a3004a1cc41028b35086a031c596822d23e6185420887530c222cbc536873d02b20c9c26e83ff2642055c8de8b3307320ec41de815d01de1e349ad85d31a7a4ddc34e89c30d4a421a077c2a3004a29b4077821f165505661518205166a10d4596861508221d4c3088b2f004a29b439e8b3b02b2175c990839902b903be1518205166a10d45968611165e0094536861501a217dc39e883701de2cec3c9832710621f2c990432788222cc424f82a30c222cbc3a2873123e610d411684dd07fe2cb459983bd089642bc19382af0e85056630a84110bee2cec33282050c422cd4447843502b2175c59646218c2a1044598849f0ea61a1444e87a10d59081630a820508210a8e55883330546110c53642a395620ccc2158b2f0c421d3459b82a316451d3655884410665188655883330882104659b8859166e2ce4398873d0c42009453686cb062e2cac3ad821f072a201c40287971072224420888bb166910460128a6d0bee10ac21a8b2f165a034420890e72319188659b8b3912622ac4199844329a229b42158b2f01a21d3459d8621086a2cb23a6c4bd0ce219fa310c5f70e9a175c31088950f2e4bb4591485990b22ac4199886b08562cba435cab116460ccc2218a6d00de1644ae58b2a90b316440128a6d10b210ac59783b700460c5ca308b2a90b3009453685910bee1cf459a822120de127459883b126410cce1998b34905f081459a482b8eb249944f346118c0a18442158b35229629b4012833315610816595820516450cce5918b2906661e9645d8b2a8f431664591477b8b863f323b5c5bf11e51d267cc897b1da1141699785048e77263c5ca8ac5065e2df215cc39d05710c3e18789708d773a5475082931d251a6634c8c4704362c3234cc223139919ee614832f1639196e6238b0d065e307a2cfd04f20c6119c83345898242591229fc2ed06021cea29ac03521d913c601793a886f70a9497b42e585ca17741bd435d86060d742ac441f899e09dc75543b58b0a107a1bdc5db18c10a269118b2a84572f3445d8bc483971a3c6a4418d8a6a569446340b7804a11145d9404b90de167a012d37d004a02dc025407d839648e2025c07d009611141158289031a05549ec802286b348dc41586bb1419012e21c807d0046110c01280f72472012c33081bf02f20dea025c07d00460a241158025028a075c0259615085e48e494c85a70b5a1ae41da836509de0d644ce86ec876b0a6400c84e5076a565c15487a487070b843a44289820e0a220a1c1432471)) (q (ReplayFast.packedGroup 6 0x16fc011402f9bca10e40818ea3020e38fc78d8f71005e01cc16f80e7052250747944073862e01b47b88f6b03161b24355817115c100be2ab807301ce0ddc7a9802f0522085c79440e7860e3ca407f80e71d4503fe3198f73041238fc7a886150db5039e073824b1e35039e3198f73060e3ca42dc8f510ab6039c1048e3f0c2a0a4c411853d07d20fc43df86371d4644347b893cf01fe01ca183c6331ee6082471f86150c6e3dc41838f1b00e657e47a9848706810c1e7a882091c7e18dc7b886331ee6156c01880e70c2a0dec79189e10a4a0a641f888f91d4503fe7a980ff262d039e07382091c7e09dc1388f1b1e4618cc7b982091c7e18541bd8f511e521b6c1258ea281ff039c22280c704120aac68e81c31c7e0c1c24380fe860f09dc30a83411ea643dc1838b6681ff18cc7b940e78c6e3dc2057d2390c6e02bc1a69131055634740738362815f347407f8f730aca4f1415683c1015d03fe91c8d1d054a0aac0578f2909123a8c160802501fe0c941a286c106b90f062c1823b0b621b9c1e0448981460edca0487d510263d442ad83f10f1902be1528f2905560ab48988583053212240578ea281cf07347b740af810a0edc71f802b0032347407381451ee63c6c14994090faa18dc3c78363058206bc07280ae891334740e18362805f09dc028802f09e243b42a79339068208643de875325fe579a243c29301d23ca21bbd5f91e524c5c14c82091c7e0ddc7b88291010a14a431987bd222609fc44985b31eb60fe4230c2df0bdd0dde68e83b70c5e19a48d682630782008a104cf51020e08246f28f72841308248cd8f1b052e3a8c1498f29012600fc08392b7018908268cd8f1b076e3dc41bb82751e860ecc1044377820e466c78d81dd11520fa41f58ea306923d6a104c10723363c6c1db8f71113601e403d83771ed607741358f23041223d4160844103ca26a21bbc3f107d63a8c1ab8f5a869300fc26b4259854a0a6487e8f2880e73c8c1a48f51005e09c4a5b87bf221a155c2bc949d00e612b4398407384e215e4027802f296e1ef487f82590f7e44343e287870aae527403990cb0e621d4c419434986ee3c8c2ab802f04e2013c2bc8f512316150c4068815101e0d247a143779e460ddc2308ea308e3040c3048f6e88c3155c01780ab11c90dde30a85db1ee604d47b7430786060c1c7a182dd01050d66a72940d08421cdcb004357812a121a1a4d0ff0f120d22193c11d270d0ba635482c0857f09c489192128563056c23042a3804a0afa091c225056a01ec03c817b039a1f4a052c2a3147d01f603e85af051101f60528059031601ec11280a500b2062481286c9237e081c091836100f9054e15182e905ba3cac2338f2c8247067c0914059833e054c0bd86cd064e01644f7828506bd01661938225014a40940a9817b0d9a0d840cf837700b21adc35e82b106be1ce41bb86b70d7a0ac4376817b04c209941d992392b6e56a403d88b08563025c1584327856a0c9c2a085330ca2253c3b28288864f054c0128225014a409416c87c906ae00740bd86cd033e0ddc02c8289085a038c303890101d50a16153923882a70d84052961302a2054c94b8225204a067c1429545064e0d7c39c826104ca1602193c285044a0294812961302a60ddc130826524720aa4060932f12010a1601282c129a227bc19380a52c2605441129025033e1d9416a835f24720a1449586330ae10c9e052961302a6585494b822506ee0094126824b25f214bc2998dd306c2247416081a713de10dc8c3940e834f009451840d787de45e404392da814b029409c813702f21b3425a9238814b04e409b819f06ee089401282b507260054011832701ae57243489293014a1b2a06bc377033e008c2b08225026e04e41c98025056a037c00a832708e20d8424481a711d2035c1ac41a7834e46643288655014a1b1a244c6c9237e46ec0d34471844a0ddc0cf813702720e4c0eb8093012e1ccc0114393856a13cc367412382460d7a1b7c99313290d5624882ec864b00941a542578e7254620f9c7130d8906ee397830105a9059e3ad836f064a1a1c9b38394829746fc40f8a0681d30a9491c40c1803a00341418884811315acad0951712024eda041c0831fa2095c7cb80c104d209ac0448e688183095c7cb814b0f8a204c81881f32062095c7cb8167208a15740a587c50f1e1e1c1aa80e5020e040c7348ecf01d20a5c0389033018206ec9ce900086ab095c7cb903102ce41141aa88a91d9d0d569d3904083e70fa48f1414b82963b3c08186092081052e0a582571f2e0a5c82281678c661f2a0a5c2571f2e14f48184125807e1ec2074c051278d030676782571f2e40d43c185e081130edc82140838106410c04483b71cd1022691c8d8504760ab404190430b060304073904501123b3c0b480830c6e410a073c62f0aca1dac46940c18046039c7679239054a400412b8f97018200fc0f99045052640c43d28e5281cf48e415290010532095c7cb808b1cd240c4060904521fa01c4ad587d48183020c82181070c5e0b02045c06d00450226041904300e21e2a041c0c1004648e4152900104ae3e5c0418ecf01120a4c13690448113020c12b8f97018239a491c82a520020a6429487bd22264464449808920660d049eb88472816086497a408984ae3e5c0608e6904ee48e415290010532) (q (ReplayFast.packedGroup 6 0x101c70a40cf82423792015c02b1a7237042b18546808f140427d8441085a2fca015c0291c3a15b427d863323f20f04674802b085610bc21185f1008e4f7c1ec80291c3a15b41e08de723f233a41f68dc0808f1ca427e81e303e21c7427d8c6f17f22aa40678c90805700a470e86330ada0f048fc8ce924fa140427e84fb18fa2fcc0158c670be202b49ef8b5c8057140427d8bf309fa31f42b68239080210e40c68aa50342029c5ae402983ee379c01483f71c2900a601581f71bce37040148d39008e33a41f884150a024e746b7829517c507de0148d391b82156c2a3824b19d100ae6ea802b197e07dc88c880d1b820a7489f8ce8853b00a41258d3883ef4e6c334402b805234e428084ff00a20e8440d8827005633a46e08083008e379a015c50109fe01441d09119101a00ac6e0802f8ab64e52014c0291b8200bc67483f103ee375414e828083ef00bc6748dc1005222a413b83b11c3100be6e0802f0f7a040c88d80831bce0fec70a807303ee03aa140c50109fe0a02041c3eb2bd900be01783911c3100be6e080291ada14a41498d6f0206024c689802f05c611bc04188971bf500a665f8107197e00a46e0865319d2157470a83f70a8e379a014ccbf005219a61db8e18805332fc3298ce91b820fc414b81f10e3a13fc72092d31bea09ac13a8d571b420174014802f0c8a0b8c9a780831536460c0ad43a78aee140427f826b00ae43b465683a68ca737043298de70cab00fc07e83568ca7140427e85b707d60f0c88d880d23c519162808c4309f610ac623449780f601e435388ce83c30c5c51c81e1092d18460838317004517f6939961285bb087c3e1415387b602940a982dd117e3cba18fc2b5027205dc18f45c18b8202ba2fdc157044a0c7c308917088b7009c22d88cc8bdf15acb1c45ed85da1b842b045e38bb240122f0d4f3264226a22eac70105d916ae2d587168b8f1aec14a82971e19163e7b48e9d052e3c521b7c5c70b1d02be4ca836f015d099e2f0826704ea3fe22e3c5d504ce09d475f45c18b8e17042ea83f10bc33f241378f828bab3ac41378ea48b8f0f741f8858e8b83099c13a8ebf07e23fe21bcd37d06f107669be81d8822f4df408b4073a6fa01ca2dfd37d11cd16f69be8a6086ab4df41aa45b5a6fa1d9a1c9d37d0725048e9be81228b674df4464413da6fa04f203bd37d00ed02269be808882974df40a542b9a6fa0ae2282d37d0a0914fe9be853e8b634df44524589a6fa16221add37d06b515669be85588b3b4df42e0420ba6fa082a0a0d37d028116569be8a1283834df40e043e5a6fa0f922c3d37d0b2907369be81cc8b034df42e3457ba6fa17b20e1d37d038515e69be89068acb4df44fc4561a6fa28822abd37d0dd1153e9be89ca8a874df44c1453da6fa246a29bd37d125114969be890080cb4df40324523a6fa235a003d37d000d09f69be827c8a3b4df436a4163a6fa058a28ad37d0ca514269be884289e74df42b044f1a6fa1422275d37d09e50e769be839c86eb4df41ba42eda6fa0bb2107d37d041d0ca61568586847b4df411e832889af0ad426b807d0de20db226bc2b50de20d92123c07d06c9057657e806f1729046e9be82850236135c1a3834b048e23fc455411ba6fa03a435c86c102ba1414160800d004a046c1ff44d782fe0d2a1d2c5570ed10e1e109821515fa009454b40bfa6fa02fc4c1431fa6fa089446d42f9835e04bc5148ae680b30b4402c8346858f11cc23a802e853f14545d342338ab60fac8a68892829f09ac2bd8057007a08cc2ad838723c6261c98381dd275a20342ea8293223243fc3dd8869074a4ebc441829f063e0b1c0a787dd05f112b69be89b2894f0b7c1e043d98df62fa215fd37d07b1013e2bc82be8097013c01885550af2012a248c181113512262dc8208890f16f478e447188e2490c7a74471849a520c23b909488c711140128acc88bb10548af444f8a6e03aa05dc0bb0e8e435a1ecc1d922d50f062e1863307f217ba1bcc4bf07ee558c3a641d9820e19ca082c145020907563a9844e823319442fe406b82320fac1f7806b1dcd045e0ea8117270d01ae1f4806b02320fac84c41198ba6046434e8ef2823342f4081938103b242f208bc119022e4f6a1bbd3b10fed032e01880ca86bb4ec42fd4341a76214720ddc73d0375049607e812480c30184a0b40db81b60f620b6c8f70a1605b2183c09d11dd0a1e30582868243111409042238446142c55c80250fe10a8e37587e284b3438c49c421786f211720afd5fd02bd046e008811a8413156c2f140f5a76203d2090c1072582009491c82a900460d141a5869111f604820e7c3ff0045048616f93fc81ff4df44fb40e7844a1f4a057c9171f5d01ce8a484bf0a82592c23181cf024100be0178f731ea203fc78d84711d4622a40578f71076e01cc71f40af805e3dcc07f8f1b1ea211c475188a901ce09dc13a826b1c7e3d0c79180af02e30a8c44d40af9ea202bc0178f730ab611c475183f1072e2034889825881ff092c07f8f231ea2466c71f80af005e3dcc2ad8ea307e20e5c40690ff028a48e49948f7081ff0dec794824b005e3dcc2dc8f51015e156c75183f1052a02148ae94630dde06bc1b640af9ea200f40188f1b233638fa039c26904e63c8c0578f42808f011c0818356805f4a2c6f2810701ce347421c802f12be) (ReplayFast.packedGroup 6 0x308c21b843907a2320c552859d0e3e313c64391210fbe025c40181390fce2c4c19782f28b3b13ec2808c2308d2319c39381e903c607bc38e8c85247a313c5898331072a04e440380970f5a46a22a8c02921e61944a4083f92b1a4772234c03300560fc470943f989fa13fc27d935307f2105421584688a935204880946f06c201f433b4469a68232221fcc50109fa13fc89e8c7887cf072410743a787c61d8c2bc42df8c9e3262127c0052bdd08a60548aa883971c0429240478e1e17c2019cdb10056011c67e82df074e08a41f38423085a36d401982b5075200a40e5814c806706bc01984fd09f631bc63884e518ea17c46de846b0bb236b412784bf1b510f9e114802b008e0e9c67e850109fa078c0f8871d09f631f41fc8aa508d2319c2718ffd1626313c3ef88070f2e0f9c078446987d2117e14e844687f3011c27d82290a0233f40128107162632a41f3c16b1b6108a60158047074e140427e842b086a1104a1a88e11b7a08a463f8c650bae32021d3ccfd0a020f9c215843508860fe41d38b4e87f314041fc8a7308af02ac07743f98a0202b40548a8287cf140427d83e716ba0e9e09983a687cf00a421184331b690b7e01584ff09f60b7c1888b5f0c1e108c2178c6b01522a9a188c50109fe10d4221842b16b2318c0548aa285bf140427e84ff1b6a0b7c21584df18f10b7e27e84ff09f6322430784e309ca10b46358c8f0be257ec645422989be068411481da839700a42358dad0c9e12fc0e58dbd0ad64efc30691f72b6d0b26389802884e718cc38885f0849f57ac89d9398812f140427d843508462d72023c029005609cc1d983911952011c04b824f1a520b7c1488dbd1aba18cc2e2409780520ecc65483910a5211a2023c047062234a2023c7bd2236025c6d48415076632a41c8850109f609dc0238435175d011e01487bd2236025c6d48415074e20f4889939d1aba0a446da82c9281236f42b5804708bd0b26014834d290235dc16582c908ae1c4c1f38dac874f140427e84fb184630842218435151e30740548b4109be36d2139cda500520e9c2b3848d10421f1c1398dbd0b3a18b46d483f90aa11236140854884e715240148637049e34a414b855d0a6a09cc1348d8d1a82160c8ad43a7805236e49cd88210f8e18c46de83a7091a32a2318cdb9273616742b68da88b3b00a42b5881b104e57ac04683e91aba508c6da456d8c660fe42afc77b005115463889392874f36e49cd88210f8e15441888d29006a0a5c1d385351a8209d4a288d8c891b0b7c234c24f1a51025e01485012bd60234a0083e91aba36f46da856b0e1e507a015ccd1012e00ac661923f19c5025e04b8ce28623093c0144097812e335415a8cdf0622213c88d846908ce336a234c02b198600a496f864f26ee122c9fb84c119b2020c0468ce7199615ac200870f0b3a18c49b043118622339404b8cd5005200ac661816519be140427f84fb0962119c34f86ab19b6333c96f864f26ee12340bf93f7277e130c33b8cd919ce083c26e84e107d610746334311812e0ec466a409782ca0c4464d8097109e44649cd8468812f00ac66181650622326c0c08ccf02fa010466f839900520ad427f84fb0962119c34f86ab19b6339496f864f023a278c2b393210a124fdc9df8393012e21fa188ccdf0056330c0148031050220843c493bb08ce093c66d8cc704e609dc667879f19c90636324811308ad00ae668847519bd00a6014802b1b6900a6015818d005100ae01483111b6200ac23b8cfc87b336a42db83ca84730254049823880570f64193802a87b300a418883d88a930edc654446d993a3464682828107d6000a188c02b06221524014846d064e37aa2a4c02908f23432253c34129b90a560398ddc805700ac14a4469876e339214accd100560a540144407912e35da1eccdb108d236b21e0c4fd09fe13ec6358c8f09c2322218ac50109fe52ea0e5c3ef07e236a2015c02b039636f4703831188e600a20e5c0290a0213fc0e583b707620f046d88ca91b4a01441d0881b104e50046d4847708d2581c67e8dad1b6a510c8f783f70a8214cc2a48df1062a0c421e0c1cb076200a41e084731b950f0601b802f101a446401481cb076e0a042398cb4839700a40e5960287230ec46dc41cb839600a428084ff09f636c4352839108ee11a467e8dad1b6a0f046d49401105221442588165247d0f0620a960727ee0fdc50f43918052072c6d28db10d4a13fc27d939b103a2144258847702ca1dbc0838cfd1b6a07048f442df852e14a20e5c1cb0052157c2a3802b0a0213f427d8473031a381c6ee84bf07e20fdc632842b18dd072e014846d08e637aa015c02904da072c015829588e6337a015c029039600ac14a85c308c20a7628084fb088a011c216844118ce02ac55242958c6600a40e5855f0a8e00ac2f887151bc100ae2af85d307f210dc2008439086a108c01585471bc1072e136850109fe334416f81cb076e0ec46548da500a20e8440d8827052a0fa41fc95eb1b510a56316941d225208e66ae808d1b51072e6d880291b721a940e581f7888637920e5cde50a0213ec2228439085e17c430781cb190906362398dfe82431ca427e81e303e21c7427d943527be32448e78aa880571ca428081e303e21c7427d8aa5239e320a014c0291c3a00ac2538de6805700ac67480291c3a))))) (q (q (q (ReplayFast.packedGroup 6 0xac9f3846f0ab6151c6ec40978052193c0cb81b509c210041fb83e9008e00cc01587230a0207a40f1871d09f6108c21c8097190e2a9489080a71ca607c423a877f1a6107c606d80330056341468c855b0a8d06d60cb8047086600a20cbc0470056065c22281b5085a140427d8b5d18ce02a455241b5886e065e0cb8423032e06d4023802b0a0213ec5ae80a708722a920cbc50109f6065c63384fb036a065c0158047085e1bea0cbc029032e1dec23441b5836a0094217804701b6140427d8b5d162604bc68841ef8e062fa20dac04700561ca428084fb17e62fec5ee8703150e2fa41e684090ba656b2023c1b50846011a0d8c0db0066345423a8e02808f06d406d872909fa078c0f8871d09fe13ec0238dd3029a11a46378c6b034216f454e864521ea201c4028797112210b41d48c71262a188a0a6c2730051011e0da8029008e1c3c0f74047805205340da842d035e00cc01580290cba1ca439184ff09f61394101804718d631c463a83a9049e378c0d885550a8d093e0158033006e140427f855b005e17642a3880d28c6093c6e2420389ca06d421684fb097e325c18841b581b600cc015850109fa13ec63e81b50406319c1f882c9097e139414e93e71a310a76015829d00510b26101850109f613f463e81a101b600ac49e845e8407036c0da83f71a2200cc23a8dfe836b13f427d850118fa068401493df036a138c2698e05081106d627d850101b600cc0158c6707da046668284751bb9036e019802b0052036c08c81b507d20fb41f881971bc61c3c1ac41ef885a17c20dac1ef0232036c09580290cba1c8c0f481e30e3a13ec175820305be0bcc21482c906aa1bd445988b50f5a20240da90f516910d560f4871d09f62d9455789e918b90b2627182c885e7080c01482eb01b60b2427d81190a0207bc27182f316b90b7e101802905d607bc06d84e105930b7c204420380520bac32791dd03de046406d850109f6319c164835524d207fc101864f23ba1cf420d84988407080428084fb18ce00a4210848b0e12080a1aac11909f604ac014865d0e4607a40f1871d18ea0e9c01482eb0c9e0b2408c84fb0a02319c8ee81ef01b64a2439c83ab06aa10821d5c02905d6193c8ee81190a0213ec1d48c6685930464164835983ae13da1aac207083a56dc33b42eb83de046406d812b00520bac1aa83ab06b21bfc26c81ff09f6140463383a909290d6609580db023207bc1aa84fb0756140463382eb09ee0ea41ac43ab89f600a432e872303d2078c38e94210e8231d41d3d29f16a50d5606d81ef00520d54a1084d1081219349f6435583de138c04b82f383de138408c812b00521974391850103d2078c38e84fb036a1eb445986f50846321a175c0290cba1c8c0f481e30e3a13fc27d8c6b05e60f0427182ea85e713ec27f80290cba1c8c0f481e30e3a50843a08c8f05d74a7c5af41ef89fa13ec08c850118fa036c211842d008e31ba0ccc841031904660d38118832f00cc01583ed1bc1046621a80db0a0213f42158441008e04646324047806600ac01483ed07e2378c0238de0823348fc09f81991805036e06d82f300521d8c08c91f3027d046601482f301b61d8c9a640db83de13ec06d850109fa31f4179856d08d2319c1e98a2b074e00ac1d68439154a04643538b5d014e2fca08cc50101b613ec179856d08d2319c0f783a70756046461c84fd18fa0f44515812b00522c4c0cb871f1846321c62780290cba1c8ca2a41ef89f6036c2808119187213f463e82f30ada11a463383d107a628ac1d3812b00520bac327811d099607bc58981970d1e1fa4a7a8041077107be99086970ace0ee40be84ea832f13ec2808c85005219740f1871d0d26548208cc2f30ada11a41d38ddf05e615b423483a701b604640cb84fb0a02319c21b81ef055a0ed20f7c50109f6036c27e8c7d05e615b42348029074e04640cb913d0b1a132c264915918461c9c0f181ef0e3a1494642923d162605fc030850881b70bcc2b68469074e00a427e84fb082a036c1aa9377268230ea1aac3a709f60f346ef8c3481b7105420c841705e615b423483a7025600a427d83f926ee132426580db07ae0f3450a845106aa1a3c1ce94f500821d12228c4fb142a0e9c014932109e61a5c2b3874486ab13ec63980290cba078c38e835516190fe620a82f30ada11a41d3812b05d700a432e84fd03c61c7427d849322ee1254395873703fe135464982eb16350e9e27e84ff09f6183c63583cd19110bce179842b05e600a49fc83f7006600ac27e84ff09f60fe46358c8907e20f5c2168451074d0fe6179841500524fe41fc435589f25482179c12b00524fe41aa82f307f345dc8d5435587ee0bccb23872d09be146428b83f92c96558c1aa44df80520fdc019802b0a0213ec63383f106221c3c14ec5c3053a17ba1fcc02907ee00cc015865d0e4614040f481e30e3a137c26e88e106220fc45a7929f18d10c461d3803285e700ac28084fd09fe31e430784df06210466019802b005213fc27d90f305e60fdc9fc94890ff2003408c841508564d0463583f1074f37dc2338e0682330f8c298811885e700a487994810a92003432883f923ba1a6c2a882f3086a0e9a179c02921e652042a4800d07f219448ee93770aa20ac42e4846902c24824161823f02561974391850103d2078c38e84fb18ce) (ReplayFast.packedGroup 6 0xa6c19084d7178500b64bf8775183d00ae5e38ad917d22f5c255832f0f6500a65eb831917a5009e3a380bb1ec9000e15a866f0ce218040e587010ce219bc3b282b50c020bb43468633000617441fd84450692008a001c437012645ac0114001804e0004001802b0052011c6f54029800600ac0148dff0806078c0218e070e1e58da000c001000632d2000c00300020ecc6e540279b62000e001847500023694001802b0052140427e83b3072232a4235802d02d636b401385310ad615bc6de8d2904ee00cc3de87c522361e1c08c807508ba00141ec403380a235b46ae82e3080d009e00183b3195211ac6d68391005600cc08c80271b5210548c084bf1b6901461498528806700a4001846b1b5a193c0b584ff09f600cc41440278232009c0a68dbc804f009c014800308d636b4327816b0a0213f427f84fb0b6e0f2c002874b0f0a00ce42884b10d3e19e2013c02b04ee229c6944003800633f4001802b00a2071c013801d21d200aa013c02b038e01cc01581c7008a009415a92a50066009c08e808c806700cc014808d0c9e0eb48ee4051800600cc0158051056a020c03b81bd000e1a9a03bc00300a200940158083254a01dc6da408d805601146d6811910521ddc0c691011aed020e0158029011e0244455850921e64b7c11c8dad033235da028c05100e700ac022937f262203d46d68d7703320462028c1d3005500ce0008da48007000c019802b023a01cc02881c721d101de201802a80e700ac15a811d008a0004047802700c6373c201810080a300ac02881ff06ed014601580290c9e477402280770a12074c0af40338056040c001802b006632740288435010634640218072810710d4128405180a2379468c4051800600ac28084fb00a2029c201807307d6319a028c0011a0213fc27d841508460ea468283eb18d5010e4cd914f010500ce00083b31a01000e00184671a11000e0158467006637ba000c39900020ee40008097073200a428084ff00a2010c6f98d150c9e47746ef8003062a0e841cf8d51009a15cc1324003800200ac021805101fa345404b8df300060d04a6e8e0e80874e6c0288097005603f400180431a120d043f28dee80874e6c0468003808600ac1f4840307f6000a046c02b01fa0144065802b007e00a49b9808d19d9032e014864f005603f4021939b223221e42bb80cb00a2045c06d81d90c76344403993ef036200ac70981011a31045e35582752391036e028802b1b3a129c67c40cb80a200ac01f80430002025c6f58e031a1a03f49cd824b223234c440691e307d202361a0937e80a3010c0008097005601446f58e032736206c4138dff0806078c0d8808d1c0e04946b2405188ea010e000802b1b724e6c40d8827047236d4021854b1951010e0158db1000236e49cd881b104e046404b8dad047236d40808cfd10421e2401480510e9609dca3a8d288003010c0008119104a206406d40018056010c1fd840307d20004001cde11036209c28084fd000614841e140018056010c1fd83e90a0213f427f828107420e7c00280010a3e0e5c406911b078a0edc6574043822e032c1db8043197600ac0818dbd0502206c4138e0700564fd40908de3011a35ac862804508ea3462090c0292c8a384a021c0cb0056028c014862f0abe010c2bd9397032e048406341978052140427e84fb004a10bc2218c7d16264a240d441178196025c6fb862f0abe065a065c3b7019501ce0158d0500e63442065c0290ace025c01580cb1b5a32a432782811036209c6da80731b5202346ae823d0cf10406a6e80250cd9032e04b81b103d206c42ad85d3012e0e640158029019608ec0808deb1bb237bc23a809525a25944684866d073a0114012844311962c62080c0cb0b0608ec01485670056193c0f1854d08ea0404039832708d90406014864f047600ac6f08d11012a172c02291dd26ee06d422d84cb02020192065c28110421e240158029022e078c065807303e1032e14088210f1200a46a3879f0196364a08bc097005637ac6f78475022e34220f8cd4d0f3e032c6ce41e9805632c465c8073195d078e01582951bfd06d602280c48363140427f855b07d6020c001911b07422034a4f41978056040c0518df7080a0c4c31981210be1046601583e9080a0fec6de95ed1b51025e08c80971b61046604b802b08d633f408c818d1b6a54946bb4119907e206404b80dba73612346dc409788ce00ac023c46f1a1a37fc019c403022d00ae01980db032e00a40158097008e146408c80db0066342423a8dea832f065c2378d0c832f119c019411987ee12fcb258588812f37fc06d80a7006500ae06d80330056025c053c4751a21025e6ff802b81b600cc04b80a71a1a3774015846f1bd500ae015803307da57ac88d880d008e136c26e85170982065c70186370231065e06d8d0d006615542b44119805600cc1f695eb2236203401b80290ace0ae4aae802f1c0d029e023809709ba136c28b80db006600ac014811907da57ac88d880d25ca11d423381b11a12159c31b84c1057255740f84097808e00ac019850109fa025c053811907da10ac632411981b6046401940a7808e140427e842509d22d6a04bc047005206bc3898fec808f13f427d8047012e2d842808c7d0056108c217822918dd025e0cb81b508020fdc0f88097032e06d420083f70066)) (q (ReplayFast.packedGroup 6 0x3cd202fc08707e200dc2ad802f28c6203440a911b0f220f24a009413032a103c02f4117876e008a087cf0f052e043c7a0401fa2ea007c87e410f8522033c79240f987663cd4799919b1e823c7479f8f0f029e0fc407c8e9681f703a479240f98bce3cf2061c29924710246123836c806300dc018803d1c4500864b88021056a024413e869104f1024618b89710016200413c4021862e0ccc160400180022d1c0108b5301861eca010c44101f1000607c800116a20084251809081f300045a88021093e2d54061802100022d44342869f164a24cc35988a310122d1c06183950f3203e453840c380422c9419a8b3e800300840008b53168e030c3518ab6800311045a3810f0186294c0108757156e0cf41c088051122201c41c8a7108562d3c0688481128225145aa80fb0bf2463494394611ac20b742db85930b2e0e649c180871bbe206c40c8b45104e21b49d58000821f00842228b55004a2adc34f811708862d4ca038863113a2c9408781d4822f009455b8021112a219ca03844316a503e60128ab680432d1c08b80f9156e00843d983391649045e010952b01f32d5c08b8b5500422d1c07c876d16a1045e08b842d169d045e2228a7101a200845a3875d16ae2c941b98ab701862d4408b849d0f65045e18b83212b8e1a445a2402196a611045ab8b5300422adc5a38b250672110c538806f085603ee5388b550eb60fd45a74021968e045c22080fb16a22d543ad802514e2087c59285f902422d14190954f00420fd44018271277104861a188dd076e289208cc7212599043e5ab833f0c2a24cc39285f90d662d3c257842b16a5030e5a380c316ae1a3c07d95c708820c5c45d8b5281872d1c0878757004a29c410f8381100e219c0618b5309524d22061c4410186043e19d8b248187043c8fe806d004a29c4061811788562d3a087c42b004a29c45aa8317072a20144488b4f13ce2c9207dcb5501f3055c0128a7108fe0e6407c91a7169d03e63ad8d61051a20ea061c21f01a20fd48d2834f0e361e4c5ab8831259e11fa048c44116a5023e2bf8c6d093a31ca03fc041027a03ec68993eb011e13ca033c453278501160328a2f0a49000e31b8045077218cc3b2809100ce10dc22280c7035e092c9fa887b007e0afc8b5834900fe1f5c36491bf02961694047816509ae0c7c00193cd05aa503c1ed8a4110923c5c0a98f89021d024621b80450c4e207c15f83b880cf10dc0fd40638eae0b72022c445086e018c022842d00ce4e8c9ed80c30c7a023c04883752b8d019e216843700c601140e381bd0202571c033820702f216d2033c44506b9018e21b844527ea0ecc122842d00c618f40f2800304c20ebcb0a95c70eca03e422084370c560bb41a2913d137221f4312836480c710dc222806700c6070c9d140fd8c560bb207cc57907f6117207acf1508f23f0a071c6ef056d011e37284d508b21be2014c65126ca03d497980f90052001c1609239088200a4388865126ca03d497980f9000e02ec1b182d128e2011c33c860700ca1a6c184865700f62212023c65126ca03d497980f90052001c0118301022e0192003c1070772042407b842f000e12141074029847e1c4c384871101ea14e432893650e024e149c6836101c6194416c801d271a0d4c10287c921e619e42b792f3008e0ee49238409116e00a45208118808f194416c8017003a1f249c2804706b60ecc24a4047820e011cac382e881eb19c43808651047e03d41ce86b509e21afc3409403004503d6338800b0e12194411f80f501fa1944384800b01ea048416c87110ce24e3400e8713047e019436b82c1086e10b415141218ce21c243808651047e197c4d0867e81eb4d9408383b906c603d408480f7085e0b6408085b10d950466a388eac822f18ac16040fd8c021a82071c52301c503d608480f70b0d00a60778bd717ce2f1c01482ce81cf2aec55a83311565038e16080bb2c75036e2299160817719441b082db0176036c1fd93f481b70d84a4086510e26123c0fc902905b6007405d9169239a0b5c032830905d102ee328836105b60b5c00b801d0e121c0405d8575060214fc28282e9008f0abc02382bc81770d8432882db003a02ec1608935004502ee389840906c25204328871305b6003c00b823f01ce4dc4384800b286a194416d801d047e14e414788b7147225ac01540478c0a038a005c7110cde19c406d800a802b0ad4300400b81ea1c4c38086710ebe50d403280470a4a197c347868d002a083407e937326e2002c00793cd230e22dc20484a10176167a07ec0f50e261c04292867100ca1d7c00a820d0d1e197ca1a80fd116e102425080bb12ce00aa07ec361239a50d407a87010a4a1d7c32f80650d1e1c4c3388015041a0d849c6811701fa1fec48640158ebe197c0e481bf002a04dc09c8393056a1b5c41a8077041d005600a868f02c603dca608022822f3ab44f9896a802b002c00a801707264ed2080c0070c7903f65e29229179903d6380866f0ce248e4065852500060b0407d802281b748e4065c29900321a0205dc3232c55029e0068dc8812f0aa4145408d868a09740b7408384021c4c0ed407782f205dc01140018002059a03ac0010ef101ce000887080cb1c242ea40518e26374a023c39d095900ce4c8829b0066135c18d8b6b06322da2021c06504c900ce5b38bc51322) (ReplayFast.packedGroup 6 0x11c0038307123204540bc4047888a48e40128585011900461ff83250096013c22283e90886004464b8089020e1a4491c804700ce0c0c7c086c106ca046c12b816e82370a0c282406781ee2282027c0f7004a0d1417f88a080974be4044844507d2110c0088c9708e2490c081810700963a4423c88ec8097440c006824d0a6211141f484430022325c044814525f2154c1928025068a0bdc238924302061a7c033804b21c2013c7fd4067804a0d1407b83031141012e1f48089085e0f8c23c86fc808f110c012844517362b2c5dd822902c50046128844507d20b941b68011088a12e42868861105a011c08180891386110c1f49411044e03dc10784ef064a1a7c044810701ca0eec25f84c507e6046c35e820300ce3a247f9804b21b1046e0449576808f022486a401184a20db41f483250112110c01281fd0d1e098408188b711aa004492181372b0216a443b912d273a046c02281a1036615c40234261804a094422181fd06da0fa42219411044e03dc107816107fd094618b88ba849f040c10291cd0215091e63887b31891091621c8198848317a45f4423f9f8e3abc1f88fac847b3acc13b8f0884772e845618b9b172e2dac10e85f90bc505665b68b7711762b2c0ac8bae8473090414b80c901d2563a11bc41f00d701ac9c4415984360562119c4b50dee083a089c113046d08a610d81ba842b0b1c78884771f65084675c85df1fbd08362f98de5011217ca08fc1070be60fa408f83e90be60efc2e1842d08c102fe15a80e1017e168a105c22f068e053a09dc13b058e23020bcc5cf06a1039e3b980e7066e05e2103c3e90aca270a097d531025e04c45a1420582063b4a101c3b7004607fe31b832c83f70ad436c839c819f033c08541f980ee477a0fbc62525120d8a0d8c0772c29010e15588ab0085063e03b88e282c70b045ce8025088652440c781630035063e231832f1705058e18b802508862edc871880710ce5244288412780ee584a08bc0891bc90306011807b022e008c26b8a3700f2049c15a881f0d92221400e849701820b02093d2570295030603c807b09ae16bcae3860702961a34060816303f2049c15941638c82150c0c48201054e43cc21340c1850e03040b1836a80330a6400c80bf056503fe0d8936c81130ccc0c7808901fe1c2c1de40898e22111404440ff8666111421c80fe83eb00942228b05169604b460b41f1858207a62218bfb24522f7a066c33b0b3203341c087250d5d078e2fb92cc83470b441b2923905560a9c49d919882cf01dc11281db0cc20834100812282730d8c0f1836c826f22bc0b38293052e3b2203bc077026e04e41129239096a068a0c6c7370319078e905850683bb181c442415f8ebe057a017c3ef005d020e0fc8082809709c402541d584220e1a0e4c17b0d61071e28a820a8387565c1ef40bd815202f20dfc26707b906f618b830e836b09ac1d241b182aa0c320d7c2c70ce9022e15a808b00f611941af41a981022a240568a76834f06c45dc81af173e06c45dc81b50352069c567821b177a06f45e041a9973e06c45dc9435164e08540da8bbd0eb643d440381a90fb629f20dec5d7037727fc96641b5836211045dc41b1a4522e7a0d4c443035106be21a8baa835335545cf4193800204fc0c941998e7606645878afd0eb60dfc40388670582110c58686992339068e0df820e83331cec2208b0d15fa438c403886715fa1104586875d088a299c10f83c6832f1a3c813876509ce12f4338860105d9064e17c8004831b06ec8cc417f803611d4002417995760cbc5a640db8e021c2429b855901b5059e78282912031058e3af870102bf19c40fa414f870a006a0a6c9030efa3d3c23b90a2827b05e40bf820e806300c490291071c8d04d6297853b0d1a0642092c025027e089c2da41218c0e180c30289d92a79047e31981f7088d042e090811f02160a44804410b8216047c7cf410ba516042a08fc11f021504860858633026a3b5a085c96b02424be40854121930225ac23c924306cd043e1a1889a81f718cc2e040f3820e47d2045c07900f6068a040c0a908ad00f611180d31691006e090906b01e64134040808b1cda03ec93a8f9d007a041c15d8299054a401c00d810f007e0d5c1199058821f0484040808b1cda03ec93a810701e60aec1529007053241ac8268f9d0ac600f476a9505136103ce319808b1cda03ec02e86370c72052c079803f088a10b42208437021d03ce07d808b1cda017404092750c6e18e40a5906b088a18548268f9d007a10b42208437021e03cc1ab801b1d6a41641f58208821f02040458e6d24ea259ca82857c81f7043c7ce808b1cda0edc1cd812120d6413445480fb1da9048608f9066821f022c736808124e903ee081860920cd03e60df83e68167171c35d8f1905223c9a03ac5b10b29017e181816e80ab282c1a5405381260ba2017c55d052e1882002cf33000a3d0479e8135000a18cc7a040059e7a00142f38e96800b022c71b80052336043a002ce37020e045c1f880370ab6174c02f802f101a20448899165000a007c792837b01f1001601b81171e7e38dc1d98f35005e20543c8880d2232444c2bb83f10ab633dc78781dd029e121c09083a3000a014c02a94630166084c078879300ea064ca0480fa82433cf479b83f7081644b479282a121f9017e71b805f0766))) (q (q (ReplayFast.packedGroup 6 0x110c63887990ffe1fd440387fd183e2fa40038011011201241b0810301ee30fc02595bd0dc231bc76394f704f6112409b92430fe5012e2728c6f0f024c9c6358c3502c20732024c611005a009421c8047033211142218c71183e1d6c003875f0022022400085ab0826012425083ff0d1e03dc084804b2471011e003808908860094027810300be01940978075088600940278065025e017c04480070872042407b81030ebe0d8412783ff0d22011c107819d03420f940e688b6808f017c04480250886001c21c804f008e0194097875f06c2093c1ff869101ee040c02a8dd30a7a139404b8f8d2ac6028410340658112011c081805526b9017e01284430112013c023810300aa2f3456e813126b9015602380110e8e01540238011029e004400383ff064a1d7c34883791ec5015602380110112040c06a4047804a48fc0448011000e009409f80f701f2074c2228d4f0be622dc1b0804680970d8c382811b0b621564a8c4047a39a017c1ff4011805a004445d801100ce0094003804b001604fc21c8089088604bc02480290d6e1c4c1b180650d5a0154ab1401180ce009422180070096002c55c802d011a215c02380110d22176c0f18064811b48a40164067887200b422180250332019c32d84ab2445019e21c80070096002c000802d088600940c988bb00521adc60f82cf18de1c04389836300ca07dc02ad5810dd9012e21c802d08860094222804b085e015434c8259100a2244033808d0f66244c5d3408d80aa110c012843909f1019e0258439088600942228c77048d0156025802d00aa22ec22281e90096001c0448443192a019c0818075864a17cc0858d710409019e2218445005a009458e952d16c50156025842f0cba00b4221805528b2201444880670bb6569c30f8c850b322eba033c02d0eb6110c0128add17fa086c0668b7080ab012c027c8bb0059012e0168443004a48a44be4049827e04bc002402d8872001c02580f7020600b42218bdd0112311c02a81250092013c003802d08862f7402581d700ab11142218c59188e176c08180250c22305458181310112001437e8f6d085e1394b23956300a9012e221802d182a00945818131088a31645ee8089027e10e462384110bb6040c750402d804a00b41228025005a2b5c0038089009604fc08180f7024a01240eb804f86c222dc8e68136809700b4025802515ae111458285db000e02242218c8d009e3f742fc842f15fd013ea45800b0299012e0128ad7088a2c142ed83e9000e02240818ea10dfa02b455a8f6d09ca35c4059842f12e500b60448025088a012c60b8bc5005a2cf409f8c8d020610e4a1c8c0c805b11140258c170eb20cac42f88530956001c08180250c222f1410e80890886013c01684ed06c210241dd91cd0e8604dc92187cc809f111460b85db096610bc607404b843a01d4025861101ee013c8ce88630f4603742ff404f8112012c0038067001603dc308822700ea0874ade86e101ca12aca6488630f461fcc09580f9028e05ca025c4ab00ea1d6402780670d22012c10e8007004a0234370892f027e32342fb92b520de16447b284e103e6000418b9512811b12ac10e8075009e019c02580070ebe0224221808d0b56040c338824d08f90236a3386910ebe288c2c8906f0bee14f203ac04f043a110c222807518ae029c5a5808d1882065438c87a70f52214c43084bb0a1e112489e80b6814f184407b80a7026212aca6b80dd828e0732053c089000e019c3af800b06c203dc0818025044e01d40278691009656f436e859501ca029c3f9850524860372072c00b1a9e1d7c2a74075800e019c3af80890dc201d4005852680eb1114255804b043a2d2c28788610f5252fc21c8c4880cf013c0038025088a019c3e78c5f280e218c425807518ae03942188b4a81cb11141138d53034203dc224820f268a058462a4075888a019c62f940710be214c431889d095e00943e7804f009601d424d8c5480eb001c221844518be536c04680f7044e00943e7808902c201d4281842918920d2c1274075888a01d4628408d888a2d2c0fa907a80eb110c2228c5f29b610e46249343169648d41b08c3c80cf110c012948b08720874a6488610f52012c0038443004a01d421780671896310c415896480cf00941a5806680eb008451c94bf01cd019ea6488651122022408380e50bb610fc73890530c3e341c0818205042221dc085404f820e073a025c44503d21d640258bd1063a05249aa404ba47212ac22281e9043a532442f885300961a44003842f08722f645eb85f920de1644027892f0dc21b8c478404f92f21ce4305815f1a91012e22281e9043a2f84257842f17b220ac5b540078c22001a023cbcd065e2b72008c443004a111433d4007800e110c012844508721a64008804711760b946268c4904b64942023cc4718ea22ec6388c970375004621c800708861cd2003c33300220ad418b844307d208ac08183250112001c0a281ff008e22dc75581df05de0db40eb86fc808f00941a285ad0b4e10bc2228581225a202c16987e8800f011c0818089000e01aa023c025068a004418b844307d208ac08480f7020611140f48089020e164400384cf085e011c20f827124864be412686fd03be14cc17388a100ea0c0c501404782b208ea003c3e9085e44b40128345247203dc083842f0772) (ReplayFast.packedGroup 6 0x3560978937279a56a40a380d507ae578c06240e5822e19c4097800b007e4b540bb895681c3080c40f40d58d1e4c24097404f8426013a069c5af02fd03363199144808b1adc02240c78302048a05dc15d016d02b603b85fc814f18e407e408d8fda48ca01ec0d30446023401e40a19f56256445e407da0ca5702003c0ad0299000e00380d500fa000c1a5902701f2047c3c080c68007000c1b6809b803a008a03ec003000e01f406a4003800e035408f80c70006033409680e68007031c003816106fa201c3fe88030fd618cc1b0810f0006026c27684e501ea028491a842d020d000e06a811f0cba02ec0058003020608b407c915901ca0b143b8409b8c660d8408780c7023e001c0b0837d0ffe1fd406a91450dc20284763827b0136409c3c080f88137014c1a5810a800f18cc08f80a700a61d84063800706c2089403b810f01c2012c0ed80a101ee040c4d587ff0fea4cec993810901ca181c028819b0dbe026c28e814301b61fca07bc6330016482c0f240e186c2043c03b80c709da139407a80a101c226ac081800b0b5e05fc25e843a81c3201c3ff87fd0fea48d445c933b020e03e408480e102ae0732003c0a7019a047c07b80a10266001a07bc0c7023e0b3c06640e7800e0b3c0504007818e0334069837d100e1eb407384e10372001c07a40e7818e047c06680d306fa200c3f387610c6616ac32e816905e9029e07b8091068e029c0638751023e0dfc40187e70122040c333836d06ca067c11281551156039c91c828504860aac178893b0586465207bc36d00ee00740c5407d814e01f407b81190bba10dc07a4119823e029c32e80c70c364cfa03ec6150cee029c07b85d9023e1974063836d06ca01f406a816102321bca001c11700060d8c0c983648007226c0b080c7023e0354197837d10061f9c32e834b0d6e1af407392f92472024c121811b00060bd4064816b1d59064e005834a82d3090c073407189ea05a411f807107e20b8c7a541699d9a3a7c1718eae811b087c066406782d20afc03393f0800f001c046418f856a215203ac00700e9062615a82328183001c060417f856a065a0bcc007035105de0039132807b001c01e401f800e007a0b9c007053d02ee00380ba82df001c0f7416d800e0ba20b1c2b503910586003816c82bf001c0e34159800e079a0a7c2b50349037e15a80de8283001c0a0414d800e1bea05cc2b50171052615a899e828f001c4624145856a268209dc2b50a85034e00380d280270ad40094137856a144a098c2b50dc904be15a86d6824b001c546411f800e2a4208ec00714f104560038a7e821f001c54a4109800e2a2a083c0071549040e0038aac81f3001c55340f7800e2aaa07ac007153903ae0038a9e81cf001c53d40e5800e2a4a06ec007150903560038a68819b001c53a40c7800e2a62062c007088d02de0038a968167001c54040a7800e2aba050c0071551025608e8041031e4dfa049c0070581023604080ad14e901963b0842d086e17b2029c437088a031c222843700a60194033c00303a617f41a5406583b24dea029c437088a008c00e80c680a3055400e81f8804f08f4719401d803a01440468079088a0ad403d86f700ce009c1f4822500ee18cc48f8497031222ac0d690f70a5e162c93a825f00ca02549d38544803b023422282b5092e00740338077123e01ec013842d00a60fa43198ed3225a077491c4027804e019e033822f00a3023411280770b5e01f40c486c9000601441b24067811a089403b92fc804f10dc0468077000a110422282b5014200fc0628093004e006c053847500cd029e5f48be50946000c5f640a18142110412040a1811a466c03b863302fe1d22046c437088a275c9bd808d0c6610b40508ed3023e0f840e084bf07b5028600d844109f2025e31c83b7003611043ce84a0811b18dc3158639011311ec4b8407598ea4d24550406984424bbc8d2402780ee01e401340678c66414c4c0824b2ae9019600d84410c6625ac2f040618c964f340f6405fa0223ab423a80b280ab1a5487e40198082069ca278107103e28dc0a5817d02ee03041538018809f02a4973404b80ee3ff2016c21f081a49e48d24027923e17ea012c7b717010046023802d00223c7c01282770096009c02a805f00c20c14908804e80c3015402f91d1055a013c35c820a80ab18d4314804f060a1ae41a340278022009413b804b0c6e16349e190f7262e00440128277009603ac013806100aa1b04166870d0a36083c261821680bf1b0419282c080ab098c03488f505da0a241a583b113dd00960128e7d1c7211dc73b4047876600b478f805d11ea0edc1948049008e18e4027c0eb004e145417684c10e7d011e023804b93e20b1c30e404780ba23d407580270652011c9b691e5055614ec39f84c30b7e226a024c0eb056204ea023c027021e377c60c844f0b320bb428b8914805b094c0088269005a011c02483b7265901261298269008e09ac02483b71e99012623b83b713e1011e73b8e5b0c2500b6008826b04d20b1c4f883b7004b0b1c3414011842a03d47d54007804a10e4308804700220c940c984390c22011c221808d088a00b40128699002209643ff87f513da0c940038361020630fc085827b239a3b1cafb4011804a10e43088047033200b400884ab0f650046308802d004a10e40238199088a)) (q (ReplayFast.packedGroup 6 0x12c1b2403f8b9a18dc91c86390c5600de2168037068a00e60e1865f11be1b841b24037885a024403280d30d1a19641dc400d849a440c298800d0bd500d6639834f01e900be3d98172803f393c14b8e308037130405340138d461d7494780ea801300dc4cc400580460edc03780230012006c824801f1da201c47cc905100fe0ecc00290470072004c7e98057018606d2009c07f00ba217407490032472001414c852d20aa22b4009802906d9007e00d802300de045c82980711f32589c82f801f01d2400c01a9238803f006c011806f022e417c82990490b6e01c47cc96271fa602bc29a802f023a27943de821321fe446c91c940105324ebc978401b8012008c037801f200648e408b90530caa3b447cc80712c4e00d400d80ef003a024a00dc655041a0ecc76880a9208e006c0ad80dd0906275482540358b72021414c827f222622048ba86150125007ea128009804601bc08b90531f32407c00f86551da20024020800505c645ec3de90ff00e63e6432a8ed1022e414c80f800900820014171917b0f7a444c32a8ed1022e414c06190fc80131954768901f022e414c0388f992c4e414401f87bd0f8a444c03e8009015e21dca5290032ca603fa004c081010e43fc88986551da200d4118804d000a04340279003010a16e487e82990011013e43b964f009e3f4a043c7e1071a19240898663069a4734801404d8fc21954768804d0532593c8018087071a3322043c0952095013601a889f200621dc8e6809f1fa60d343ca8113009a04dc825407d8caa3b4401f87bd21fe4144040901f022e414c7cc82e3000a0254825838d0c92198c039d00310ee593c7e980af009f0a649d7807c807f407c08b90531f324b4c8bd80af05c60174a52800502fa03fc2d982ab0275007e80f802300de01c47cc96272092007c768803f2006013c043803900e5013e76887bd009e0dc4827408784920b8c039c07f0009013e828802300de045c8298071003a07c430b8619010216dc1c58f992c4e08c46c591130f7646d43238643059601cc3c980ed0229007e011806f022e414c82485b70716407c0388f992c4e41441188d8b006a417c043801f200602843de87c50f82446c3c791652802013c05a941322f2179406886d3042603c430c861725e21e4c03985770c861eea050cf9925a603a4057401f80de3e6480f8023022e414c038962720a2007c969917b015e0b8c02e80052956025407f808120960a6432487b8803f1ef43e0911322ca007a004d04b209e0ecc25f9047071215dc00487bb00ae18fc7e9905526da0444ad440818aee01f61d9904680e301c413680ce80e31d24295803f807e348c201904e80df466c01140679fae3e6c135905c809f0fbc492402180161b2200aca3300ce276c00a8c4718961d540108093085a310c05b82210b3619ac027949b1f4e218c0368c45108a06c400d8001089a04cca504067972a024c62387650b5e01c4129806f00ce311424e8235020a490c97c91030d16003c4fd406f8042024c2168c43016e311c110806e80e30084049842d188602dc623822100e201be03683b3234a11fc2fa8c4510ca01ba038c02109ae30bc6238023062e019c62293470fde219c037c49d009d019e010809301a60242010c0bb033202dc62382210042310c8d285f510ca12ac027c0b7188e08842874021988e02dc0cc842d189202ec1108021299201f443181eb0f461cec0ba40218956066200ac093002a10b46074015824a013c57282190882305400a8c1b258621942fa80d100de03c200ac441010216bc0338c15009e2b9400580d306c200840388a09028a00540664081809e2b94092808100df01bc5bd4081888230540278ae51832501c43285f5024a08648d24067888230540338c19167a013c5728125085a10dc6079407181a2194054913680cf013c033800b0615019e2208c15009e306c3a78ae5024a2dec0378081086e3032027c125088230540338b3d085a028460784370146303409580a90f56013a050c50b00ce2cf40928437085a303460780a90141028e59e81250eaa1d3c60c8c1b0016034c029843718223034054849d11f90286068888c80cf0284052806d014602ac21b8067003902ae60a81250f5e305a052c077044a062c0c380b900cd028660a815902ce028460d874f2586218444480a505f61bd43698c1309c630342ee8bc4814b059c0508c1b0122538a050c077024a2f142768713181a02ac0d78ee31dd611dc74c404b89ca012a040c125167a323405e4071895e129460c80d31821018608083b8803302040a6816e802b13941c784548017024c3378671002a07ec0058a090a4a008a005c00b01c2002c3378671002a032c0b8400b8406072c389866f0ce2002c34f8191237e272409a869100524dcc8f280e5014210b40308071231205f4020814108960062038c44126e6045c21b844b070601c44824061827e051c0de8060814319c4337871313920644348813523ca46fc0729373022e00a4005869f01aa02fc09f8a4102a6029422590e5275a028205fc07b0e2619bc3388191026a46fc4e480d501ca045c014812f001602fc20483cf07aa47fc0c780e702fa03040a040bf8e26578c338866f032246fc4e4813501aa04bc34891e500520ecc06280bf01be06ac0c740bf80f20544073817d017e48e2073c1510251) (q (ReplayFast.packedGroup 6 0x48e4029800d0c66004431b8007001208dc03c807b000a05ec0c188b7001e1c4c1b6809106ca031c0c481a3068d002600b8013085a01e403d8005030606040078001001a00243b0800b01b600a43898701068e1e6c520814f10b61cf40af4009800a005418b80130882005c216806d0011005e009807900f600140bd81830302003c0298017018e06240418285055602441b2895d068d005e00280130306003c1b683630e0200a40454013800a005418b801308821c1a009c0070022003c0028637001a014c319923900263e041528163024e0db48a980da802748e40098011000e18dc0298633002e09dc134829712220a9475f4017800e004491c863700a618cc00b9011054a55fa00bc053000e00c400886370c661f5c1cb881122ca001400686150032058c7c58127002d006600292390c0e003c0038637001a18541528045130a02b42db801781c60db2009c053000e00c400886370c661f5c002800d0c2a004c7238e491ca20e5c2db88110412459406482b724721bbc3038091145e0072009c0530062005431b86330fae001418b800d0c2a005c0098e791cea38ac73d826b01ae45e472a81d51102446c1be94010ffe03a43ec8e611b36015200bc63700a618cc064823901d23e02009d1e310224594009826b102a1e44406911b2226005431b8005062e00340298633002e009c7c08e81273207541be87ff01d21f6473288931b363a3200bc00d0c2a12248bc8e6301d2395a009c637001a014c31986151d1e39fc00f917880230044002831708825652008c633001e003402988b70e26024433b400f800e000431b800d00a618cc0078011002e08dc035801303bd005e008800f000e000431b95f302ca003402986330c2a08dc01887d700d6077c2678473096e168450040118882003c31b80530c7210b40088167015a07140e880610d8500462168639001e001c0008637000a0c5c00b95f30d860ee4170863d2312004200bc005068e18ac31c8015000e000431b83170c6615c4047922d089a1a6c45d8515014e2e9c09891ef0021003e00281810882001c00283b3062e00440248024800f18e4315800524864be412685332206003c003834700021d1c7b189fb0a3a377c245801a800f18dcaf989fa8003014c319800d13861104002801700020d0c0118c35183e0054003821f062e003404880d318d60df4401884b0fd600ec344953318de11249558c3e800f001400a8317000d00060028015062e110400080078f6603d2000c005062e005c00a842d0882001c0118c67000203440ab803500c601b40938018800f1ecc6394001800a005410f8441062e1d5c9f1880710ce00049a48c6a8003001400a821f062e4f8c40388670eae1104003955f005e01d40198001004604cc60f40338882001c0028015062e00349ef83610f661ffc3fa8c6f187e205c60f402f800a005418b86652abd008e00289b50029001e00b8023088200bc00380052472014c31992431d5a0a9c47f813c800f008c0178005002a000418b80531d3a1ecc003402f8046005c029863300ee163c8cd80ac8047001418b844113bd005e2208199000a0c5c00a802f002a05840cc8005062e005a010c199088205ca00ec36d015a00da009c6a5034d00160028022801322ec07a808d18e9001631c83b7001a014c319800500260074769806b13860024355805d01e6052c0d382751d550076216844100da014c0f080388027001491c801d088200f4216806d054a002400a800103c20664021837d100e1e5c01089650026016c07a4021800a078404b4009876e0074220800d00a618cc45b8033004213da002d239076e00340298633000a03040048ed300d6270c35581a704ea466c7554009885a1104036805313b600e2002c04124720edc00e800d054a0d4c90e8009006630dc0024009876e0084048400580f610b41d983b7003a1104036800d000a010c1b691030dde0022020c01d06c50026319843d00a6185400480b1072e252c40888eb22ca06fc03385b7056d00ce02986331da601ac4e186ab034e05e413780328073042c02140339d7a3b041f58eba801b10b4006401786fa201c3cb87b30b7647c407a400d8082005c019806d088218dc01c8975225a0034029804700860834b23872d0c72029c1fe8309084d010e0218be8808f0da4029836f01f605bc021c015016601a45f14033801a00ca020c017004500e600b809a806f0d2c3b2803e802f110491c8607225a005c46185cb014e1cbc01f82b301b20f841008637007200dc1a38301084d00de89692390c0e005c46185cb0566080406c83e1001a029c31b872f007e00e42a0831712ea135c2928037084e19f40238368807f28141a5403980a6012c8cc836500b2063200bc121225a48e400b834b068a1d9401c4017824218cc0208347002e02744dd84c722fe155c09c401780820d1c91c912d00861a3447a868b007e005c9ff8426808701041a38765024215842f687d106c9010691c912d060a0bf412e803f014e1334213403fa2fe0894021400d80a61734006810b007e1d94315863724720304044403f801a1734029810b12e208bc01185cd001a01441b1836d0dc609540aa807b00f206dc0c7806502920264184816c801b17340298633001a00fc248805e807f173402992390c7218ac216803f068e0d2c0e188df06c6) (ReplayFast.packedGroup 2 0x12610dc0028009069618dc3b28001068a288c0058317085a11040038015033200ac25580030042319c0168c74800f18dc91c8441000a00241a587650c0e00fc00083451446002c44d8007001a014c3198237116e06144dc913c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32289 : (runProg 6 (evenMask 217) (s32289,get4 s32289 0) p32289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h94 h96 h98 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7422,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4544 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1964 104),(R Z5415 u86 86),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u127 Z2834 127),(R (R Z6676 u46 46) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3810,(R (R Z7743 u98 98) u108 108),Z194⟩,⟨Z1048,(R Z4790 u86 86),Z1048,Z1048⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6861,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4046,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1371,(R Z5006 u96 96),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),(R Z7029 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z605,(R Z4282 u86 86),Z605,Z605⟩,⟨(R Z1629 u30 30),(R (R Z5231 u84 84) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2623 113),Z6444,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7573 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4618,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z5561 u90 90),Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),Z6713,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3863,(R Z7767 u98 98),Z244⟩,⟨(R Z1154 u24 24),Z4875,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2246 42),Z5964,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3080,Z6899,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5054,Z1399,Z1399⟩,⟨(R u49 Z2510 49),Z6172,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R Z7063 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),(R (R Z5267 u84 84) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2672 u36 36),Z6491,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3433,Z7235,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R Z7629 u46 46),(R u65 Z63 65)⟩,⟨Z864,Z4688,Z864,Z864⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5700,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u49 Z2926 49),Z6748,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,(R Z7814 u46 46),(R Z294 u86 86)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4924 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2327,Z6028,Z2327,Z2327⟩,⟨Z3115,Z6930,Z3115,Z3115⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4153,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1419,(R Z5107 u90 90),Z1419,Z1419⟩,⟨(R u113 Z2534 113),(R Z6255 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7116,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z704,(R Z4420 u90 90),Z704,Z704⟩,⟨Z1887,(R Z5312 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2731 113),(R Z6567 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,(R Z7285 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7673 u108 108),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),Z4733,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2133 u106 106),(R Z5751 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2968 42),(R Z6783 u98 98),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3996 u90 90),Z7852,(R u79 Z346 79)⟩,⟨Z1292,(R Z4950 u86 86),Z1292,Z1292⟩,⟨Z2382,(R Z6084 u108 108),Z2382,Z2382⟩,⟨(R u127 Z3153 127),(R Z6995 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4220 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1536 94),Z5183,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2550 49),Z6316,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7161,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,(R (R Z5371 u86 86) u96 96),Z1919,Z1919⟩,⟨Z2775,(R Z6615 u46 46),Z2775,Z2775⟩,⟨Z3553,Z7342,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7430 u46 46),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4590,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1975 u98 98),(R (R Z5521 u90 90) u96 96),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u127 Z2846 127),(R Z6684 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R (R Z7754 u98 98) u108 108),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2212,Z5853,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z6876 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4064,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,Z5021,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3216 94),Z7034,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4298 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5238 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R Z7192 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R Z7591 u98 98),Z35⟩,⟨(R u79 Z788 79),Z4632,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2060 104),(R Z5581 u90 90),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z262,Z3869,Z7786,Z262⟩,⟨(R u88 Z1159 88),Z4894,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2254 42),(R Z5991 u98 98),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3088,(R Z6907 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨Z1403,(R (R Z5074 u86 86) u90 90),Z1403,Z1403⟩,⟨(R u49 Z2521 49),(R Z6195 u98 98),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3244 63),Z7081,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1796 100),(R Z5282 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,(R Z6539 u98 98),Z2684,Z2684⟩,⟨Z3452,(R Z7251 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z7644 u98 98),(R u65 Z69 65)⟩,⟨Z889,Z4700,Z889,Z889⟩,⟨Z2083,(R Z5722 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6756,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3926,(R Z7834 u108 108),(R Z298 u86 86)⟩,⟨Z1241,(R Z4931 u84 84),Z1241,Z1241⟩,⟨Z2338,Z6040,Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R Z6942 u46 46),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5144 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,(R (R Z7132 u98 98) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z709 94),Z4440,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1896,(R (R Z5332 u86 86) u90 90),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z7290,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7679 u108 108),(R u65 Z130 65)⟩,⟨Z973,Z4747,Z973,Z973⟩,⟨(R u42 Z2139 42),Z5795,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2979 42),Z6817,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z364,(R Z4008 u96 96),Z364,Z364⟩,⟨Z1302,(R Z4971 u90 90),Z1302,Z1302⟩,⟨Z2389,Z6099,Z2389,Z2389⟩,⟨(R u127 Z3164 127),(R Z6999 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4238 u84 84),Z579,Z579⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5195 u84 84) u86 86),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2571 113),(R Z6336 u46 46),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),(R Z7165 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4512,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1924,(R Z5386 u86 86),Z1924,Z1924⟩,⟨Z2796,Z6628,Z2796,Z2796⟩,⟨Z3572,(R Z7360 u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7451 u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4602,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R (R Z5536 u90 90) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6692 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R (R (R Z7759 u46 46) u98 98) u108 108),(R u65 Z225 65)⟩,⟨Z1082,(R Z4822 u90 90),Z1082,Z1082⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6883,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,Z5027,Z1390,Z1390⟩,⟨(R Z2477 u46 46),(R Z6155 u46 46),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u94 Z3221 94),(R Z7043 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z618,(R Z4310 u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6460,Z2647,Z2647⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7596 u98 98),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4640,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2064 104),(R Z5604 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2899 104),Z6728,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z269,Z3876,(R Z7804 u46 46),Z269⟩,⟨Z1171,(R Z4905 u86 86),Z1171,Z1171⟩,⟨(R Z2267 u36 36),Z6007,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3094,Z6914,Z3094,Z3094⟩⟩,⟨⟨(R u42 Z475 42),(R Z4126 u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1407,(R Z5082 u86 86),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z6215 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7106,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R (R Z4380 u90 90) u96 96),Z682,Z682⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5299 u84 84),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2695 u84 84),(R (R Z6551 u98 98) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,(R Z7255 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R Z7649 u98 98),(R u1 Z92 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4712,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u42 Z2093 42),(R Z5729 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u113 Z2947 113),Z6762,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3974,(R Z7839 u46 46),(R u15 Z309 15)⟩,⟨Z1273,(R Z4936 u84 84),Z1273,Z1273⟩,⟨Z2342,(R Z6063 u98 98),Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R Z6972 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4190 u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1471 u30 30),Z5159,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),Z6283,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R Z7136 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4456,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1905,(R (R Z5341 u86 86) u96 96),Z1905,Z1905⟩,⟨Z2750,(R Z6588 u46 46),Z2750,Z2750⟩,⟨Z3517,Z7331,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3769,(R Z7683 u46 46),(R Z163 u36 36)⟩,⟨Z980,Z4759,Z980,Z980⟩,⟨(R u42 Z2146 42),Z5811,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3002,Z6827,Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4020,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1310 u30 30),(R Z4976 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2396 u106 106),Z6108,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3198 u46 46),(R Z7012 u46 46),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z585,(R Z4252 u84 84),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5204 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u98 98),Z6348,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3319,Z7171,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z739 15),(R Z4524 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1943,(R Z5392 u86 86),Z1943,Z1943⟩,⟨(R Z2803 u86 86),(R Z6660 u46 46),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3579,(R Z7389 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7484 u46 46),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4610,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2007 104),(R (R Z5540 u90 90) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,Z6707,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R (R Z7763 u46 46) u98 98),(R u65 Z233 65)⟩,⟨Z1129,(R Z4855 u96 96),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z5882,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6891 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,Z5045,Z1395,Z1395⟩,⟨(R u104 Z2495 104),Z6163,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3232 63),Z7051,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4326 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R Z5262 u84 84) u96 96),Z1765,Z1765⟩,⟨Z2665,(R Z6474 u108 108),Z2665,Z2665⟩,⟨Z3399,(R Z7228 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7623 u46 46) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4678,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5628,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6738 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z282,Z3881,(R Z7810 u108 108),Z282⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4917,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2317 u46 46),(R Z6015 u46 46),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3106,Z6920,Z3106,Z3106⟩⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,⟨Z1411,(R Z5086 u86 86),Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z6231,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4400 u90 90),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5308 u84 84),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6559 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z7278 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R Z7662 u108 108),(R u65 Z115 65)⟩,⟨Z941,Z4724,Z941,Z941⟩,⟨Z2121,(R Z5747 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z6774 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3982 u84 84),(R Z7846 u108 108),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z4943 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4204 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),Z5166,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z7150,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4472 u96 96),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1912,(R (R Z5365 u86 86) u96 96),Z1912,Z1912⟩,⟨Z2768,Z6607,Z2768,Z2768⟩,⟨Z3536,(R Z7338 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3793,Z7687,(R u100 Z176 100)⟩,⟨Z990,(R (R Z4768 u84 84) u86 86),Z990,Z990⟩,⟨(R u42 Z2156 42),Z5823,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6845 u98 98),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z390,Z4034,Z390,Z390⟩,⟨Z1364,Z4985,Z1364,Z1364⟩,⟨Z2401,Z6123,Z2401,Z2401⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7022 u108 108),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z594,(R (R Z4270 u86 86) u96 96),Z594,Z594⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5222 u84 84) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6412 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7178 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z4536 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1953 104),(R Z5408 u86 86),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2814 63),Z6668,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7395,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7424 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4548 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1965 104),Z5484,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 Z2837 127),(R Z6679 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,(R (R Z7744 u46 46) u98 98),(R u1 Z199 1)⟩,⟨Z1063,(R Z4791 u86 86),Z1063,Z1063⟩,⟨Z2191,Z5832,Z2191,Z2191⟩,⟨(R u63 Z3023 63),(R Z6870 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4048,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1375,(R Z5008 u96 96),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3212 94),(R Z7030 u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z608,(R Z4284 u86 86),Z608,Z608⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5232 u84 84) u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2624 113),Z6445,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z7186,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7577,(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4620,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5562 u90 90),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6714,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3864,(R Z7768 u98 98),Z247⟩,⟨Z1155,Z4877,Z1155,Z1155⟩,⟨Z2248,Z5968,Z2248,Z2248⟩,⟨Z3082,Z6900,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5057 u84 84) u86 86),Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z6176,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R Z5277 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),Z6492,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3434,Z7236,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,Z7631,(R u65 Z64 65)⟩,⟨Z875,Z4692,Z875,Z875⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5717 u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u49 Z2927 49),Z6749,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z295,Z3886,Z7815,Z295⟩,⟨Z1235,(R (R Z4926 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2328,Z6031,Z2328,Z2328⟩,⟨(R Z3118 u108 108),Z6934,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4154,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1430,(R Z5111 u90 90),Z1430,Z1430⟩,⟨(R u113 Z2535 113),(R Z6256 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4428 u96 96),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1892,(R (R Z5327 u86 86) u90 90),Z1892,Z1892⟩,⟨(R u113 Z2732 113),(R Z6568 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,(R Z7286 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7674 u46 46),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R Z4734 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),Z5790,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2972,Z6785,Z2972,Z2972⟩⟩,⟨⟨Z349,Z4000,Z349,Z349⟩,⟨Z1296,(R Z4966 u90 90),Z1296,Z1296⟩,⟨Z2383,(R Z6087 u46 46),Z2383,Z2383⟩,⟨(R u127 Z3154 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,(R Z4224 u84 84),Z562,Z562⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),Z5187,(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,⟨(R u49 Z2551 49),Z6328,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7162,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4496,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1920,(R Z5382 u86 86),Z1920,Z1920⟩,⟨Z2776,Z6623,Z2776,Z2776⟩,⟨Z3559,(R Z7354 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7431,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4592,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z5528 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6685 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R (R Z7755 u46 46) u98 98),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),Z4809,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2229,Z5857,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6877 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4066 u90 90),Z406,Z406⟩,⟨Z1387,Z5023,Z1387,Z1387⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨(R u94 Z3218 94),Z7036,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4300 u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6453 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7592 u98 98) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4634,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5582 u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6721 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z263,Z3873,(R Z7790 u108 108),Z263⟩,⟨(R u88 Z1161 88),Z4898,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2255 42),(R Z5992 u98 98),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3091,Z6909,Z3091,Z3091⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨Z1404,(R (R Z5077 u86 86) u96 96),Z1404,Z1404⟩,⟨(R u49 Z2522 49),(R Z6196 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3247 63),(R Z7097 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4368,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),(R Z5283 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2685 100),(R Z6540 u98 98),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3455,(R (R Z7252 u98 98) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3719,(R Z7646 u98 98),(R Z87 u98 98)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4704,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u42 Z2084 42),(R Z5723 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2940 113),(R Z6759 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3950,(R Z7835 u108 108),(R Z299 u86 86)⟩,⟨Z1242,(R Z4933 u84 84),Z1242,Z1242⟩,⟨Z2339,Z6043,Z2339,Z2339⟩,⟨(R Z3122 u108 108),Z6943,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4176,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5145 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2539 113),(R Z6276 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3265 63),(R (R Z7133 u46 46) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,Z4448,Z710,Z710⟩,⟨Z1897,(R (R Z5334 u86 86) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6583 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,Z7304,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7680 u108 108),Z139⟩,⟨Z974,Z4749,Z974,Z974⟩,⟨(R u42 Z2140 42),Z5803,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2981 42),(R Z6819 u98 98),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R Z375 u40 40),Z4014,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1303,(R Z4973 u90 90),Z1303,Z1303⟩,⟨Z2390,Z6100,Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z7000 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R Z4240 u84 84),Z580,Z580⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),Z6343,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3316 u96 96),(R Z7166 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4518 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,(R Z5387 u86 86),Z1930,Z1930⟩,⟨Z2800,(R Z6655 u108 108),Z2800,Z2800⟩,⟨Z3575,(R Z7361 u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7466,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4604,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),(R (R Z5537 u90 90) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R Z6695 u46 46),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R (R Z7760 u98 98) u108 108),(R u65 Z226 65)⟩,⟨Z1083,Z4834,Z1083,Z1083⟩,⟨(R Z2236 u108 108),Z5864,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z6884,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z5032,Z1392,Z1392⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6156 u46 46),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u94 Z3222 94),Z7047,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4312 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6463,Z2652,Z2652⟩,⟨Z3392,(R Z7217 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7604,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4646,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5606 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6729,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z270,Z3878,Z7806,Z270⟩,⟨Z1181,(R Z4907 u90 90),Z1181,Z1181⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3096,Z6915,Z3096,Z3096⟩⟩,⟨⟨(R u42 Z478 42),(R Z4128 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1408,(R Z5083 u86 86),Z1408,Z1408⟩,⟨(R u113 Z2527 113),(R Z6216 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R Z7108 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4386 u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5301 u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2700,(R (R Z6552 u98 98) u108 108),Z2700,Z2700⟩,⟨Z3462,(R Z7256 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z7650 u98 98),(R u1 Z101 1)⟩,⟨Z917,Z4714,Z917,Z917⟩,⟨Z2095,(R Z5739 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6767,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3976,Z7842,(R u15 Z320 15)⟩,⟨Z1274,(R (R Z4938 u86 86) u90 90),Z1274,Z1274⟩,⟨Z2343,(R Z6064 u98 98),Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6974,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4196 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1478 94),Z5161,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2543 49),Z6284,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4460,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1906,(R Z5343 u86 86),Z1906,Z1906⟩,⟨Z2753,Z6596,Z2753,Z2753⟩,⟨Z3519,(R Z7333 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3771,(R Z7684 u46 46),(R Z164 u36 36)⟩,⟨Z984,Z4760,Z984,Z984⟩,⟨(R u42 Z2150 42),Z5812,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3012 u106 106),Z6828,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4028,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z4978 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2397 u106 106),Z6112,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3199 u30 30),Z7013,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z588,(R Z4256 u86 86),Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5205 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6404,Z2594,Z2594⟩,⟨Z3320,Z7172,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4530 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5393 u86 86),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2804 u86 86),Z6663,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3587,(R Z7390 u108 108),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7485 u46 46),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4612,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2009 104),(R (R Z5541 u90 90) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z6708,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R (R Z7764 u46 46) u98 98),(R u65 Z237 65)⟩,⟨Z1141,Z4870,Z1141,Z1141⟩,⟨Z2241,Z5955,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6893,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5047,Z1396,Z1396⟩,⟨Z2496,Z6164,Z2496,Z2496⟩,⟨(R u63 Z3234 63),Z7052,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4328 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1782,(R (R Z5264 u84 84) u96 96),Z1782,Z1782⟩,⟨(R Z2668 u36 36),(R Z6476 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3405,Z7230,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7625 u108 108),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2070 104),Z5643,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2912,(R Z6743 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z284,Z3882,(R Z7811 u108 108),Z284⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4919,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2318 u46 46),Z6023,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3108,(R Z6922 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R Z506 u90 90),Z4144,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1412,(R Z5087 u86 86),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z6232,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7113 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4404 u90 90),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1871,(R Z5309 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6560 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,(R Z7279 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R Z7663 u46 46),(R u65 Z116 65)⟩,⟨Z960,Z4726,Z960,Z960⟩,⟨Z2122,(R Z5748 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z6775 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3986 u86 86),(R Z7847 u108 108),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z4946 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2376,Z6079,Z2376,Z2376⟩,⟨Z3149,Z6980,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4210 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),Z5167,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2547 49),Z6304,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,Z4478,Z719,Z719⟩,⟨Z1913,(R (R Z5368 u86 86) u96 96),Z1913,Z1913⟩,⟨Z2769,Z6608,Z2769,Z2769⟩,⟨Z3539,(R Z7339 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3794,(R Z7733 u98 98),(R u100 Z182 100)⟩,⟨Z1023,(R Z4780 u84 84),Z1023,Z1023⟩,⟨(R (R u42 Z2157 42) u46 46),Z5824,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6846 u98 98),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4036,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,Z4987,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6124,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7023 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z599,(R (R Z4272 u86 86) u96 96),Z599,Z599⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z7180,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z4538 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1954 104),(R Z5412 u86 86),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2815 63),Z6671,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,Z7397,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7426,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4550 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1966 104),(R (R Z5510 u90 90) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z2840 127),(R Z6680 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7745 u98 98),(R u1 Z200 1)⟩,⟨Z1064,(R Z4793 u86 86),Z1064,Z1064⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u63 Z3024 63),Z6873,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4054 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1376,(R Z5009 u96 96),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),(R Z7032 u46 46),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z612,(R Z4294 u86 86),Z612,Z612⟩,⟨Z1659,(R (R Z5234 u84 84) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,Z7187,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7588 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4628,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2058 104),(R Z5573 u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6715,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3866,(R Z7782 u108 108),Z258⟩,⟨(R u88 Z1156 88),Z4879,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2249,Z5980,Z2249,Z2249⟩,⟨Z3085,Z6901,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5064 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7070,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R Z5279 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2678,(R Z6535 u98 98),Z2678,Z2678⟩,⟨Z3437,Z7237,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7632,(R u65 Z66 65)⟩,⟨Z887,Z4696,Z887,Z887⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5719 u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2929 49),Z6752,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z3906 u84 84),Z7817,(R Z296 u86 86)⟩,⟨Z1236,(R Z4928 u84 84),Z1236,Z1236⟩,⟨Z2329,Z6032,Z2329,Z2329⟩,⟨Z3119,(R Z6936 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4155,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5118,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z6260,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R Z7129 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4434,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1893,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1893,Z1893⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z7287 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7677,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z4740 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z5791,Z2135,Z2135⟩,⟨(R u42 Z2977 42),Z6791,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨Z1297,(R (R Z4968 u90 90) u96 96),Z1297,Z1297⟩,⟨Z2384,Z6091,Z2384,Z2384⟩,⟨(R u127 Z3162 127),(R (R Z6997 u46 46) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R Z4232 u84 84),Z565,Z565⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),Z5189,(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2568 113),(R Z6331 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R (R Z7163 u46 46) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4500,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z5384 u86 86),Z1922,Z1922⟩,⟨Z2778,Z6624,Z2778,Z2778⟩,⟨Z3560,(R (R Z7357 u98 98) u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7432,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4598,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,(R (R Z5533 u90 90) u96 96),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6688 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z7757 u98 98),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R Z4815 u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z6878 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4068 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5025,Z1388,Z1388⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z6151 u108 108),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u94 Z3219 94),Z7038,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4302 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6455 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R Z7197 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R Z7593 u46 46) u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4636,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5583 u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2897 104),Z6723,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z267,Z3874,(R Z7793 u46 46),Z267⟩,⟨(R u88 Z1162 88),Z4899,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2258 42),Z5996,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3092,(R Z6912 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z471,(R Z4122 u84 84),Z471,Z471⟩,⟨Z1405,(R Z5079 u86 86),Z1405,Z1405⟩,⟨(R u49 Z2524 49),Z6200,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7101,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4376 u90 90),Z669,Z669⟩,⟨(R u100 Z1800 100),(R Z5284 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2687 100),(R Z6547 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3456,(R (R Z7253 u46 46) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R (R Z7647 u98 98) u108 108),Z88⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4708,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u42 Z2087 42),(R Z5724 u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2943 113),(R Z6760 u46 46),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z3954,(R Z7836 u108 108),Z300⟩,⟨Z1259,(R Z4934 u84 84),Z1259,Z1259⟩,⟨Z2340,Z6052,Z2340,Z2340⟩,⟨(R Z3123 u108 108),(R Z6967 u46 46),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4180,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R Z5146 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6279 u46 46),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R Z7134 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4452,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1899,(R (R Z5336 u86 86) u90 90),Z1899,Z1899⟩,⟨(R u113 Z2744 113),(R Z6584 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,(R Z7322 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R Z7681 u108 108),Z141⟩,⟨Z978,(R Z4752 u86 86),Z978,Z978⟩,⟨(R u42 Z2144 42),Z5805,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2984 42),(R Z6824 u108 108),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4016,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R Z4974 u90 90),Z1304,Z1304⟩,⟨Z2394,Z6103,Z2394,Z2394⟩,⟨(R u127 Z3166 127),Z7010,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,(R Z4242 u84 84),Z581,Z581⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R Z5199 u84 84) u86 86),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2574 113),Z6344,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,(R Z7168 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z736 15),(R Z4520 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1931,(R Z5388 u86 86),Z1931,Z1931⟩,⟨(R Z2801 u86 86),(R Z6656 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3577,Z7375,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7475 u46 46),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4606,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2004 104),(R (R Z5538 u90 90) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,(R Z6699 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R (R Z7761 u98 98) u108 108),(R u65 Z227 65)⟩,⟨Z1086,Z4845,Z1086,Z1086⟩,⟨(R Z2237 u108 108),Z5869,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),Z6886,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z429,(R Z4080 u96 96),Z429,Z429⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R Z2479 u40 40),Z6159,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3223 94),(R Z7048 u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4320,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z1729 42),(R (R Z5259 u84 84) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2654,Z6464,Z2654,Z2654⟩,⟨Z3395,(R Z7222 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,Z7611,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5621,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u88 Z2903 88),Z6731,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z272,Z3879,Z7807,Z272⟩,⟨(R u88 Z1218 88),(R Z4910 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2312,(R Z6011 u108 108),Z2312,Z2312⟩,⟨Z3099,Z6917,Z3099,Z3099⟩⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,⟨Z1409,(R Z5084 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z6220 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z7109,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4388 u90 90),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u100 Z1854 100),(R Z5302 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2705 49),(R (R Z6555 u46 46) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3463,Z7269,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7651 u98 98),(R u1 Z103 1)⟩,⟨Z922,Z4716,Z922,Z922⟩,⟨Z2096,(R Z5740 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6769 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R (R Z7844 u46 46) u108 108),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z4939 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,Z6067,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z6977 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4198 u84 84) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1479 94),Z5162,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z6288,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨Z1907,(R (R Z5352 u86 86) u96 96),Z1907,Z1907⟩,⟨Z2757,Z6599,Z2757,Z2757⟩,⟨Z3524,Z7334,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3773,Z7685,(R Z165 u36 36)⟩,⟨Z985,Z4764,Z985,Z985⟩,⟨(R u42 Z2151 42),Z5813,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3013 u90 90),(R Z6840 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4030,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1314 u30 30),(R Z4980 u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2399 u106 106),Z6120,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3200 u30 30) u46 46),Z7014,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z590,(R (R Z4260 u86 86) u90 90),Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5206 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6409 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3322,Z7173,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),(R Z4532 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5404 u86 86),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2805 u86 86),Z6664,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3589,(R Z7391 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7486,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4614,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),(R Z5551 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u24 24),Z6711,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R (R Z7765 u46 46) u98 98),(R u65 Z238 65)⟩,⟨Z1142,Z4872,Z1142,Z1142⟩,⟨(R u42 Z2243 42),Z5959,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3068,(R Z6896 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,Z5051,Z1397,Z1397⟩,⟨(R Z2503 u108 108),Z6166,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),Z7056,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4336,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1783,(R (R Z5265 u84 84) u96 96),Z1783,Z1783⟩,⟨(R Z2670 u36 36),(R Z6479 u46 46),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3417,(R Z7233 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z7626 u108 108),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4684,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2071 104),(R Z5660 u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2920 49),Z6746,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z288,Z3883,(R Z7812 u46 46),Z288⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4921 u84 84) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2319 u46 46),Z6024,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3110,Z6924,Z3110,Z3110⟩⟩,⟨⟨(R Z507 u106 106),(R Z4146 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,(R (R Z5104 u90 90) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7114 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,(R Z4406 u90 90),Z702,Z702⟩,⟨Z1873,(R Z5310 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R Z6563 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R (R Z7283 u46 46) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7664,(R u65 Z117 65)⟩,⟨Z961,Z4728,Z961,Z961⟩,⟨(R Z2130 u106 106),(R Z5749 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z6776,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z3988 u86 86),(R Z7848 u108 108),(R u79 Z343 79)⟩,⟨Z1290,(R Z4948 u86 86),Z1290,Z1290⟩,⟨Z2377,Z6080,Z2377,Z2377⟩,⟨(R u127 Z3151 127),Z6981,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4212 u84 84) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),Z5168,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2548 49),(R Z6311 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R Z7158 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4480,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1917,(R (R Z5369 u86 86) u96 96),Z1917,Z1917⟩,⟨Z2773,(R Z6611 u108 108),Z2773,Z2773⟩,⟨Z3540,Z7340,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3799,(R (R Z7736 u98 98) u108 108),(R u100 Z185 100)⟩,⟨Z1025,(R Z4782 u84 84),Z1025,Z1025⟩,⟨(R (R u42 Z2159 42) u46 46),Z5828,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6847 u98 98),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4038,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1369,(R Z5003 u96 96),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6131 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z7025,Z3208,Z3208⟩⟩,⟨⟨Z602,(R Z4278 u86 86),Z602,Z602⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5226 u84 84) u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),Z6428,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7183 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R Z4540 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1958,(R Z5413 u86 86),Z1958,Z1958⟩,⟨(R u63 Z2821 63),Z6672,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,(R Z7413 u98 98),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7429 u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4552 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1970,(R Z5517 u90 90),Z1970,Z1970⟩,⟨(R u127 Z2841 127),(R Z6683 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z7747 u98 98),(R u1 Z201 1)⟩,⟨Z1065,(R Z4795 u86 86),Z1065,Z1065⟩,⟨Z2210,Z5834,Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R Z6875 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4056 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,(R Z5010 u96 96),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,(R Z7033 u46 46),Z3214,Z3214⟩⟩,⟨⟨(R Z613 u108 108),(R Z4296 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5236 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6447,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z7190,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7589 u98 98),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4630,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2059 104),(R Z5577 u90 90),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2891 104),Z6716,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z261,Z3868,(R Z7783 u46 46),Z261⟩,⟨(R u88 Z1158 88),Z4890,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2252,Z5984,Z2252,Z2252⟩,⟨Z3086,Z6905,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R Z5071 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2518 49),Z6188,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z7080,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R Z5281 u84 84),Z1791,Z1791⟩,⟨(R u100 Z2681 100),(R Z6536 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3451,(R Z7249 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7643 u98 98),(R u65 Z67 65)⟩,⟨Z888,Z4698,Z888,Z888⟩,⟨(R u104 Z2080 104),(R Z5721 u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u49 Z2930 49),(R Z6754 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3914,(R (R Z7833 u46 46) u108 108),(R Z297 u86 86)⟩,⟨Z1239,(R Z4929 u84 84),Z1239,Z1239⟩,⟨Z2330,Z6035,Z2330,Z2330⟩,⟨(R Z3120 u108 108),(R Z6941 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5139 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6263,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z7131 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4436,Z708,Z708⟩,⟨Z1894,(R (R Z5331 u86 86) u90 90),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,(R Z7288 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R (R Z7678 u46 46) u108 108),(R u65 Z129 65)⟩,⟨Z972,Z4742,Z972,Z972⟩,⟨(R u42 Z2138 42),Z5792,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2978,(R Z6808 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z354,(R Z4006 u96 96),Z354,Z354⟩,⟨Z1298,(R Z4970 u90 90),Z1298,Z1298⟩,⟨Z2388,Z6095,Z2388,Z2388⟩,⟨(R u127 Z3163 127),(R Z6998 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,(R Z4236 u84 84),Z567,Z567⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R (R Z5194 u84 84) u86 86) u90 90),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u113 Z2569 113),(R Z6332 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z7164 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5385 u86 86),Z1923,Z1923⟩,⟨Z2787,Z6627,Z2787,Z2787⟩,⟨Z3566,(R Z7359 u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7433,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4600,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R (R Z5534 u90 90) u96 96),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6691 u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R Z7758 u98 98),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z4818 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨(R u127 Z3050 127),Z6881,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5026,Z1389,Z1389⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6152 u108 108),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3220,Z7041,Z3220,Z3220⟩⟩,⟨⟨(R Z617 u108 108),(R Z4304 u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5245 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6456 u98 98),Z2645,Z2645⟩,⟨Z3378,(R Z7198 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7594 u98 98),(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z4638,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5599 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u88 Z2898 88),(R Z6726 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z268,Z3875,(R Z7803 u108 108),Z268⟩,⟨(R u88 Z1165 88),Z4900,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2261,Z5999,Z2261,Z2261⟩,⟨Z3093,(R Z6913 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u42 Z472 42),(R Z4124 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1406,(R Z5080 u86 86),Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z6212,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z7102 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z4378 u90 90) u96 96),Z671,Z671⟩,⟨Z1817,(R Z5288 u84 84),Z1817,Z1817⟩,⟨(R u100 Z2690 100),(R Z6548 u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3458,(R Z7254 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R (R Z7648 u46 46) u98 98),(R u1 Z91 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4710,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u42 Z2089 42),(R Z5728 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2946 113),Z6761,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3958,(R Z7838 u46 46),(R u15 Z308 15)⟩,⟨Z1260,(R Z4935 u84 84),Z1260,Z1260⟩,⟨Z2341,Z6055,Z2341,Z2341⟩,⟨Z3124,Z6970,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5157,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R Z6280 u46 46),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z7135 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,Z4454,Z712,Z712⟩,⟨Z1900,(R (R Z5337 u86 86) u90 90),Z1900,Z1900⟩,⟨(R u113 Z2745 113),(R Z6587 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z7330,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3767,(R Z7682 u46 46),Z158⟩,⟨Z979,(R Z4757 u96 96),Z979,Z979⟩,⟨(R u42 Z2145 42),Z5807,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2992,Z6826,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4018,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R Z4975 u90 90),Z1308,Z1308⟩,⟨(R Z2395 u106 106),Z6104,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3177,(R Z7011 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z583,(R Z4244 u84 84),Z583,Z583⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5202 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z6347,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,(R Z7169 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R Z4522 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1934,(R Z5391 u86 86),Z1934,Z1934⟩,⟨(R Z2802 u86 86),(R Z6659 u46 46),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3578,(R Z7384 u46 46),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7481 u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4608,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),(R (R Z5539 u90 90) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,(R Z6700 u46 46),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R (R Z7762 u98 98) u108 108),(R u65 Z232 65)⟩,⟨Z1095,(R Z4850 u96 96),Z1095,Z1095⟩,⟨(R Z2238 u108 108),Z5870,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5043,Z1394,Z1394⟩,⟨(R u104 Z2494 104),Z6160,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R Z7049 u46 46),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),Z4324,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1735 u36 36),(R (R Z5260 u84 84) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3397,Z7226,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z7618 u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5623,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6736,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z275,Z3880,(R (R Z7808 u46 46) u108 108),Z275⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4912,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2313,(R Z6012 u108 108),Z2313,Z2313⟩,⟨Z3101,Z6919,Z3101,Z3101⟩⟩,⟨⟨Z486,(R Z4136 u90 90),Z486,Z486⟩,⟨Z1410,(R Z5085 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2529 113),Z6228,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7110,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4392 u90 90),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5307 u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2706 49),(R (R Z6556 u46 46) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,Z7270,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R Z7655 u108 108),(R u1 Z104 1)⟩,⟨Z940,Z4720,Z940,Z940⟩,⟨Z2109,(R Z5744 u96 96),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6771,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3980,(R (R Z7845 u46 46) u108 108),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R (R Z4941 u86 86) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R Z6978 u46 46),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4200 u84 84) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1480 94),Z5163,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),Z6291,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z7148 u46 46),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4468,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1911,(R (R Z5364 u86 86) u96 96),Z1911,Z1911⟩,⟨Z2767,Z6600,Z2767,Z2767⟩,⟨Z3525,Z7335,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3774,Z7686,Z172⟩,⟨Z986,Z4766,Z986,Z986⟩,⟨(R u42 Z2152 42),Z5814,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6843 u98 98) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4032,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z4982,Z1341,Z1341⟩,⟨(R Z2400 u106 106),Z6121,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7015,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z593,(R Z4268 u86 86),Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5207 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6411 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7176,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4534 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1952 104),(R Z5406 u86 86),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2806,Z6667,Z2806,Z2806⟩,⟨Z3591,(R Z7392 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7568 u98 98),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4616,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R Z5555 u90 90),Z2015,Z2015⟩,⟨(R (R Z2882 u24 24) u40 40),Z6712,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R Z7766 u98 98),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z4874,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2245 42),Z5960,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3071,(R Z6897 u46 46),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z5052,Z1398,Z1398⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R Z7058 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R (R Z5266 u84 84) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),Z6488,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3432,(R Z7234 u46 46),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R Z7628 u46 46),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4686,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2072 104),Z5676,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u49 Z2921 49),Z6747,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z291,Z3884,(R Z7813 u46 46),Z291⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4923 u84 84) u90 90),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2326,Z6027,Z2326,Z2326⟩,⟨Z3112,Z6929,Z3112,Z3112⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4148 u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1414,(R Z5106 u90 90),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z6248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z7115,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4408 u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1879,(R Z5311 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2727 113),(R Z6564 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z7284 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7665,(R u65 Z118 65)⟩,⟨(R Z964 u84 84),Z4732,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),(R Z5750 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,Z6777,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z3992,(R Z7851 u46 46),(R u79 Z344 79)⟩,⟨Z1291,(R Z4949 u86 86),Z1291,Z1291⟩,⟨Z2378,(R Z6083 u108 108),Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R Z6993 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4218 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z6312 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z7159 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4484,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1918,(R (R Z5370 u86 86) u96 96),Z1918,Z1918⟩,⟨Z2774,(R Z6612 u108 108),Z2774,Z2774⟩,⟨Z3542,Z7341,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3800,(R Z7742 u98 98),(R Z188 u84 84)⟩,⟨Z1046,(R (R Z4785 u86 86) u90 90),Z1046,Z1046⟩,⟨(R (R u42 Z2162 42) u46 46),Z5829,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),Z4040,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,(R Z5004 u96 96),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6132 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R Z7027 u46 46) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z603,(R Z4280 u86 86),Z603,Z603⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5229 u84 84) u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),(R Z6432 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7184 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4542 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1959,(R Z5414 u86 86),Z1959,Z1959⟩,⟨(R u63 Z2826 63),(R (R Z6675 u46 46) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R Z7419 u46 46),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32289 ok32289)
