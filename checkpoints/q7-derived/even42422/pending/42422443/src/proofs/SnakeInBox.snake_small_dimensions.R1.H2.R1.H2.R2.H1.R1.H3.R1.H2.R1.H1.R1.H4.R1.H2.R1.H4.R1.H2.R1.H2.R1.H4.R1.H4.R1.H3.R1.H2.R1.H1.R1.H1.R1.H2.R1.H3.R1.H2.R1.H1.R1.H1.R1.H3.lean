import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105563585773596) (lf 90117) (lf 90117)) (node (lf 101166412513444) (lf 801722100888240148) (lf 101166412513444) (lf 101166412513444)) (lf 121510330785941) (lf 3490079)) (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 11006509092) (lf 135802102669491) (lf 135802102669491)) (lf 1008927827197329564) (lf 3309923)) (node (node (lf 954848892909928580) (lf 8855446079352376918102) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 869299194305118368) (lf 15838576688) (lf 869299194305118368) (lf 869299194305118368)) (lf 139104396091627) (lf 14228414548)) (node (node (lf 1319067) (lf 103363220307976) (lf 1319067) (lf 1319067)) (node (lf 7315529741) (lf 129756465823826) (lf 7315529741) (lf 7315529741)) (lf 2072701) (lf 131948911951888))) (node (node (node (lf 1089541) (lf 8043735265026314502172) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 846758099175309332) (lf 61026049810471) (lf 61026049810471)) (lf 1108007568553853078) (lf 3424565)) (node (node (lf 10470137988) (lf 138554572243056) (lf 10470137988) (lf 10470137988)) (node (lf 33539064487979) (lf 129753513033766) (lf 33539064487979) (lf 33539064487979)) (lf 1153045214564941984) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 11006631972) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14295801989) (lf 107764488208452) (lf 14295801989) (lf 14295801989)) (lf 16175194287) (lf 864793393975787578)) (node (node (lf 4362346521) (lf 90169349013516) (lf 4362346521) (lf 4362346521)) (lf 1071978770998018190) (lf 1007711) (lf 10469212184))) (node (node (node (lf 11074183301) (lf 8265069178910537269288) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446953) (lf 801730896981262372) (lf 62126769446953) (lf 62126769446953)) (lf 121510733439131) (lf 3195205)) (node (node (lf 44531361882121) (lf 7822347334334842257472) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 97861903990832) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 116561319460880)) (node (node (lf 33537050976269) (lf 1826896) (lf 33537050976269) (lf 33537050976269)) (node (lf 13289160840) (lf 8117459208518689669180) (lf 13289160840) (lf 13289160840)) (lf 17181843692) (lf 196624)) (node (node (lf 1466531) (lf 7231925394598193938444) (lf 1466531) (lf 1466531)) (lf 102158438020456222141603906) (lf 17248952545) (lf 14227767320))) (node (node (node (lf 7305658333200028598407) (lf 13825065012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 990893084097871908) (lf 33538661834789) (lf 33538661834789)) (lf 8389402717) (lf 3162451)) (node (node (lf 12013756563) (lf 9298122896727891165262) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550138) (lf 12616958000) (lf 138551351550138) (lf 138551351550138)) (lf 16577781927) (lf 138549404860440)) (node (node (lf 103914386137229) (lf 90169080578056) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173196812426) (lf 129755526299716) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880247) (lf 11677319184)) (node (node (lf 100616656707719) (lf 111060070252556) (lf 100616656707719) (lf 100616656707719)) (lf 1744981) (lf 3490065) (lf 963875879145439256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857237147676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 81369229557780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 120960574963860) (lf 3227941)) (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 846767993437683750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 794719) (lf 3482023)) (node (node (lf 116558702747780) (lf 9298167939321234718810) (lf 116558702747780) (lf 116558702747780)) (node (lf 1153027620231119008) (lf 7231970451485188653106) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 138554573168874) (lf 15033720928)) (node (node (lf 1826977) (lf 9127460872) (lf 1826977) (lf 1826977)) (lf 7315628045) (lf 139105067180221) (lf 963883575726948368))) (node (node (node (lf 4630585349) (lf 8043744272225569259548) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 8117450179329202356244) (lf 855780147877691534) (lf 855780147877691534)) (lf 6510272537) (lf 3506487)) (node (node (lf 3154255887) (lf 8265006131814288850990) (lf 3154255887) (lf 3154255887)) (node (lf 67623924883483) (lf 6936777505910978658346) (lf 67623924883483) (lf 67623924883483)) (lf 1892581) (lf 3383707)) (node (node (lf 6107144219) (lf 1507423) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 111063023091786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040911023) (lf 1080969474624847936)) (node (node (lf 6510092321) (lf 765688905688498188) (lf 6510092321) (lf 6510092321)) (lf 5436465169) (lf 2105583) (lf 1080949679992307736))) (node (node (node (lf 2617319431) (lf 9298140890235679752232) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333678120) (lf 909817289648767012) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8191345281055680184474) (lf 3162439)) (node (node (lf 82209907429036952849072140) (lf 8043744292016778559552) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064504349) (lf 107764488110128) (lf 33539064504349) (lf 33539064504349)) (lf 7315693605) (lf 1335320)) (node (node (lf 85835946946058649289785356) (lf 14967079004) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 990895278289190972) (lf 1663051) (lf 1663051)) (lf 16577880275) (lf 117653515730960)) (node (node (lf 88255274414891845003001860) (lf 101164465651724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 120410953392339) (lf 3162371) (lf 16107044888))) (node (node (node (lf 22541666230281) (lf 16107044916) (lf 22541666230281) (lf 22541666230281)) (node (lf 3557187605) (lf 846766895268331556) (lf 3557187605) (lf 3557187605)) (lf 6241820701) (lf 3342675)) (node (node (lf 29139004497941) (lf 9298239990318203011150) (lf 29139004497941) (lf 29139004497941)) (node (lf 516151) (lf 13153894448) (lf 516151) (lf 516151)) (lf 16040960235) (lf 11275624488)) (node (node (lf 6936696433977169445004) (lf 801715503818473480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436432397) (lf 129755660517446) (lf 5436432397) (lf 5436432397)) (lf 1112522164304265398) (lf 12885426192)) (node (node (lf 8486285992611741450374) (lf 1062926485121794060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6241820755) (lf 3293461) (lf 1008919572671741976)))) (node (node (node (node (lf 1335429) (lf 864776894657495068) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 6936777493816350752788) (lf 837765199679471754) (lf 837765199679471754)) (lf 1761367) (lf 3162407)) (node (node (lf 7453250302387237781643) (lf 138552693194836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 6936777503711955402790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843423) (lf 3277173)) (node (node (lf 5838921751) (lf 846753702135431180) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 8707746006181656166450) (lf 680003) (lf 680003)) (lf 7584211051) (lf 16107724912)) (node (node (lf 1564815) (lf 828743704692031500) (lf 1564815) (lf 1564815)) (lf 100949364644900102929465414) (lf 141304224522429) (lf 1080980466318344208))) (node (node (node (lf 4630814725) (lf 95668786282536) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 8117513229723985657876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 696345) (lf 3350935)) (node (node (lf 13892706443) (lf 8855401021365870575662) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 107763548586026) (lf 103916399583387) (lf 103916399583387)) (lf 1876131) (lf 3539327)) (node (node (lf 12550643867) (lf 13154115652) (lf 12550643867) (lf 12550643867)) (node (lf 13893165191) (lf 120958627840080) (lf 13893165191) (lf 13893165191)) (lf 62129722499121) (lf 1080977171206242382)) (node (node (lf 123158188531868) (lf 101164465389580) (lf 123158188531868) (lf 123158188531868)) (lf 7584096337) (lf 2056431) (lf 1008898681950502936))) (node (node (node (lf 10134560903) (lf 102266258800686) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 1062939679261065252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810525) (lf 3293515)) (node (node (lf 3422724115) (lf 7896161339924160348238) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 1507376) (lf 68723839311925) (lf 68723839311925)) (lf 15906676933) (lf 100066497314840)) (node (node (lf 85837127663781805736230924) (lf 828739306377019400) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 129754989428796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16309182643) (lf 85765396856848)) (node (node (lf 125355601207458) (lf 846753701128798220) (lf 125355601207458) (lf 125355601207458)) (lf 120410819158163) (lf 3293443) (lf 981880382318559256))) (node (node (node (lf 11342520453) (lf 105565599039546) (lf 11342520453) (lf 11342520453)) (node (lf 11363464594523139899412) (lf 882795692287361060) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709890977949) (lf 3318163)) (node (node (lf 46732801187861) (lf 9298122900026426048596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564855) (lf 13556596784) (lf 1564855) (lf 1564855)) (lf 16040943819) (lf 1134999476013858856)) (node (node (lf 8117414155484147122316) (lf 9127198728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7315628107) (lf 115462277578826) (lf 7315628107) (lf 7315628107)) (lf 16980599027) (lf 14630469648)) (node (node (lf 26940786663461) (lf 738671705970737172) (lf 26940786663461) (lf 26940786663461)) (lf 761941) (lf 3490073) (lf 981902372551442456)))) (node (node (node (node (lf 1204363) (lf 8265006121918684200988) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 101165002522644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 118211661586583) (lf 3244337)) (node (node (lf 85771370446980) (lf 131956025983066) (lf 85771370446980) (lf 85771370446980)) (node (lf 12886417590) (lf 103365233573926) (lf 12886417590) (lf 12886417590)) (lf 1843297) (lf 3187075)) (node (node (lf 14429642887) (lf 990873288258060308) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 129754318340146) (lf 1728707) (lf 1728707)) (lf 7449731119) (lf 113260637044788)) (node (node (lf 2214830097) (lf 738667307924226060) (lf 2214830097) (lf 2214830097)) (lf 131405532717199) (lf 1153060609606779068) (lf 1080981565829988368))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622097) (lf 6936723459416915230756) (lf 35737416622097) (lf 35737416622097)) (lf 51133398278219) (lf 3506497)) (node (node (lf 26939175854093) (lf 1008923970718318644) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150620029098) (lf 101167015542832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990891) (lf 10939170832)) (node (node (lf 12550627467) (lf 13557555274) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 15839199340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140753663541484) (lf 1008926174237950042)) (node (node (lf 417827) (lf 76971183046668) (lf 417827) (lf 417827)) (lf 63228026200147) (lf 9445859000902036996286) (lf 12214255640))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 8117369123332002562084) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8389369947) (lf 3440975)) (node (node (lf 10403094675) (lf 9298113889528636407886) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 909830483788398640) (lf 139101174472891) (lf 139101174472891)) (lf 1892455) (lf 117658683621400)) (node (node (lf 88521223348365) (lf 76974940848136) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768011) (lf 990899676335702084) (lf 129207314768011) (lf 129207314768011)) (lf 696373) (lf 927833887449874448)) (node (node (lf 88859811084653856798556166) (lf 107761535320076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8043744303020015894674) (lf 3211529) (lf 117653515960344))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (node (lf 1396149973036711958) (lf 111061680865316) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 139103322218709) (lf 3473761)) (node (node (lf 83418980840616371656237060) (lf 9298239993616737894484) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11806208975238779502624) (lf 655408) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1941613) (lf 12483584058)) (node (node (lf 221199) (lf 101164197216264) (lf 221199) (lf 221199)) (node (lf 7315529797) (lf 1062964968028782672) (lf 7315529797) (lf 7315529797)) (lf 16846315739) (lf 963865983540641808)) (node (node (lf 101716168335525) (lf 738671708118220820) (lf 101716168335525) (lf 101716168335525)) (lf 6241820741) (lf 3490077) (lf 92369446043676))))) (node (node (node (node (node (lf 155653) (lf 113260167282716) (lf 155653) (lf 155653)) (node (lf 92919873962120) (lf 101165002260500) (lf 92919873962120) (lf 92919873962120)) (lf 117112149942421) (lf 3522847)) (node (node (lf 11476770955) (lf 123158187999296) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 1062939679261327396) (lf 101717107859607) (lf 101717107859607)) (lf 1135030266232520860) (lf 3178861)) (node (node (lf 116558702747794) (lf 9298167937122211463254) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231151800) (lf 846777896961278002) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091621) (lf 14362632278)) (node (node (lf 1319063) (lf 107761266884616) (lf 1319063) (lf 1319063)) (node (lf 7315628101) (lf 129757136912476) (lf 7315628101) (lf 7315628101)) (lf 8389500989) (lf 963875879145439248))) (node (node (node (lf 872488965) (lf 8265096193911231774748) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 8117414150532183326740) (lf 131403384971431) (lf 131403384971431)) (lf 9076798001593970114710) (lf 3359031)) (node (node (lf 1171471) (lf 1008901980485484590) (lf 1171471) (lf 1171471)) (node (lf 32439015923739) (lf 846770192460939306) (lf 32439015923739) (lf 32439015923739)) (lf 1153045214564941984) (lf 3506557)) (node (node (lf 1269787) (lf 11140849702) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 945863686236028996) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943823) (lf 1008908582051905594)) (node (node (lf 6509830169) (lf 8707601870102859120652) (lf 6509830169) (lf 6509830169)) (lf 8781650092016033906830) (lf 1720442135247568958) (lf 85765396856856))) (node (node (node (lf 13221666949) (lf 8265096200508301541416) (lf 13221666949) (lf 13221666949)) (node (lf 62125695639569) (lf 101166076002340) (lf 62125695639569) (lf 62125695639569)) (lf 121510733373595) (lf 3260741)) (node (node (lf 44533509398541) (lf 8043708263219759530048) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738222026805) (lf 990889780730806320) (lf 35738222026805) (lf 35738222026805)) (lf 1876069) (lf 123156241842192)) (node (node (lf 51129237020685) (lf 14093639762) (lf 51129237020685) (lf 51129237020685)) (node (lf 13289160840) (lf 8117477222917199183932) (lf 13289160840) (lf 13289160840)) (lf 942163) (lf 3489857552)) (node (node (lf 1351717) (lf 97865930522636) (lf 1351717) (lf 1351717)) (lf 102157552558725185994768402) (lf 17248952513) (lf 14362001432))) (node (node (node (lf 1122313) (lf 14227767348) (lf 1122313) (lf 1122313)) (node (lf 4094074931) (lf 12349374500) (lf 4094074931) (lf 4094074931)) (lf 6510321693) (lf 3195219)) (node (node (lf 14161436819) (lf 8265123242996786741326) (lf 14161436819) (lf 14161436819)) (node (lf 138551351550108) (lf 909834881834975280) (lf 138551351550108) (lf 138551351550108)) (lf 15503777959) (lf 10940022812)) (node (node (lf 121506572181645) (lf 91268592222216) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432453) (lf 111063962566726) (lf 5436432453) (lf 5436432453)) (lf 16577781975) (lf 426000)) (node (node (lf 127005875314855) (lf 8707773006888699510796) (lf 127005875314855) (lf 127005875314855)) (lf 5704933445) (lf 3522833) (lf 1008911876090232856)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 945837291111579668) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 117112082825364) (lf 3260709)) (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 91264834207782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 778331) (lf 3506545)) (node (node (lf 1237015) (lf 9127583752) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 846774591849726002) (lf 565315) (lf 565315)) (lf 138554371817700) (lf 15033172035)) (node (node (lf 1269911) (lf 1062924286098538504) (lf 1269911) (lf 1269911)) (lf 12249124504285802479628) (lf 139105067049149) (lf 981897974504865808))) (node (node (node (lf 2483134469) (lf 8265123215508996046876) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 111060607123476) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 712729) (lf 3522871)) (node (node (lf 5301739535) (lf 8043708253324154880046) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 801734197529428010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925349) (lf 3408255)) (node (node (lf 6107389979) (lf 12617244732) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 990902981044699210) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040714415) (lf 981897979403911246)) (node (node (lf 12953329821) (lf 765688907835981836) (lf 12953329821) (lf 12953329821)) (lf 62128917192783) (lf 2105567) (lf 11274616856))) (node (node (node (lf 4764803079) (lf 8855446054063609479208) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 90165322580004) (lf 1466419) (lf 1466419)) (lf 9224371956933029675162) (lf 3211591)) (node (node (lf 82209907429036952849072136) (lf 8265105220901695832128) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 68723570860085) (lf 111063023042608) (lf 68723570860085) (lf 68723570860085)) (lf 827461) (lf 548888)) (node (node (lf 85837127537679366701088780) (lf 1062970465587028060) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6107553867) (lf 12617121852) (lf 6107553867) (lf 6107553867)) (lf 16577880243) (lf 123151744958480)) (node (node (lf 10773348927598900822020) (lf 990893082487259148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 133605092925651) (lf 3187075) (lf 16912449560))) (node (node (node (lf 9740061023700435124228) (lf 16912449588) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094074917) (lf 8117414159328276348964) (lf 4094074917) (lf 4094074917)) (lf 8389369885) (lf 3424599)) (node (node (lf 46731190542357) (lf 8043744303011894837332) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 1062957271447273520) (lf 516143) (lf 516143)) (lf 16846266603) (lf 783718705078321192)) (node (node (lf 8117288054694580748428) (lf 101164196954120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6241738821) (lf 990902974870585418) (lf 6241738821) (lf 6241738821)) (lf 8389615707) (lf 13825064976)) (node (node (lf 8486322021408760414342) (lf 115458116829196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5704933445) (lf 3326229) (lf 1080977167783411736)))) (node (node (node (node (lf 1138823) (lf 1008892084880834588) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 801722102901522452) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5839151175) (lf 3162411)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (node (lf 106115288719529) (lf 12349390886) (lf 106115288719529) (lf 106115288719529)) (lf 1827035) (lf 3309941)) (node (node (lf 12282159251) (lf 9396019212) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 8707773027779420438578) (lf 1614019) (lf 1614019)) (lf 7584211047) (lf 16912769148)) (node (node (lf 8191210140627507527822) (lf 6936642381429482881036) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 100949364644900102929465358) (lf 139104127525053) (lf 1135023662652096528))) (node (node (node (lf 9463472261) (lf 11274715176) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 129752305074196) (lf 35737416622121) (lf 35737416622121)) (lf 794649) (lf 3375425)) (node (node (lf 11745222791) (lf 8855446057362144362542) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 990885382684540970) (lf 102816351084699) (lf 102816351084699)) (lf 1925351) (lf 92369915805712)) (node (node (lf 14698127515) (lf 14966882372) (lf 14698127515) (lf 14698127515)) (node (lf 15503909063) (lf 1507408) (lf 15503909063) (lf 15503909063)) (lf 1657386792662171728) (lf 1008922875703066708)) (node (node (lf 303139) (lf 846753699786522636) (lf 303139) (lf 303139)) (lf 6510223377) (lf 2023663) (lf 1080956277062172696))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 828760198977306660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6510321755) (lf 3342667)) (node (node (lf 5570207763) (lf 8043735292514105196622) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 129754720993328) (lf 68723839311901) (lf 68723839311901)) (lf 15906676901) (lf 102265520603160)) (node (node (lf 86322065875085) (lf 6936606350433440595976) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 909834882237677636) (lf 129207314800843) (lf 129207314800843)) (lf 1126035163082014898) (lf 954848888546885648)) (node (node (lf 1026913085091496068) (lf 103363488743436) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 133605361377491) (lf 3318163) (lf 1008901980485435416))) (node (node (node (lf 92368171745412) (lf 116560715481146) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 107763145932836) (lf 1499191) (lf 1499191)) (lf 139103053766869) (lf 3375457)) (node (node (lf 83418980840616371656237074) (lf 8265123246295321624660) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564847) (lf 1062960569982206000) (lf 1564847) (lf 1564847)) (lf 16846250187) (lf 11678277678)) (node (node (lf 8117414157133615890572) (lf 97865662087176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6241738765) (lf 120959835799626) (lf 6241738765) (lf 6241738765)) (lf 16980599019) (lf 15033171984)) (node (node (lf 22542605918217) (lf 6567779561946705330196) (lf 22542605918217) (lf 22542605918217)) (lf 696389) (lf 3375389) (lf 1008923970718318616)))) (node (node (node (node (lf 1335435) (lf 7822347314543632957468) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 12349243412) (lf 1433647) (lf 1433647)) (lf 1108007568553951430) (lf 3162419)) (node (node (lf 9463480452) (lf 138553095848026) (lf 9463480452) (lf 9463480452)) (node (lf 12416630952) (lf 107763280150566) (lf 12416630952) (lf 12416630952)) (lf 12986944728738600452128) (lf 3219847)) (node (node (lf 14429905047) (lf 9932890132) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 103366441697340) (lf 1613893) (lf 1613893)) (lf 16175194347) (lf 123156241842228)) (node (node (lf 4362346525) (lf 7231862344203410636812) (lf 4362346525) (lf 4362346525)) (lf 1071978770998051014) (lf 9445872513899808129212) (lf 1135024762163740688))) (node (node (node (lf 10000375941) (lf 131952670539816) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446959) (lf 91270471270436) (lf 62126769446959) (lf 62126769446959)) (lf 67626206978075) (lf 3522881)) (node (node (lf 26939175854089) (lf 1080981565829988404) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227824150620029082) (lf 846774590507466800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925283) (lf 105564055535632)) (node (node (lf 14698111115) (lf 13556768842) (lf 14698111115) (lf 14698111115)) (node (lf 13356277897) (lf 7453367414664683094076) (lf 13356277897) (lf 13356277897)) (lf 16175186156) (lf 1080987066810892384)) (node (node (lf 1351843) (lf 990868890009862156) (lf 1351843) (lf 1351843)) (lf 50033483997203) (lf 17249050865) (lf 12482723864))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 97867541135396) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6241869853) (lf 3457359)) (node (node (lf 12013707411) (lf 8043744299713359953998) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 103359462211632) (lf 139100906021021) (lf 139100906021021)) (lf 6912794663) (lf 117660831105048)) (node (node (lf 103914654638229) (lf 8707493781512778776584) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053962173398212802) (lf 13153992772) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8389304373) (lf 963862685005709328)) (node (node (lf 100617059377319) (lf 8707745985290935238668) (lf 100617059377319) (lf 100617059377319)) (lf 8929188018558074372242) (lf 3293449) (lf 123151745187864))) (node (node (node (lf 5033385995) (lf 113262583201856) (lf 5033385995) (lf 5033385995)) (node (lf 1396149973036613654) (lf 8707773020082839044132) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 123709890928797) (lf 3490145)) (node (node (lf 117108525670547) (lf 8265123247394833252438) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 129749620490288) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7584194667) (lf 12886237248)) (node (node (lf 778267) (lf 12349145096) (lf 778267) (lf 778267)) (node (lf 5436383245) (lf 14764703824) (lf 5436383245) (lf 5436383245)) (lf 16846315707) (lf 1008901980485435408)) (node (node (lf 92919941079177) (lf 90169885884436) (lf 92919941079177) (lf 92919941079177)) (lf 6241820693) (lf 3522845) (lf 95667980976156))))) (node (node (node (node (node (lf 155655) (lf 116558702215196) (lf 155655) (lf 155655)) (node (lf 101166412513416) (lf 846758097833033748) (lf 101166412513416) (lf 101166412513416)) (lf 121510330671253) (lf 3178789)) (node (node (lf 13624254603) (lf 131954281152576) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 129753378816036) (lf 135802102669479) (lf 135802102669479)) (lf 1135030266232471708) (lf 3285391)) (node (node (lf 116558232961156) (lf 9298239994716249522262) (lf 116558232961156) (lf 116558232961156)) (node (lf 9445602264933595545760) (lf 101167015788594) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1135039063399416036) (lf 14631067738)) (node (node (lf 1319055) (lf 111059801817096) (lf 1319055) (lf 1319055)) (lf 6241689613) (lf 14020088513050138345532) (lf 1008911876090232848))) (node (node (node (lf 1409359877) (lf 8855392004271011168284) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 8707709960891962720276) (lf 131403384971407) (lf 131403384971407)) (lf 712789) (lf 3408183)) (node (node (lf 1140973579) (lf 7822284274044454305838) (lf 1140973579) (lf 1140973579)) (node (lf 67623924949035) (lf 93463857463338) (lf 67623924949035) (lf 67623924949035)) (lf 140752589668512) (lf 3539325)) (node (node (lf 1946378259) (lf 103360468844592) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 990899682509815876) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 927847087293972544)) (node (node (lf 4362346513) (lf 747674509326467084) (lf 4362346513) (lf 4362346513)) (lf 6510223439) (lf 2105595) (lf 864776894657298456))) (node (node (node (lf 13221798021) (lf 8265105207707556298792) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446929) (lf 846766893926055972) (lf 62126769446929) (lf 62126769446929)) (lf 120410684874907) (lf 3293509)) (node (node (lf 44533509398537) (lf 7896161332227578953792) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738222026781) (lf 11945787440) (lf 35738222026781) (lf 35738222026781)) (lf 893029) (lf 131952334995472)) (node (node (lf 51131384569877) (lf 14966997074) (lf 51131384569877) (lf 51131384569877)) (node (lf 1622152) (lf 111063291478076) (lf 1622152) (lf 1622152)) (lf 942131) (lf 113254932348944)) (node (node (lf 10773348927599102173218) (lf 882806691430170636) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 102158438002440724053245970) (lf 17248821441) (lf 14630469656))) (node (node (node (lf 13745036271623) (lf 14630469684) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140480991253) (lf 1062950678135930916) (lf 29140480991253) (lf 29140480991253)) (lf 68725987057693) (lf 3277139)) (node (node (lf 7748434236364146507923) (lf 8855419053356566134862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 107757508788272) (lf 532543) (lf 532543)) (lf 7315742763) (lf 89620667072540)) (node (node (lf 121508719730837) (lf 765686708812726280) (lf 121508719730837) (lf 121508719730837)) (node (lf 6241787979) (lf 13288210502) (lf 6241787979) (lf 6241787979)) (lf 16577781943) (lf 12214255632)) (node (node (lf 100617059360903) (lf 990868890010124300) (lf 100617059360903) (lf 100617059360903)) (lf 696403) (lf 3178773) (lf 1080969471201902616)))) (node (node (node (node (lf 1138821) (lf 131951865233436) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 990873288056373268) (lf 102816082649227) (lf 102816082649227)) (lf 990909030104334484) (lf 3309861)) (node (node (lf 13624369291) (lf 123159530176596) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 11140464678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778327) (lf 3539313)) (node (node (lf 3691192343) (lf 14966390792) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 8117414167024857743410) (lf 581699) (lf 581699)) (lf 138554573168868) (lf 15033983072)) (node (node (lf 1269903) (lf 129751499767816) (lf 1269903) (lf 1269903)) (lf 12249124504285802430476) (lf 141304224653533) (lf 1135020364117164048))) (node (node (node (lf 2483200005) (lf 9298140883638609985564) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 990873288056635412) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 794709) (lf 3391803)) (node (node (lf 5301985295) (lf 8855392014166615818286) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648939) (lf 101166478917674) (lf 103916399648939) (lf 103916399648939)) (lf 1990885) (lf 3473791)) (node (node (lf 10537361555) (lf 945863680263340100) (lf 10537361555) (lf 10537361555)) (node (lf 14430101703) (lf 13557497930) (lf 14430101703) (lf 14430101703)) (lf 8855513644349823500462) (lf 1008919577168183374)) (node (node (lf 15100813469) (lf 93467883945996) (lf 15100813469) (lf 15100813469)) (lf 53331750412305) (lf 2105535) (lf 92362466721816))) (node (node (node (lf 4765048839) (lf 9298167911833444024360) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 990882084149395492) (lf 32439284441139) (lf 32439284441139)) (lf 9224371956933029609626) (lf 3260743)) (node (node (lf 82209907429036952849055752) (lf 8855401031261475225664) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 68723570860061) (lf 12348686384) (lf 68723570860061) (lf 68723570860061)) (lf 827429) (lf 1597464)) (node (node (lf 85837127663781805736280084) (lf 15838576735) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7181295691) (lf 8117513251714218213436) (lf 7181295691) (lf 7181295691)) (lf 16846315731) (lf 131948911722512)) (node (node (lf 125905424130181) (lf 12349177868) (lf 125905424130181) (lf 125905424130181)) (lf 118211795902611) (lf 3219847) (lf 95661001654296))) (node (node (node (lf 9740061028098481635332) (lf 123157516910646) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094074901) (lf 103365099356196) (lf 4094074901) (lf 4094074901)) (lf 123709890978005) (lf 3178841)) (node (node (lf 46732801155093) (lf 8265105231896812109908) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581247) (lf 111056043720752) (lf 1581247) (lf 1581247)) (lf 15906726091) (lf 864783498371137576)) (node (node (lf 8117414157133615939732) (lf 846751500763267080) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7315480645) (lf 13556645962) (lf 7315480645) (lf 7315480645)) (lf 8389615675) (lf 14227767312)) (node (node (lf 8486322024707295297670) (lf 120955675049996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5704933397) (lf 3375385) (lf 1135020364117164056)))) (node (node (node (node (lf 1204359) (lf 1080949679992504348) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 97866467393556) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 12617996332616565440534) (lf 3244331)) (node (node (lf 1946296333) (lf 131955757547606) (lf 1946296333) (lf 1946296333)) (node (lf 105565532897448) (lf 7453331373773036159014) (lf 105565532897448) (lf 105565532897448)) (lf 1827031) (lf 3252619)) (node (node (lf 14429642899) (lf 14966423564) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 990889780731052082) (lf 1630403) (lf 1630403)) (lf 7584211023) (lf 1080959579020197934)) (node (node (lf 1318945) (lf 666609716033650700) (lf 1318945) (lf 1318945)) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 981902372551442448))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (node (lf 26941189333009) (lf 747687701318516772) (lf 26941189333009) (lf 26941189333009)) (lf 1549291054145634328) (lf 3408193)) (node (node (lf 13892706439) (lf 954868679756480564) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 11409162282) (lf 138001260109995) (lf 138001260109995)) (lf 1990887) (lf 1335312)) (node (node (lf 12550627475) (lf 13288333382) (lf 12550627475) (lf 12550627475)) (node (lf 14430036103) (lf 129754720993360) (lf 14430036103) (lf 14430036103)) (lf 13577312605488510795824) (lf 1008923975214694486)) (node (node (lf 319523) (lf 882782497342357516) (lf 319523) (lf 319523)) (lf 7583965201) (lf 1958111) (lf 11677319192))) (node (node (node (lf 13355786375) (lf 116559910174766) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 6936777502612443775012) (lf 102816619585683) (lf 102816619585683)) (lf 68725987057755) (lf 3391821)) (node (node (lf 5570453523) (lf 8265096221399022469198) (lf 5570453523) (lf 5570453523)) (node (lf 68723570810909) (lf 882808885621522480) (lf 68723570810909) (lf 68723570810909)) (lf 15369543845) (lf 105564055535640)) (node (node (lf 103914386186389) (lf 7231754255613330292744) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416439435) (lf 111063828348996) (lf 120410416439435) (lf 120410416439435)) (lf 1024085) (lf 963856087935844368)) (node (node (lf 125355399856260) (lf 7453367388276404027404) (lf 125355399856260) (lf 125355399856260)) (lf 120410953375891) (lf 3326211) (lf 1080959575597105176))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 8707745998485074772004) (lf 30239992635415) (lf 30239992635415)) (lf 121510733455517) (lf 3408225)) (node (node (lf 83418980840614172431630340) (lf 8855446078252865290324) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581121) (lf 115454224498736) (lf 1581121) (lf 1581121)) (lf 16846250155) (lf 1335348)) (node (node (lf 778273) (lf 882806691161735176) (lf 778273) (lf 778273)) (node (lf 7315480589) (lf 129755928952906) (lf 7315480589) (lf 7315480589)) (lf 16980599003) (lf 16107044880)) (node (node (lf 26940786663433) (lf 828752501322055700) (lf 26940786663433) (lf 26940786663433)) (lf 5704818709) (lf 3391773) (lf 1080981565829988376)))) (node (node (node (node (lf 1335443) (lf 8043708243428550230044) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 7231970434992514236436) (lf 26941189349415) (lf 26941189349415)) (lf 999917328870719638) (lf 3227955)) (node (node (lf 10470137994) (lf 131956428636256) (lf 10470137994) (lf 10470137994)) (node (lf 105565532897448) (lf 11140726822) (lf 105565532897448) (lf 105565532897448)) (lf 140752589668572) (lf 3375485)) (node (node (lf 963870385950048390) (lf 14966489108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910645915652) (lf 12617973820) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194343) (lf 1008906383028650038)) (node (node (lf 6509830173) (lf 7453223273088327909388) (lf 6509830173) (lf 6509830173)) (lf 999912930287337614) (lf 1139548160517701820) (lf 1008926169741606928))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688721) (lf 828755800930730020) (lf 62125695688721) (lf 62125695688721)) (lf 104576584825608357357895706) (lf 3547567)) (node (node (lf 44531361898505) (lf 1008926169741606964) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150619963546) (lf 882803388063301680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990851) (lf 113260637044752)) (node (node (lf 14698373275) (lf 14966931530) (lf 14698373275) (lf 14698373275)) (node (lf 1622212) (lf 8117450201319434911804) (lf 1622212) (lf 1622212)) (lf 140753663541484) (lf 1135030262339436640)) (node (node (lf 1368227) (lf 9395634188) (lf 1368227) (lf 1368227)) (lf 63227623530515) (lf 17249050849) (lf 12885426200))) (node (node (node (lf 13355901063) (lf 12482723892) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 846777896021753892) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 68725718605853) (lf 3490127)) (node (node (lf 14161191059) (lf 8265105228598277226574) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472861) (lf 945859281344233520) (lf 139101174472861) (lf 139101174472861)) (lf 16040911047) (lf 123156241842200)) (node (node (lf 103914654638221) (lf 81372987424776) (lf 103914654638221) (lf 103914654638221)) (node (lf 981897982089117834) (lf 1062957271447371844) (lf 981897982089117834) (lf 981897982089117834)) (lf 13724936099872574701620) (lf 1008898681950502928)) (node (node (lf 96218610196615) (lf 108861046964236) (lf 96218610196615) (lf 96218610196615)) (lf 8929206032956583854226) (lf 3440913) (lf 131948911951896))) (node (node (node (lf 5033517067) (lf 116561118134336) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 945846087204864036) (lf 101717107957927) (lf 101717107957927)) (lf 139103322218653) (lf 3514795)) (node (node (lf 117108525670533) (lf 8855419057754612645974) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171361) (lf 990907372917112880) (lf 106115557171361) (lf 106115557171361)) (lf 8389533805) (lf 13087801408)) (node (node (lf 188431) (lf 1062950676256882696) (lf 188431) (lf 188431)) (node (lf 7315628113) (lf 1062970465587003472) (lf 7315628113) (lf 7315628113)) (lf 16846250203) (lf 116553870114832)) (node (node (lf 101716168335497) (lf 6936723450620822208532) (lf 101716168335497) (lf 101716168335497)) (lf 5704818709) (lf 3359007) (lf 10469408796))))) (node (node (node (node (node (lf 155659) (lf 117658213859356) (lf 155659) (lf 155659)) (node (lf 101166412497032) (lf 882786895388868628) (lf 101166412497032) (lf 101166412497032)) (lf 120960574963908) (lf 3195173)) (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 801731996492890150) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3457393)) (node (node (lf 954848892909928580) (lf 8855446081551400173658) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151776) (lf 990893085037396018) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 131957302051044) (lf 15033172003)) (node (node (lf 1564833) (lf 990866690986868744) (lf 1564833) (lf 1564833)) (lf 7315431437) (lf 139105067180253) (lf 954876376337989648))) (node (node (node (lf 2483101701) (lf 9298113862040845713436) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 7748515297854340235284) (lf 131403384938639) (lf 131403384938639)) (lf 794711) (lf 3424567)) (node (node (lf 1140973575) (lf 7896071250339426730030) (lf 1140973575) (lf 1140973575)) (node (lf 67623924949019) (lf 828760199379959850) (lf 67623924949019) (lf 67623924949019)) (lf 106994141370981130044981282) (lf 3359103)) (node (node (lf 3959660571) (lf 1564856) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504854511682) (lf 1062957276547874884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040911055) (lf 1008911880586788928)) (node (node (lf 6509830161) (lf 91268860657676) (lf 6509830161) (lf 6509830161)) (lf 7583965263) (lf 2105591) (lf 1008892084880637976))) (node (node (node (lf 7231862348606289805445) (lf 8265123222106065813544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11215908654132681310224) (lf 882795691481890852) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 9224371956933029675210) (lf 3342661)) (node (node (lf 82209907356971112272592904) (lf 8855392024062220468288) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 68723839311931) (lf 103366441533488) (lf 68723839311931) (lf 68723839311931)) (lf 7315693637) (lf 286744)) (node (node (lf 51131384569869) (lf 14764728412) (lf 51131384569869) (lf 51131384569869)) (node (lf 1605768) (lf 8707773033276978577468) (lf 1605768) (lf 1605768)) (lf 7718199347) (lf 116553869885456)) (node (node (lf 10773348921001831055364) (lf 909828289194442764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 102158438020455122562727954) (lf 1157563658807279808) (lf 15033171992))) (node (node (node (lf 13745036271621) (lf 15033172020) (lf 13745036271621) (lf 13745036271621)) (node (lf 3557187621) (lf 7231970443788607258660) (lf 3557187621) (lf 3557187621)) (lf 8389369941) (lf 3293523)) (node (node (lf 29139004465171) (lf 9298140911126400680014) (lf 29139004465171) (lf 29139004465171)) (node (lf 516155) (lf 990899676335603760) (lf 516155) (lf 516155)) (lf 7181262891) (lf 927831143905607708)) (node (node (lf 121508719730829) (lf 93467615510536) (lf 121508719730829) (lf 121508719730829)) (node (lf 7315529803) (lf 1062958370958999622) (lf 7315529803) (lf 7315529803)) (lf 16577650871) (lf 12482723856)) (node (node (lf 6715398561535624495238) (lf 9395896332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5704933397) (lf 3277077) (lf 981897974504865816)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9932505108) (lf 129205167055019) (lf 129205167055019)) (lf 120960574849172) (lf 3326245)) (node (node (lf 13624500363) (lf 131955623329876) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 828760199111524390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778319) (lf 3178869)) (node (node (lf 5838675991) (lf 666609717040283660) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 882803388868755506) (lf 614467) (lf 614467)) (lf 1957999) (lf 16107462768)) (node (node (lf 1237135) (lf 666609713886167052) (lf 1237135) (lf 1237135)) (lf 1695823) (lf 141304224653501) (lf 963886874261880848))) (node (node (node (lf 4630683653) (lf 9298167905236374257692) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 9932767252) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510256153) (lf 3522875)) (node (node (lf 11745222795) (lf 8265105211006091182126) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 7453331375972059414570) (lf 103916399648923) (lf 103916399648923)) (lf 1876163) (lf 3506559)) (node (node (lf 10537361547) (lf 990899676537126980) (lf 10537361547) (lf 10537361547)) (node (lf 15503843527) (lf 1062960575082758218) (lf 15503843527) (lf 15503843527)) (lf 1974385) (lf 1008919579315667022)) (node (node (lf 15101075617) (lf 801717702841729036) (lf 15101075617) (lf 15101075617)) (lf 62127843434513) (lf 2056439) (lf 963862685005709336))) (node (node (node (lf 9597689991) (lf 11677368366) (lf 9597689991) (lf 9597689991)) (node (lf 63225610018867) (lf 11006246948) (lf 63225610018867) (lf 63225610018867)) (lf 9224371956382669815962) (lf 3162443)) (node (node (lf 1204243) (lf 8855446067257749012544) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 120958627840048) (lf 35738221977629) (lf 35738221977629)) (lf 6778560549) (lf 10939170840)) (node (node (lf 85837127663781805736280076) (lf 15839518828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5302214667) (lf 8707854098070271393852) (lf 5302214667) (lf 5302214667)) (lf 16846315699) (lf 10469212176)) (node (node (lf 92370051022980) (lf 1062950676525318156) (lf 92370051022980) (lf 92370051022980)) (lf 133605361361107) (lf 3285391) (lf 963865983540641816))) (node (node (node (lf 11342520455) (lf 131953610063926) (lf 11342520455) (lf 11342520455)) (node (lf 3557072917) (lf 7453367401470543560740) (lf 3557072917) (lf 3557072917)) (lf 139103322218715) (lf 3490139)) (node (node (lf 29139004465157) (lf 8855401042256591503444) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564859) (lf 990902974870536240) (lf 1564859) (lf 1564859)) (lf 15906726059) (lf 1080956280485314600)) (node (node (lf 8117414157133615939724) (lf 990866690986606600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730061) (lf 1062960569982255178) (lf 5033730061) (lf 5033730061)) (lf 8255135803) (lf 14362001424)) (node (node (lf 1384489) (lf 129751768203276) (lf 1384489) (lf 1384489)) (lf 6241820741) (lf 3424537) (lf 1080980466318344216)))) (node (node (node (node (lf 1335431) (lf 7822284264148849655836) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 846777894948012052) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 135804116164807) (lf 3211569)) (node (node (lf 85771370446980) (lf 123159932829786) (lf 85771370446980) (lf 85771370446980)) (node (lf 105565532897448) (lf 8117414160427787976742) (lf 105565532897448) (lf 105565532897448)) (lf 1827023) (lf 3449251)) (node (node (lf 12282159239) (lf 945837291984273428) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 11946033202) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 105564055535668)) (node (node (lf 2214830105) (lf 81373255860236) (lf 2214830105) (lf 2214830105)) (lf 131405532717255) (lf 1153060609606910140) (lf 1008923970718318608))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688745) (lf 828753601907441700) (lf 62125695688745) (lf 62125695688745)) (lf 1794139) (lf 3440961)) (node (node (lf 13892968591) (lf 1080980466318344244) (lf 13892968591) (lf 13892968591)) (node (lf 7010609527555859234970) (lf 129753781469226) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892515) (lf 1597456)) (node (node (lf 14698111123) (lf 14966898758) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 1062970470687408220) (lf 127008023109831) (lf 127008023109831)) (lf 140753663541484) (lf 1080981569252753494)) (node (node (lf 352291) (lf 909804095509233676) (lf 352291) (lf 352291)) (lf 62128917192721) (lf 1958079) (lf 426008))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 801730898994544676) (lf 837769598262853778) (lf 837769598262853778)) (lf 6241869909) (lf 3359055)) (node (node (lf 10134659219) (lf 8855392031758801862734) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 891816085010481200) (lf 106115557187741) (lf 106115557187741)) (lf 129757741613220) (lf 113260637044760)) (node (node (lf 103914386186381) (lf 8117197971152999383048) (lf 103914386186381) (lf 103914386186381)) (node (lf 129206509461643) (lf 8707773037675025088580) (lf 129206509461643) (lf 129206509461643)) (lf 1024053) (lf 11274616848)) (node (node (lf 1368103) (lf 882782498147827724) (lf 1368103) (lf 1368103)) (lf 8929206034056162730178) (lf 3178761) (lf 105557411659800))) (node (node (node (lf 2885787659) (lf 131953878499386) (lf 2885787659) (lf 2885787659)) (node (lf 11437260579116744491030) (lf 909817290051633188) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 139103053766813) (lf 3440993)) (node (node (lf 83418980840616371454885892) (lf 9298167936022699835476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1441187619047702560) (lf 120952453726256) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15772246187) (lf 12215148598)) (node (node (lf 221207) (lf 909828288926007304) (lf 221207) (lf 221207)) (node (lf 6241787973) (lf 14093533264) (lf 6241787973) (lf 6241787973)) (lf 16980598971) (lf 16912449552)) (node (node (lf 26940786647049) (lf 6936714443421567451156) (lf 26940786647049) (lf 26940786647049)) (lf 696341) (lf 3440925) (lf 1080987063388209176)))) (node (node (node (node (lf 7158066364012550996100) (lf 7896161312436369653788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 7453331363877431509012) (lf 26941189349391) (lf 26941189349391)) (lf 1108007568553951382) (lf 3309875)) (node (node (lf 85771370446980) (lf 138553498501216) (lf 85771370446980) (lf 85771370446980)) (node (lf 12886417576) (lf 1062940778772955174) (lf 12886417576) (lf 12886417576)) (lf 123709958095008) (lf 3391869)) (node (node (lf 1677893641) (lf 122606553006116) (lf 1677893641) (lf 1677893641)) (node (lf 15369674949) (lf 909834889216999492) (lf 15369674949) (lf 15369674949)) (lf 16175194319) (lf 1080963977066709046)) (node (node (lf 2214797329) (lf 738667310071709708) (lf 2214797329) (lf 2214797329)) (lf 1071978770998050958) (lf 1153060608667254972) (lf 1080987063388209168))) (node (node (node (lf 13221601413) (lf 1008898681950601256) (lf 13221601413) (lf 13221601413)) (node (lf 35737416572945) (lf 6936741473815424745508) (lf 35737416572945) (lf 35737416572945)) (lf 121510733439179) (lf 3178821)) (node (node (lf 26939175837705) (lf 1080987063388209204) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227823600260169882) (lf 909824986230177840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990819) (lf 116559171977232)) (node (node (lf 1286173) (lf 778320) (lf 1286173) (lf 1286173)) (node (lf 13289160840) (lf 8707746011679214305340) (lf 13289160840) (lf 13289160840)) (lf 17181843694) (lf 85763786211344)) (node (node (lf 1400995) (lf 1062926485121531916) (lf 1400995) (lf 1400995)) (lf 63228026183699) (lf 17249050817) (lf 13825064984))) (node (node (node (lf 13356032135) (lf 12885426228) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 101166076264484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510321749) (lf 3539279)) (node (node (lf 12013723795) (lf 8855401038958056620110) (lf 12013723795) (lf 12013723795)) (node (lf 105565801365660) (lf 990895278289027120) (lf 105565801365660) (lf 105565801365660)) (lf 16040911015) (lf 131952334995480)) (node (node (lf 121506840682637) (lf 738665108900970504) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 8117513256112264724548) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880279) (lf 1080956277062172688)) (node (node (lf 127005338443943) (lf 909804095912099852) (lf 127005338443943) (lf 127005338443943)) (lf 8929206034056095482002) (lf 3457297) (lf 954868679756480536))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 990882084149657636) (lf 101717107957911) (lf 101717107957911)) (lf 139103053717661) (lf 3162467)) (node (node (lf 85771907383428) (lf 9298140915524447191126) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197728441) (lf 1062970465587003440) (lf 141300197728441) (lf 141300197728441)) (lf 13429788193594314408036) (lf 13825761358)) (node (node (lf 86441664369572614215221262) (lf 846751502105542664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241787917) (lf 15838576720) (lf 6241787917) (lf 6241787917)) (lf 16846119099) (lf 123151745187856)) (node (node (lf 101716168319113) (lf 6936741465019331723284) (lf 101716168319113) (lf 101716168319113)) (lf 121510330785989) (lf 3440927) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p18406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e35885a28d031aac2d1467f8d5e168a301c6a70b45129e33f84a68c031a04253417f8c0205fa2ffc60302fd17f62ff817e8bab17f40bf40098baa00222e8c5d1001117262e48008975706cc2628baa982b010c202832285570b9c1554415891a10521c8c48f07210e562478394878f0c441e34c0986263022602c49318091fce17787f28213124c08444a5892212925f6c2ed17d90c260d7830897df06f45f74b8786262e1a5f9c31317e52f6e0dd8bda97a7069c5e94b9d862e2e725e2c31717892ef60d68bbc82570b9c0954b5d862e2d72195c30d065512f601f84bc9787124c5e1464f85e6193a011c041004508ae179822a84630bcc11841cf8376073a0e8c1bb03a108460df8210842b06fc10a4213837e084a223c493088d0c8e189832286bb0c5c1ae435b862e0d6a5ccc1c117310e7624b839c8737125c1cd43a1892e0e82145c2f105150a3e178828e85230bc414843d786320f5a15fc2ef057d0ae617782b8856f0bbc15b41eb837a07aa0f6c1bd03d9085e0df821684af070412b425b8382096a1efc31907bd0f6618c83d883cf06f40f34423892a108a210c4950841107e24a841e85130bc4144428d85e20a325cdc2ef1735097e0e0825e84b3070412c425d8382097210cc1bf04310ce618a833886bf0c5c1af4361862e0d821eec31907b9106e24a841a883b125420e430385da0c0a182c2ed06090c061768300889f124c227444b8926112a224c49308911136249844c893f124424f449d89221272251c49109450c7618a831c97cb06fc5f24bd583562f52528c49514a105ce0e08172974b0bc45d24c13806a2fc407f4c11806601ca2f7c6970bdd189e34b8626981f04c40b44c0d83560c1a605c5e90d2530262688322980f140428184c0980b04ec0844c0380a6017c1a1431d80be138c19c40b3816602bc00f430b86160c72250c479094130061f283f707e6289a5ffc57508ee16625afc3ed16bd17ee31e85fa8fe715dc15c4425886210b421287f297fb147428d84c097f704b400f4bf980a600d40394bd989aa2f625fbc5a70b5e16525fac4950ac60ccc21042bb85de0aea5f9c04506452fc600a807297df014c0f544e189c2137c2dc4251837209421edc31901ba0f6a5f6c5bf06092fae18c83da8bb719c42ed42bd85de0af25f4c2ef0aee0af25f3c13102dd2f9627b808f042d08be179822e97c70bb40d5830097c314a429284c0894b170425243098b8a0c224b5ca03023e25aa5efc04101fd2f760fa89a683ab06ec0ea46458ce219122f4c6710bd12f6e01e81ce83ab00f40ea45eb8c8e18c42f54bd9808a074a5a9c4e316a52f5e2e281af060d2f5616e85bf060d2f4e24483b709352eb6262802717592f4630986048bcb15141fb80d101ea094430d85e4979f0c5424b849506712f2e2e28bca979b047c1fb80f480fb01f4104461b8d32186a5e5c491035e12925e4c4c514e909e617482788c8317643204b9d810a0d725b7c6750beb1a842fa40a18ae615c4260409d813a003405041e9837a07a25aec08506bd2d4e0de8b9c93bf277c5ae89d716a5277e4ef836f06da27a24efcb6f070e277a5e3c2ed0611275e1ba836d13ad0e7e24b80b7073d2f160428360978715e41e7844a97832f045ae838513d12f061c1838913ad2d664f28b7d070e2d625dfc6390cf719f433d412b8ade04ac1554bbd892211ec25041738aa2038c12d417182e206040b94bbb84d20ff406880f68657136c026832a9773181c2ecc69b0bb12ede290853c976b00ec07f4bb38aee16e25d8c5bb0b292ebe2c98116975b06cc5d5c26b03952ea60ab8192974f160c2ae4ba58ace046c14644bd897a12b41914ba387da034c07b4a7d899a09bc0e54a518ace046c20f491f81ee179e30586850bcd1f4628f853c8ca306140c1822f0b660a3a327c521045d04262ba844a8207042400781028c97020c04b41898312060c20f85b9079613d4260459f8922129206bc31701ad150605e80fe8a7714ec2d4854081af13dc047835e817b036406b8192804706ec0fc81ce8043028c0558067017a02a405d859f0046193c013864b004a008432889f106260c8c04d8085010202840b18403123e29dc53f8a7d089210e43f3839f0fa1194601384d114a1193e328864b8c9600a401081bb15d6134c0ea459f817602f401380250c9e2e8c4f88ba3004e167a1cfc52b073d08b6179822c8b3f0084050809b02c6021453f837114ed0e8e24b852b074516762ce85a50b3d2e8e3258029004a281c01480210142026c0b1808515ce0dc45714665892e0e7a327c0bb017a008a324c6990c9d008e01189b88b97172c32441d38376074a309c6990c25173e2e786648c9713540108b9e8b9b17343254ba189aa2e7a328c029004e291a30ec4d509a62d82114c2f30451174e2e986508c231a6430846158c3a1a5430a4b9f837607522efc4d513b10336066850d8cf2142634485de8233045408c801e822f143425585088227045c089801e860f0bb41834b9d80be07aa5cdc2d703560c1a17cc2e505f12e6606d825a972f14c459c4b958306062c0b74b9397262cbc1c38b1e97270dd41b78b26972306140c6816e971f09f414c41c78366071a5c6ca4504ce2aea581cb0314a7098c1358a52971709ac5214b0394ba099c5814b8996a214c45704b87807e0c8a5c2c1a905ed) (ReplayFast.packedGroup 6 0x125c68988dc8adf124c24b8b9d1a1224541c3894e825715bc340812a9a2b12543e14d13973a0d2c49e4d1181ba0f7a687c42b1171343606e83d883a7134c0e94d0b89a630f2684c493092e314e276835a8d4b11ac1da809503320b4c12286a518a5341e2bf813d057934160de81bb04012ece2dd8bb281eb17a433380f4836b01340da462d8c5a0aaa30fc6670c3d340e2ba84469a0313bc2854cff89de141a67ec4ed06bd33ee27b836099f309f40f54cf78aee165a67ac27d04b52f9e16d8be692ab00ac013895484a7035413082530396186c3024cf38baa18ca678c19b18a533be06a8547078d33b642e885f058a1ff2003c00704a533ae276850a99d30b1c42f4ce785a621e2320c64100d9339600780190135338e009809a99c3003c66fc019013103d61e2842b01e92e9e1f68543174d337617782f119051a6e27e869a80030a8400046478062191c0e3406b80520c2c320806a999b00c46664cdb8ec63366427823910bd335e259850a8bfb189c2fe4cd5906208e441a48a5848a08f44524cd389da2d72668c04b00d9333e00580150209333632381c899970bbc17882f31993096412b84b5002a07b210cc4f7011e0862326c00f0645173e2e7864c924f0bc41768299124d1e5e21584330f2d176603685d90c0e071a663c2f105e63316271805f03d92f162768bc49987004c04c4cc1887e2f1230ac4ed0a090006000800304161854129421185de0bcc1084cbf89a6075265ec2c510b932ee0b18102997300640824211810608422f3c02d01ea179c0e44cb78a8e03541e2468581ba0412305c6850c1532d601c832299670b9c2b68602996306fc0de822a8a97153c2a54caf8ada1612656ca1904de297a0a7c0950332053a655c5a90b3d31060568c409953169c2d98538977301b45dc81c8994f04f42bf844a994b2efc17d4c73835e31ca088c11103b1328e16688768d0318b4340497b92f6298c0fb8ad0994304642104c9f821a076264ec4fd107920b6230846308a620b264dc3c90835209e230846308be209a64cc1ad08f6127a62bc0b50a3e315a64bc131057932562d2853e992714ac05b83a099230cec1014c8f8676081a646c083191713bc10a4c4985b63122644c1a905f12f9e23e81ad17cd17de28680c8829300cc04b40bb8792107a05cc12705ce066405d8149017202fc2fe85ef024102ee2fb85f30bde175405d812098f314ac63c4c878452063c148414d829a05dc090456b8ad61612642c65b0cf104ae126812a98ff044463f4c8381b6095a640c11b084131fe24682e7049a31f613c862b0d4d31ee059822e98f302dc1174c77873e2f943554c758bfe197a612cc25024131ce2e284a298e316942d4844d18df06343324c6d85262f1c2d385a918d117ee2fd814e98d706342264c6983b608bc0c7828e98430f2452846ab816e1aaa073c0e7184130c60d68c3098cf00fc6044c65806a19fc00f4c63806a19fc0394c6186620e7262fc13308e205ba5c2c1a91709317606d810498b700dc62cc4d3173d315e19883a0829703ac0a54c5589562f12629c2f9029e31462fc8638989f1484626c5bb0a7d191e323830a989708b45ddc1850b3d07960f28255003d04be2de8bba825b04b4097801e989304c45f44c47825a03ec0b64c458abe16e2621c34b188314641c9454b8a9616e261fc1ab0b860c1a61ec041173d30ee27e8c398152145c34d4c3785a60be261ac465061930ce2d882bc986317042514c2f8b8614fa616c5850d2218d2615c5bb0d1130a6114822f0a4a085a613c593093930962f785dc8d4b05e435246478c1e191a611c0ad07293086092814c983f08e405486a4983b00ec04c46a585f22efc06445fb8bf61a9260dc32f0981306602981e8982f134c0e84bd38266113221ec56b08792f36196839c978316cc2104bbf8bc218e25ddc47d0d5d074e01b81d2970b0be45accbbf061929f6573837b1375027e042809e93af0de44da46b18c761a32357c1ad094519ee186867b0d151ab6290822c8d5714ac11646438b9e190a354c36f14e10c2617683088d4306b42cf469f95a62b241c389b08cff013c02881928ba3174430040cd876e03345e9417f82fe19fa34dc0c90a6a178c34646998a3e0e8234bc01300e51a5619684208d13147c29f467d806e073a338c52104551796071855104b906260df8188837306e42f24025804a2f32273cbc116b1128624884a080fb139c03e4651830e1942337c02d14f9126e1b389d686a300bc5dd42fb85ca0bea105c1b7041508260db8208864f0c3c1a8430d8912126a13dc30d064d0766174827a836b06d40ec427785d209da0e4c1b3039107160d981c4839706cc0e542538372094a31ec2e517090bde17282f6878b0c441e24329861a0ca21e0c31107810f0e18883c2887b122c21e4393891e0e4a2ffc63d0bfd18ee31e863a8c5f18f4317462b8c7a18aa2f1c63d0bc505fe33e817e8bf319f42fc465d8cfa1972318c67d0cdd178633e85e08be319f42f840098c620022307c6310c1d174633885d08ccf19c433346878d121a1a32dc6890cb5188634b86208cd71a5c33546918d421a7a32ac6a10ca918b6350862c8c071aa430145d58d52175232bc6a90cad188e35486228d0b1a1434846198d2a186230bc69b0c2d129e34c84a68b931a642e446618d3219822d1c6ad0b45)) (q (ReplayFast.packedGroup 6 0x1ae3a082430f5500a6014806b04bf14c4599402980d6097c0148270839b16dc2da825b04b20abc06f8192805320c414981cd03fe135425680291306177c16b87b68bbf260c25685df05af351469a82d71069177e2198867086231cc43184791a9d00a641881f903de35443a080bf0c3a177c4d3802918860124320461d8f6e155c30e87ca9aa30bf441881cd0a6216a46a884331aa6167c3b94d53817e279a03ac07506bd35462988d35023e28ba6a7c4fd10d509c612f806b106207fc2988271131135161c389589a67059408146378866215a138c25f00d620c40fc8d4b0a62135425582711a991886041822884e30b042d982991a6609140d082f70c6e188408f827104960a4408d842b0edd34ce6a28d329a9b1ef412287409063343c4188c8092bb0b6412e4831895a2f6c0e7800f1a9a14c426a85570d0e0b6412e8831070e2d6a41ac97304d22572418c99704d2270a120c835047609044184835906a08dc4294d4d9066090c3b14d478856225269fc89d1a3f10cc3e44cdf8ab2155c4478d411141187616e809c80d7097c59c806b10d2351c0ff898d0eea02fc69f89ee80d7351c0ff898d03f22a8402481cd0c3a12b42618cdf13de02fc3b181ef0ab201aa66fcd1f052634d451982d7163209a46a642d784b2096c16b8cde9a9b047c3db4d1f8b6216a468f8d4b8ec6091442f4d458b6216a468fc5590aae35246a28d1e9a931db4122887c9a8f12a468781cf17b628cc005803713de263405f87570ec607d41348aa119f22c626a2c59508fe02726a1c4331139350623c85949a7f34bc4a78d3d8aae228269dc83908661eaa4c5c9e9017e262a69cc85b047a1dda69bc84f047a1d8a448c8630aae224269ac16119be03fa699cd310a5616c42d4885f0aae156468f887d0b2a11cc1ad89de9a6334c411e823b0ed134c642982450ec134be0b3809c8ecf20c411e875684bf1d9c12f4d2d8236076c1474d2b81da2012694c2430e9d349e219880a9a4b14c45404d23875a222a640cc810ed209043ab4c9588661dca640c243048a20d23b3c5b10b52165c3b38c810b06325468fc8871a2b09143bb4c9597ae32163e58433113d1d9e3b388519a3e22823b3c53116951a1e41e82430eed14ce44284fd110d097e59c8b5104be2a142d885a90b2e07fc4c681cd03f232043438533048a1ddc16887628d0f16a41838c0d0d0e192c4f780bf0eee1d3c16a87628d0f06140c08aa10b6216a41148ab7057a087468a88510596216a299c8870aae217a12fcb5104be2a1215cc6790d0e14ca12fc5b10b52165c6878a3304da21a464a824104be2a840fa867d1319097e64a85a9190a0ae455b825f0ece21c41508b189a4308e442c4d1f8aae21a243ccd1f05a20b0c43c4d1f90e20b2c4434d1d9a3a29bc1ba899a9a3b0e1c1b6899c9a3729c41c3899e9a3307fc1a34d1590d6217416382cd10be30343fe4d138066026a64ac5a9107a20cc16882d5106a30343fc42b9895a12ac2d88c8505720af413e80e104b532062d885a90b2e320464a88a0990b12ac2548c849a1f01040e74cef907a1fe41698834994708fc4424c9590d20b4416a888517362032640c8a110ee32041638c0d1109321611181e90026085215cc5b105720aec111808b04291d9e6068c8104861d3c3b382cd0eed32064068ca31141097e25684a904fa33e400a825e84a7151c1294c5f8b6232520f2c1c103c930e611e8c38974f09b45d34c1f834a307a0dcc26903712fce5f986b498870fcc5f74c378056071a5d9c2ef176502b60568c4292ab00c44aa4c35833630da337c1ad18bd12860ce8c34836f16f4250407d836e01f20d9c1b30cdd31d655a821d15392efe1d480ab034a0bdc5df80c697e708d4374409f807e027a249c3ed092501de03b84e504112fbe265830a968710fc1b04a158ace320223ac47514292cf6041807f04592cee1868c85072928561e481330895284e0d6849e80b301640c941c981a2072245ac26f04ce284a40bc26704de285236dc54b04b91b6636c86db098120460cd81a503421cfa3efc7df07060db45a147df967a0dc459d47d790221f5c45a80e90fbd1f5e07880eb0fad20463d2881101da205a5dcc4f7011e11dc1b04ba38a4613025d0c0ab075e14541ca444388860d825cec083042d253e2d485b10b29252612287728c9b19341ec4493805a09bc24942518a8a094248fc413196d0726016891f039125160d9866f17a201f2022c0451741250616d8598820f036c083493d8106026a49bc1fd17dd24ce25c84ad0a151f6e0248bb88fb31f6468787da8fb3109c21987d8923b13540ea40cd834e033248ac019020d243600c80fe8d03036c07f45ab89aa2fca253c4ef042d0efe2e483bf094d15be63a8392892f010c6044439887233ba194c0db04b9013602684db0651124e2a18c0b1745124624889330ade24f41b1894089232504248891506d20e042d544918922124c24b8b9d127a0d9c1b2894f1292319c1ff891d128a243419d8937082610cc340491d8922101408f891c8b5716ac49e464d895a193266bc4a919ad34262688c148b5734244a744919a2625042da85ab092214dc68a83a5074e1fda68ac491092e1fa41d887ea9a27342449e8d150922125c689834b084e1fa268bcd0b197e05aa689c4930f89302e605855c8d031254249849111f6) (ReplayFast.packedGroup 6 0x1f242198431113a17bc44745f188f2103a2f7c5dd022d14b66a680290a5a045c2d484311a92177623c849c8adf04541ee452d8a5a25242198d4c8a5b05346a644fb821a09e224dc46316b218f2221c81713f50e5e237844c8493080c0ed8299040d091e69882418eea348444242098bde0904442823310b1071e2db85b50b660a441598192805312c401441b5843607b20a6c433110501f6070819280ef31d42988aa1043a2ada026cb93139e27141b689c68057076c14c4029829a00a4124802b0eea013403b807d0472356c44241218766227203ec8590a5601e61d4888a80ef1f2403b852b10b208e46ab888480ef2dfc25584a90a5a086c0f784c3036a07f411189c90ade2ab2026c029029a09240158775038612a41018207009a14ac42c8239110a0a4c3e481ed0026015c198805b1a8612ac2db85b5035e31cc1ce844303250136014814d049200ac3ba888b0752130c014814d049200ac0e1820303ae12ac254852d0436076c03e81ef0eea088c03b804d00f226aa03ec1ef05ea048203bc9ef017e263203ac11b051d013661b80bf0c0a259430980768057082403a8d670a5601f41c781ef098607f40158531153a279c61b86050b9601341ba8b65072e2db2015c38f098627bc01581c70c0a172c1238aa1009a0dec5b4833b16c1091e1c78a9f009a2d9c19d839713bd01f60e184ad0952081c10182931a6e07b400580150662096c1a1831f020a205a03ac1ef0956130c254852d043601d403e8531036a088c4f38c370c0a184c03b8ab4836b130c4f38c370c0a184c3088077153a2ad40da80d716ca2db419d849a80fb12ac254852d0436082417a81ef098627bc01581c70c12186412380c316fd01d625584a90a5a086c10482f503de070c26182030446177403e86050c12184c30c84fb135a139403a45dd895612a4296821b05ea130c2ee8bfb038e182430c898b048d13ee10d8223048e01dc05f896684133534104831f08623522104cd310a56086c0f784c3041200ac0e386050c2613ec03b8375070e2d5406b8ab089f7130c0f782090056071c30686451a6214ac17284ab074e2d8418583e313be139c5bc843f06b50826698852b043607bc25584c313de08244ec86050c2613ec1b6807513c2035c4d64209838e30dc01889d880fb071c61b802712b101d603b807d041201d44f045dd804e00ac4ad456f986e2f4403b42e590f609143b5424985ca15bc2d487c9013a30343b38d4282431f243ba886f0492067c64f810d0c2e18a430385f1038e009c01681208adf053401482e5095e15bc03787f90ade01bc01984ab0952177431b852c8d07310c27f46378b5216dc2da809d013606ac00c807f010a2f1c0c9839d05260cb408e45dd8b5200cc04e809b035618840fe8bc68adf07bc0e184a9040e080c149856f106e07b22b7c5b70b6a16a4005801300ae016c04b8c0d03562ea227fc6370f690b960a682e509fe22143ba82390eea2164295888b015606943e4803300c6024c04d83a90c42031c0eb81db0bba21bc3138c9e89ff34c4019809b0c4207f46b342e5829a024c01481c3040632ac442877504722164295822319be01e444583a9156901e627288590a56222c05581c30406076c4378885034a0b940f784c30a1e0ea43e4810d00f2184c3028683038a071c27f802705a22efa03cc48f00fa082403c856e99bf1dd4442823910b214ac44583a916fd32ae0e1820303de34c441bc21b0a56088c41b8b7f17f7337c4c648378956130c2988989156a009c0e386050c2601f45ae8b6c8ff300cc0408bfb0291143628680c6836b136c0da47658306167a343c167129d17ee0cd82d305ed17be120883a8ad704a42fd856a8bdb219c3db842f10c5135e2d885a90b2d09de2d885a908a216520ecc02d038d053601482770d0e07dc0f882370a56328c25685a90b661dd444584d706060c245e382c1113a060c0d583ad0f92203443480e9029a0764450886f05b20a341948a1a89af09dc6518d1f113a135c17e8caa89af2f5c69f41d98332043409085ed0c460762250c431111d09de3438ca30942090c0f887630ff207dc0e1806b04ee1d94694842b0ede10c46398a510eda0ffc26b4277832e03a408681210bda188c133827689431a1c12185a900d632542188bbd0ed911962168836829b066423284a116de19dc33a80bf0bde17d40a64687907620cc69d85570ab21a1c6a088369ad310cc41c4b6f88ca12845b781509a53090c64a806a8ff334a43fc4237846e20ec3ba823510b1328e640883b19461dd26b3cb97166535962368c729ac7021404d49a394ea268c1b78a7a9ac307fc33e4d5f879a007a6aec05f03d120c602d88308c4302bc3104d418b6216a46a048f591ea1fdc21687ee91eb10cc21888f48117063404582289ab31d0c219877e8c8328bc2988a32805319040148d589ab7355c3e44d598f9210c4447831f09ad355e2198d55979622726a9c2ad0521330e0058cc29aa31dcc12188389a8b34943e38d35884e1f0a692c4330856224a66fc0c5074e1daa621c23d185332543a04767813a059c63942378ece08dc1218760906b00ec69a4831850607aa320c0290bbd18761ba83928bbf349454242d78e8208f43da42b18f7a08ec3da408b8562022c614402980521f244348433113a16c42d48cde855f1edc138c43310cd))) (q (q (ReplayFast.packedGroup 6 0x4ac5ea8b9b00cd04ae149886d0f8e043443382d7113a147c444848f00521c243868bfd101603a409582c1017221d416c862882571f1c2d485b3060e060c0918d248217172408585a9178e060c16b80290b6610cc3e486c90d9a2ff421387c302470f2c20f410b8b92042c0a885a9181a0b045cd8bd5091201ac2d8850f086617fc3e587bb052615b43dc8c7f0f8604ac23a87c482171724219848905ae01ac01487c90e821ed436486cd0f42147c0d380a917fa1efc1d68d350796042c33984630619042e175850f0b66195c6118123064a175408584228bff18443d545f383da08122b7c32d08351496274850685af0b5c2924529865a142216bc2d700d616a46988d37035e128c23c85571a71149603586828723149c5d142d780d60e4421882d68723215411e876c80d7148403580290a4a1f242908433113a1c3c3888be11a8e16a42d983cb07211496290806b111e148403584310f910e463b2841e85cb0b54400406b8be635342f980290a5214942b7852b05ca01ac218842b1a9216a41d38bbd013a143c2d98d4b0bfe1da43b7874f034214241e582cf064a107c17b81830c72128c32e846d072117fe122887f1002136c04a8299139117ce5e5806a87232e841c8834b0ee1048e2d8850f02f2048c09483930f8a0d241e9844e80d717cc0358949110517ce219806b1a9915be2b782450df61bf426045a386320c5420d443b83820c642a884c0885b060c5e0406b80d610b469287c6885b01ac2198d34854f0a4c63681db0ca101ae295806b04971fe444483af0ee501ae03585b30be614ac216843b0f8e22244368773021a0ba424785b10a1e02ac0cf8ba10cb2197c32d86270bfe168c13c8123054e092c43a82bb05b218da21dc42d005201ac30b85b30be614ac244850f0b6618f41e5841f0216062c21987bf0f721d0417481a701562e8459d865f0cb611442ff85a3178610ec3e2442d8052185c2d983250cf21424216888c8cf30c9401486170b66142431ec42d08661f0230bc5250a52185c384870d0981185e30b8be10c4710cc364461788661b322f9c2931a59175e528829c80d714840358ca2884b109424d422384461edc3e080f10f4110be21787c88b93126c216c431085a1f1a24dc63d0f8101ae5e5852100d6126a2b7c6b70d6a1302035c521086601aa284c3cb0835136e1e58a5080d701ac3e4449b9aa2227203dc07b0ee50d3e00581ec869b06a4167849a851b185c41c4277884215bc20d4271810e0852127c1f112c5054621987b681df2a040f88a9c809707d40fb8a3a8053012c01480ef102a1dda077c04b0aae1d8a025c04b02a200a429d80290a42140c2ab80ee82a300a42908cd8824b11dc5e940ef90b608e444340e78f6a08e43de407b910608e442b40658ed60e943b9404b80961d045e58c948097012c1d980290a76140c5e5863680971d84014827100ca012c5e587c680971edc02587a117aa155c3e5404b834e147c3df87b70d961b1c05481ef0b6216a4287809508c60c3459d86730cea19e432b85f50a123104063834f01ce1f2c2818125009601ec0a840e780960b545b7807b81ce03bc2e485d719a101963b082eb005209c428f85a90a1e019461f8b9b17aa06ac1608bc7052610cc03d886110ce2174435848f0a7631cc65984f908a21a74657407b8b522f545cd851f0a1e01ec033c067113d01ee25685a91736096461f853b18e6134c0b2864480cf222443a886d091e15b4126810d18f901961388761013a01942198bcb10150196014843300ca2f2c433406581d2067c054851f095a155c04a8bcb1112227c281824f10da04340328c25018d019604a819f0152019c032807a849f16a42d9829306062f1c4c882d903060ca4146407b84ee1c1c38580e9098616c42d4850f00f617cc0a881258582165a03dc10d091e0bac31186570baa327c13c8c41072a01ec09284db049e0d342e848158a0614ea3b3c4f90a751d860148521109e14ec29085030aae216a138c0290a4209c430cc6190ece1da411987608ecf1d5c30cccd5047e08d4429452d82360a42138c0290a7600a4281852104e214b430884331796185e3b9823510ad18463a082350f6914b62ab883c84e31d8c4198235109d073616c8116805307343e4852d039a00a43db8741047a1ed429587bf075e09c43a084d30f8e155c3e58bd50f42027404a846313ca267c2c9826b13a112be30884af1029184607480eb116d12be076882484e3185c5eb4223844634ac3fe422381d203ac43141cd8052045c29681cd17ae184401441cd8c32350c138852b086616a429688b5060e00a43b38817039a2f5431b41cd8ee6067c2958889091e21b408682c109a612c425784ad0b6220dc405818b031e03a40e680b91a4a21d415f8223041a080c0388118916b14b440b8195030606ac219883682570ba409548378b6621b4444877310160ba4086848f015634942188421083e18f419283c91742225c32f81290bfd1fe61db87f8902f205c30ccd430866186240bc0290a5a134c40b87671a85205e14981db04011d9e3b38d688ff30eac3b547678486325231ec4331119110e31e84428c8b22d44fc826914ad18f6134826f14b518de43386298aae227a30cc773047a215a30bc1170c23164c639460992c2099c4b946078866212a2f7c181089514b629680290b52) (ReplayFast.packedGroup 6 0x2f2c46184a5036e239447386a50f1510862598421093e0ffc19e442199322f2c247848b02f605d40c181850842169c2d9849d0bba0e84228879d91ce230c40e878b0db30b4c36c814e8967123c24584b30306061421085b30742149e46984310fcd12ce2cf85a70b5216f421088810af909de25a85270b3e169c25983d7066609da259c5270b3e16a424f83ff09660ccc19e44b3896a12cc247848b091a236c1ef832f00320d841cd4527891e122c2468183030a2fd446d832f0a4e0e822bec48f091615f4469473987e624c229bc48909161ce424788e3091a23ec18c80310cda22f4479852907360e840c780890d2a1e741b085a7076a13b429b8906917b122c2448559117925c61cd839d0b6231aa4b3c447089216c46374963891e12344b143978b7a0e5a49dc93b06c624c2365c78f076a23ba2bec48f091625221cbc46f0d960e5a2bcc5790afa13024b2c51f0cc9258e468855511c125862aa879a92bb02341b04915801a24524adc5bb0a7925262aa88e6925702d400f491987ee2462333c6670d25248628585bb120300a429f466d891e122c246848911f60cb447146438966141a018c0310c86244c26883811299190e01884d5124213444a684ab0cda190a467c471142519b609f837d06ce251c49d8cc102c6059c4a1891b1256160c2494643806200fc268894d013202141b3893a806300c449844c382c63072018c3f309860dec1bb8363006219b41858643078119b62558913128e24ec66089428783122c2468543078100c6018892109a60de44a64435810a007a1e1c48d0912047c1f384350786198433648cd80fe021433243c38916123406983c29197037400f48b78b82127245ac95d0052152a459c08f19f522c6008801b013522be2b18420915b0c641e680b29153152c12c454d8a9a15242dc48a799fa035c30fc0af045909462a280d504a2187c1e248a581f603f405940cb834a032a449c32d0d2a22060c783a081973294065487d848a0bea43dc5c10a7d21ce1968c9290db170c344486189960d442a28c0a90bb07fc5ec48579962007c0598053045d21560f88a92846306f41184853834a0be2427cd4b10d121163b6887d048a223a41ec87d10c60b0c43947a58f4a2b9c1fe8a0c90731d8c4348243106520de42e8ce910d50e4e23f859c81f316c42d2853881e70a7c145400381f2000c079417982f20e4a249c4cd092520662628ba6898f133c26343978aea0e5a284c55f0a1104962ba812480eb159c03a43bf89c635720c4c18703110c4618883be81eb034c07a4817876a30ea3fcc9df0ff20de41c0836713a91fde3fb881706f20e044e2481793920e1c59047f7966a2c9c1bd89ce862f14ac18b87f70ca120561c28377139118f631e86dd08561cd231ec4330c790d961bb836515c51dc61f987708fff13c41ad47f98ff20da41bd8b568ff3276c1b189e28fef006c5f047e581de2be23f1c84508561ec23e2c18b08951f0622d846311e51ebe4cf836313391e9e1bf838515c91e961fd83f9140d1c1e317867b8cf614d2025c04b0e0d1e7e1ff85aa8f0b10cc21387ae8d631ac417d42b985720c32358c6b10a691e0e1fb83f107ca28c23bdcc0519f9093e26885248097012c1278960898f131c54244df8992133c5b041e989be07a23bcc5450ab91dc61fb8a068e0f25c452781f315191a9e2a1855c8cb3260453681f3153118b64c48a8103e62a722a8c5510e0d068e31681a30cb10fae51883eb145118be465842b0fc518b60d181a103361e9a315c0e308150b9e05d8482835304dc0d442ab86de2ca213cc461061905de173824d0d4e18ac317827902ee0aaa312c4730b2902e6074810d049a049c05c84fb0b4218b4312476588f216623b0c47117a51d66103828304051c4614983028e1b2294463823911591436286830c8e170cb450a469d88561a72383c0e307b91bf623785948db3314417b46cd88f630c2365c181094508ee362823b0d751ade10e89448d3b1adc36587788cb71a7432d46b78d9a08f411c88cc8d3b1a7412286b68d9b229c12288b08cb7196c3cf46cb8f0608ec3cc469d919e08e445942b185621a7235bc23d11511a763f2874d04721f5233cc7d30fee08f43a5465b8ef608ec3c245298b6614a41c845b7886610ac45745b581ba101a26ec0110036026203ec5b70b6a037c03e444d94d2099c58542d7889a0b5c3fb444d886610ac48041e189ba0ce20d4c44f089a0f4424241a3835206740d187a480c3005c009800b03c2044c03045a38b46328232cc7e3032e2062328c4f106bd0206040807f03250e961d983a50eb118f621386d88c6f0c6418984068c53146c28546178632357a2b6c47918e5108e01e864a85af109c3fa412b837e06f40e08c8680d702b432e863880cf0f4c2a94029805201ac21180e68053019c211856d05ae00a423c85a9093900a6014851b02550b5e16b806b04811846430834b10c917fe43d834b110115b6211806b086211d643e885504721db2211cbcb00cd0a362398bc282a3054465e87fc82a30b3c16187fe8257142c29d4123874a2182033c06b00ce042e08580e781ce1d02085c43300f502e616480b880cf1724035810b0ee61f1c14680670b522f1c0c182d7113a00a4384870d17fa16cc21581231125019e035885705d60b5c44e851f0f8e16a4287829310ce)) (q (ReplayFast.packedGroup 6 0x14b229bca7303e22a6a296c0ef06f62682293c3a91081141642a8a6287cf248429d420b8b4e16cc29f40f587ce03d2003c2a1000e082a27dc4a70426021c117435786ae199226cc4cf1999078628f81e0896700a429c449d8ace14b215dc2bb0639125645986ab06b9122e1c08b16890f10fc1ee445d84ce09ac1378a10888b076c1174435821a17f427d44178332025461c43f188ba15aa1ecc49518890f5627e867a87a7103c5a1840a879f046c2b38ba50522076c14f43c3806a232a1e0c56106ab0a7c1474343882e0d0a1a9c2d9060d0cfe2908c2e866f0cdc3548a76866f0da41bd8a6e86630cc41bd838716fd0cc65b0838116b50cbe2768360863312ec258850a85570aac4e289c906c6271a155c2ab16420da458f42ab86f60aaa17bc4bb09621412118c1bf04610aee5288b52832300d408241898b8614e20c3c133035a11c40b6413b97fa14fa09bc13b026d05ee019843482eb04f42bf82ba829f0cf465a834482971d741da884a806300c40a5819102ea0bdc2cf8185065e053c18c8bcc829f0cbc0c882f70b3e061c0c281830296127423681750062121c0a786c10d7e06240bd85b307220f4c20f417b8af216e4332855f06a613020a7c32f03220bdc2cf818502961274236846f08a21a840ba8bcb076a0cc419b814f02f623e219bc17b118d0cc6412817b865a1a620a7c5a102f60b4c04a814f19e217e4351858509f21f44439870c865f06440a582f7093a11b423784510d422f2c2d0848f02f60cbc46088d910361e1c16983b5029e235c2fc86a30ece1612197c19105ee052c24e846f091e155421887ec85ef052c0c881750b4e0cbc17b85c1091e0cc446b8333876a1e1a198c48f032216f417b85c1066215544744331876a15543c6432f88da02ec0c1849e85ef05d413dc5a90b4e224a0c4c4b5096e0cdc0c441758322052c018848f091a0bdc0ba855504f612742cf846f030a238418c866484f705d40c8848d0b8216f413d431987aa122a0bac1910296123c246817511a211b424e85c111be0ed43c4417585ee06440a5803102ea11b42ee8637093a284c24f8c710b8206040c283530c2a2f0c1d0848d06320ed439b8c1a863312343cd87990eaa13f4235894a82eb052c0c8848d02ea17043654175891a2f2c462817b02ea1274350845108de1e3c40f86d911e10bde0c8814b091a16a424e846f08da258c28f86cb04f715544b083b51209064613d873904f60bdc0a5848d0912064418c832d11da101c23983c312050c6613d833c832309ec17b814b0062121c246848906320cbc19f83c10e6a23b41e883cf07220e6c1d08355088a10fc0c2819118ca103a197c31904f60bdc0a58031091a1224196832f0e6a23b41e784c106a624ea13dc2f7029600c4246848906260ccc13d83d9065a0cc439a88ed07a20f3c190801f07220d54058866487b30c4c246848907821cd447683d1079e0c841ff839112e20e841aa892a87830f4c1e48733031109ee17b803102960ccc13d83c08787155c45c43c18626123424483451216250c1e1832d06620cbc48d873511da15e4202804312ce112c1aa813684f7123c246833b192624d44a183c10cc6173413d832b09b2248c60c81fd12510cce018833287ab0f84191804307e2246421f83f707ca245a1acc04306450bde24784890062052c24688dd0e5a1cbc1ec84b306b20bdc46a833387e20fdc4a38c1512350bde1e4832105ee0ccc2bc890b1286111c1e1840512350d6625983d9091e1224397872d091a23740a5803106b223541e4832105ee0cd419985791216250c1e1891b182a112c0468137826e007a1acc4b307b2123c244872f0e5a123446e814b00620d141f283350666250c1ea83d3087e13041ac801f00860fc448c44b387b20d1a245c3f307e20f94497843f12591086006890c87b3052c01883d9126224ec1bc837b129a334c48943d9891e1224397872d091a237419d803906460bde1e48509193610742d78563031604642608359089d06261c8839b07420d4c0c788af0981052e247848b091a12240a5818911f6238c3368277883a106c0c785b3074106261ec82f7091a122c47f827703110bde1ec8bcb02961684247848b02ea108420f841b0306127c2cf84510b8212cc23d85271186207447388e505a613f461682f68a4f10840a5856e89670cb42be44218296169c2cf8183083a127422886a107b22f2c196848f091605ec0ba879c87b3177409783d909660cb4247848b0a4d0f66245848d11d620a43f880eb0206246a0a5c48b091a14dc0a5842111fe177409788eb07b220a4007801901ba1e543f8809901d602544874421829614dc0c4848d091609de2e088fd076a1e520c4cbcb091a122c46485a1093a1a84228879510520b4c0c485f50bf218d43518c350b0a091427c853b11f906260bd814e829714dc247848b08420cb40c488d31292122c24780310a6e09dc210832d0312234c3958bcb1186105c18c848702f605d409785bd0142207424e859f08a21e2c0c385b90fce0ed404a88e5029614842fa88ab0c6a0bee11c82fa831314dc210832d091e122c0c488e70bbb16f42ee4189891e00c429b827708420cb42458c99103a2f2c46182d30d4a1e2c0c283cb0e56105c18c817b076a025423588e519e217045fe823903121ab445546a5891e0cb42458c99103a) (ReplayFast.packedGroup 6 0x5fc393830705821b7438d819f02ee093455582a9086905fe17481c1037a06fc12281a515822a9454582a3054a09d40bf43af837a06fc33842c385861bd21d5c2f70de608c41d783ab0d850ebe17b86f304620edc1d7872c87570eac35e42c7858e1be231bc6e3058a1be22f1c6bd012a1b9a18bc3a7076a1af2118c0b70a5608c217bc1bf037a1bcc1148cb1030a028c2d4850f0ce231e425f84b1062e0bdc25185e308f21c3c37186b500521c4c04a8199076a1a6a2f1c01109620c8c37981bd18f206fc3388cb1097e0c5c17b84dd0ff212c425d850685ef16a42588011177a0c8c35785b10ec211f417b88b10dfe1c14014834b0bc515fe5358267161904f609e857e8afb07bc2be46318eb6109c3ae43658c620d94577836315cd18c65768af706d62b920a1c9d11692050c510457f838206fc2bf82be8c5b067423183b3012a1432303c44f089215d424245e3936e2b8c1c38af28bbf0ed41d387448afb07ac316456f8b6216622a6c5af0b3114663ef8b47167e0dac5a741a1834221f221ec47f081905e632e8631074e0d2c0bc843c89ff0fcc27f4417876a105a004c0090ca60c9a274c5af0b2d0c562828ad086270c4c18a833c89c7061427144e79586099c52644e3842e08b226fc24d0869133e0c5818302d9130e28f839a874702dc1d143d587620f5222fcd1d13450fd6135826d04c627ca1f8c58d0b0e16e2173c2e709090fbe2a683dc87c7162466b435d858e32ba11fc45308c6117c41040ef89d213ac2dc4037847e00dc077835d005214fc2e08d3a86bb1ecc6518bcb0c0d0d4e37686b304721baa15dc22f045606141a984fa847f00dc6408bcb01de34ea0a6c4cf0c8d00de1df814d189e328c11f814d00aa01cc0078bf9006e074c2718bcf16a6331c22185bf04fa22d4181423f877e05346278838829b0aec1df85210a7e170469d835d077e0cfc290853f0b82053411f85570eed0d761df833f10be1d8c11f88328577045c01b42b1812a0fc2120cbe1098213bc116412189da0f4a063c4af0f5203c43ee40938f6210c44214077873e0aea01bc093048200dc19d80c702420d740f7807103fa0fbc1588077066200641f143ef83fa31e412541218a76031c12081210126015401a807303fa31e403cc0790ee90f8e04c839582c6284a0f8c7751a462272090c1f103de031c29d8ca30eea2f2c09041f1848214ec0f881fd107507c60638093067600dc2638077003207c41e1839514ea0d8c53d439586f20fba0f8c01907860e540f843c398f21944331439586f2191c1fa8a32818f090426f833b006e131c1ae81ef03fa01dc1ca8a8116b6031c517439580320cec02a83150786131c1ca8a711506346c6708163070629fa1cacb5b0c8e0f8c31b435d80aa15bc02a839500e6003403b824109c624dc14288310a760cec6518bcb1a8a0cb43fc85c901760d721cac05518210ac626385df0bf21904063c3f50c8d024e01b80930bbe0cec2fc8241098601dc00c80ef09be131c02a83150c8e0f8c1fa8641078618da049c53b06760c94031866d0afa1fd43ea82b10e9a0cb40548bcb0fd619e428c83ad034e0e5459d865f08a2178c063809309cd15f62be8bcb0a76350a2bec2410afa0a62336c4110a7610ac1588bcb05ad15f612084c300ee14ec336857d052607ea2bec241098615f2336c49d01c62942261c1fd077d090629d84c30cda359c120466d8cda0cec67287f68cdb19b403884df0676015418a801f00522cf43fb466d898614ec651457d80aa15f2331c0d70455196e1bc8a5e8c6f2e041bc8b7689bf06f400e807686af02c41ab44c789be131c5e445fd917e0ecc3c045f996b614c45b044c38a762f2c6b38d3e806f35846b3803683f71a7415840378bf214ec26181fb00ee18542fe85a70b6600dc11781850b3e34fa01bc4c30bf207ec03b80191ac200dc29d833b056210cc32d86a101321fda30acd470f9117f608a841f079a1f242188844898735846b38bcb0a760b5c19d8d610bf207ec03b8d671796006429d88f5079a102c20384c30fed17e601b856a8beb0fdc1f98a1c837306e458b414d829a1ef22e6c0d70ff116865c48b4a8b0b1e143f1457d80ee15be00780728ad7015403945378b7e33da27fc3e516450fbe1b38a6e80ef0cec198833b00ee137c0778055062a00cc27f801f07de191c0df853b16b62d8429b85310d561b14241c3a90e610fbe0df853b07de08ac11485a9030a167c2418b5b16c214c436283b30e75120e25f84b1062e120a1f7c4bf037e14dc24183ef06f231d437943ef87c20f8c1f78b81090e2e0a29bc1bf0a762d6c54d8b61156214c410e871489ff021424181f116b5120e241852d06c62dd2241cb7f06da2db20f8c52d16c101de18a81f1037600dc29b831500aa06ec01b801f067615ac24180771a622f2c27f456b811e020c3fc4537816600a41174483862a01540dd8037003e14ec19d877500520cc40418621010a01fc42c8665047231d44458885075a3552198c33113de0cc424189e68a5b0de4296448386620de44ec41f1867629cc5408379150903be19d84830ad603bc29b837903e1064606e819083e32a140f88aa08ad707bc33e452d86ce2d52241c1ef03a614b20d4c1a9090513ee27784fa8a5b0cec29b80ef03de01541bd852d03e230444d3452d867614dc0f780551822)))) (q (q (q (ReplayFast.packedGroup 6 0x134428340ad8016338a054c3dd0ae2166204bc00d0d2d024e2328092800f1514262858309ca157434786130c36001a034c4d518790176201849680370eb408a841c802f1bd405680cb00ba01a428f810f0382007400b81bb0036004429e807301e6123c18b80a90d66030418c835d1486025c2ab829f05ba1bc2054c28b021e070400e81bb096212ec00881f30152290414f826913e203fc16e850a81e7032c11d40ad819601a40e081bd0b4e170c05680f3052d02b6095821b015902a609581c1037606f411c80a9043a28dc1338a8e824f0e2457540cb819601740348d0510da0a62065c05d00d207040de849d0d12170413a40a9838206ec0df8aa704ce28f2034c6b5043e07040de8069047202a424e8298815302a410f80cb08561cda065c3b5091d02a610f8069024e04ac05481bb037a1b7c36a820300c60ed4065412780d2087c14f823880d3049c10f801700221bdc11c829300e601a418b421f824e04ac10f823d046a1c7c37782930dbe0c241514127825608cc24188b106ba025409386e2891f07040dd848d9582099c525448384e6087c14c823886bb07040dd83539332099c4d74297852e08e2145c1c1037606f4145431984ce09bc50080ff02c226bc0608ac0862f07040dd831680d31b2403486e8847307040dd8a4304ce2ae2119c23d0e1d017602e86b5046608e41a9431792be099c4b4428b950e099c51a423987522f2c39242338d6a08cc02e848304721ad402e84b1003612ec008835f11620d4c09786cd06320c8c3fc42398d6a04ac11c83170516017400e801109ba0ea42f186d701fe03a44c743178d6a0c5c02e435387520ecc396428b8d6a0a2c02e431787521b9a145c3a90e3108ce18b805c827b280413389f080bb01743118708824f043c16e828a815b049c1a982330d75017602e80ac824f04ac10d823506a502b605686b90dca049c5e58716824f043c160812b012a307a056c1c10376049c322405d80ba1ad437f86fb015a04bc38940ad825608e408782c1183e214c31c86350cba1a440568c410e0a0dd41b9813d06ba1be202ec10f05ba171438986f5177a156c380405980ba0162244c12d02d5085604784f7042910d65e2836109e6166a1eac26914a90ebe05a801e875b106c50a855f04b50eae26884ed0a1630ac283417988b214540bc439188da128c0c180ba86af11841ea431380860374201810484830c4c120434b862631ea0bdc31302f50c361898578826f0c4c09b413b862604ea182c31310ad0bee18988a4825b0c4c09642f9862614a2030c31300c10bde189839085d70c4c5f041e586260792163c31318c90b0e1898c06857f0c4c5fe40a186260282089c313022504661898118803f0c4c00f42a986261302152c0d7092a1ffc30f428984d2290213ac4bf096212ec25b863c834b069417d42658aea1892126c521088908ee5f9812a8463148c1ab4031806224fa059c313043604ac0594221834e143205cc2c90171066611e881682ef11a43e0410f833209d46158275021e12ec00d835f024a05dc09581bd037e1bfc382834b155e2a5410e8ad88333043c13a8bd50331087e095821f047208f4394421f847604aa0ccc177057e08c409582eb037e1ad438786fb0a2e08f40d282f91546249431982a50c050656588848b138105de087827517aa07040df82750fe61be416186fa821f043c3714127803a004407f410f8d6a05dc5eb810f0462049c37b810d0d91049e37d8127025608e40ca819901520bac00d8011012e025448882a8821f1bec0ca8199038206f424e8221021e087c2468702821f1c0c08786c8846309d40e081bf0fe61be2110c275038206fc3f981270df1087e095823901520bac2ea863310a506560ca821f058a1bea10fc1c1037e09d43f981950c6e1c820cacbd702ef06540e081bf04ea1fcc09581bd043e1be43848177057e2a241528221049a1bdc13286fb051208c4374424d849a1bd20bbc1c1037e09d43f9817684cb122409582eb1912180c319421f8256065410f81c1037e09d43f986f90dc61c24093819d09121ad40e081bf04ea1fcc37c812b05d608e45f986fb05121bdc17b86c8832b07040df82750fe604ac175801b002209942df83070d6a025c0ca86c90df21b8c38480a9024e12241638bf305121bdc17bc4df0de90b1e37181bf012a26a2132c1c1037e09d43f981bb0df618dc5548a3f003a004437a826501fe0bda154ccf305f109d613a81c1037e0b1c389830505520b4c15b81310dc50c1637a82bf025607040dd81bd037e2e341338a3f043a28e217bc12b037a06fc50289ff043a27f2163c2750df50afe09581c1037a06fc5548abb043a2a42154c2c70df5094e1d985f7061900062a3800104a50a2e1458712854710cc39d427584ea0a2e2ab86f4851307040de829305160a242d38183060909d63708bd708661cf2118c017037606f40088a45151201cc0f9896c82ef1bd437c82c90dc504ae379817702560eac11883ad075e1b12095c6f302ee32c42d9812b04ea10cc36842758de605dc0e08cb10b6206fc0de8229031a0afc13a84330d9d09d60e084330da609340148ac0846308c40de81bf0ce21cc20bfc063064a0d120bbc2f70de608c439683af0e76145424781c1037a06fc65882290d860eac2d985a90b62028c0c6818502560afc38e872305d2) (ReplayFast.packedGroup 6 0x23bc21587ee87b3109c3f04097881e025c205433182ba055c0c9407780ee0efa182c26d13e1037e06f86468547136452140378cda00da05ec0bd02090a2e0de82830259090e1ec83fb051508de1218d3a835706ac1ad4209968612e4243412797ae0a7a06cca4304de280a04bc44107bd01ce07687d880ab01544da812715cd015602a8383070a26fa02acaff070e26ea01bc07300aa00dc151809700720c12039c55d006f2be41f8805501b200dc5ec8039046e025c03980530a0a0f0c0a58309041108de06c8ad0824313b4065403780aa04841988037192608da198c0d90c7904861f8809719fa0cc206cc29f17960a6c02a81f101b213c4090870b084913c619d8a150495048602a83f11796025c090864b049600dc50a40d9806a15ac06c41ab89e213ca06cc2a305da00d407f80730356013c06c83a10b5230320a5c14b07660ec43af464f84c609ac52b436f96b60dbc5b646198c32293a2f5c5eb148918ae5248267157d15c606d862a87e315c433e83f1007201541518097060915c633e855d07e315c45e5829f07e115c6156833b007201cc0298571142a0a6c568464384de282210cc2190ed918661378a0e827b11fc20340ed81da04f22d8c6190c8616c44df464387020d9c4db461993722bb41ba8afa8b630da4579424b84660ed416b41f1849607c22b8c5850ae21f922d1c9b915da0dcc57b4571937a0da4578441f85e215c20a0cb4913ca0504516436f86de279a182c029060a08da1dbc3fb1411086644683b7111d05d6459817504310ff62d985b10aa60bda08acd45022a1722121cd3f048630a2017c02f14810fbe25486428547003c5f840d981b2055415143c1959e26c41c28ac886a3005c1f7400784c6001a120c017048100be0178350869732c41a5412b87fa04aa106c0af04190aae21f83ff09560d8400c84ad07b90aa6038806f002e007a0e9c5030a02005c1544009861e002202ac0971a26082c29d81d3012e005c02a82ab067600e426880730b46014462b80530cf217045e583c102750aae04b82ab185e147c328831580520ab2155c29f00ab082c29d81d3012e005c02a803900e601440278c5700a633f4327831505560c2420f42ab8c320fc202ac09700aa30bc28f86510555015604b80550a3e148432886190559015629d809710f60cf402a8073006a0aac67e8121065a109233cc58504661f9431bc3a907661fa421588dc81b303fc06c82a287e318dc56642ad855a0fc4576836f137119b60198ce300e5198e523826f140d197e135826314b1194e1c18af68c97192c4df89d71371192e3258ae5070e2bea325c38106f62baa31bcacb06d226c231ac6130c6e0dfc4e244678c6a20bc23388228c2f0db4595441f8b0a024c2d1841f066a185a323c0e1032518f6564837b136118de3098b248c6b11a423588f68ab7046420f43d98ab62d7c14542c38a0616ec16180a107b11896499813a83c716ec49381bd03c515062a0827485a721ac169885e85cb21e441b42cf859e0b94443407d80fa095a091c12310cd0b361668870858b0b1467342d385a61ff2311c4610f950b3e16882cf101d0a5e49382968c3f0bc4089801f03260384148461b826e257219bc3370c36266a2dcc36313c1045608a85b88c370cdc3d74613902a2cc41bd89ca8c07291c1338abc8bef0d9c4f045e389ea09d20f1c1e30bc517ae1378a048bc7140428180a10ae1173e2dd850302750f8e49381ed07c61192156c3f106f60d8c4db4287850e0a62107c20f055a148c14845b9879a10722dbc5b70fa5166e2398108823b004c08e44af980607b2063c4af018e1fba2bdc293040d152e2c9854a8af314042dd85030b1215c629182748acb2d4c1a24355831e0d522b1cce1176915863d68433107d157601b833c803705cc00d455b87fa0a2a2a5c185031a345a2a3c4eb0af60aa22a0c3d90ac60aa2033c30d00cd14f601e893c8a53059c32545238aca158415442338f2e08ca279c4f304e9129e00c84a689f713ec115411d80320472286c3b10efd13de2c4858f04e91386292822e89bf302c07b44dd8a1615c415444d593a2030c05f897e898316ec25944bb808a0d1a0b6c18d030a05b225bc26f142d12c606d82dc89231344285448f807e026a1e0c3c10539120e13e8cc4857b317c15e4465852e07b2144c081013503b6137828881d71194075874301e21cfa075c0eb01da1d42232c7470efa03a43a9445d81421652223c30d088d1156014822f08aa091a0ecc4cd03b111562e0853c8803046420e43f984de288216ec2dd04b504d609c8135003d0fc64da8ae506d22b8a1eac45d07aa27da106c20d027230cc11643ef89a2090202dc2ad0bc9015e02d805703250fae2008d0c86a30ff41a885eb17dd0a2e1f583e907f2289a096c193025a0a2a0e2c4c9038901662488058875b124445440ef892203ba1d5c49107dd0d7624883f08633124436d40818922020218bc49117650b76248854a858f124416342a38922318a150c4910cfd0a5e24884e0851712442a040bd892202f213ac4910b71064e2488192847702141d58cfc8473009c0f987da846b101469942338e96109c3a4421f806a1a0210ec413043a173c65b40ff806a03fa000c2a100010876209832a83832194433845510d506ee26682670ef104ae134886081e712e425685068197)) (q (ReplayFast.packedGroup 6 0x1861f08047182e328c14f8061006e2b2425b897b0545011e0238bd7012e0aba06fc6a51ab210cc3d187dd082e1f3204bc097008e037c07983d5096e0a4c12d8173001e30245eb8c010935037e08b85bf05da0fbc07980df09a6011462d850701de03842b48343081503862df871081bf045c07983d5096e0a4c12d825902e603845f48cff09a2102a023c047012f316c25d4047808e018404b886308621eda04bc4d100c20c8c007850719fe023c079811709f20f5425b865f04b609745c782d71a0e2fa42de8177031a138452882470345018626883ef022e005c0a282af07de005c2688117028a0c8428384ed0a4a03cc1ea84b705320a04178835d0812038c17b86b8808f011c030884f0ee2218a030c1170be20abc023c08f07aa12dc5c78299008e018425b829907aa045c2de80970b3215d42bb85510486211441e8ae0812f0f54237855107f23004528850480c3011c25b83d504fe03cc08b81b100c2025c06f84a704b9037e17882b304aa064c04382a90405025e1ea80f3022e197c121809704ba20f4070810909a9025e4228d0702ee08fc26a4061850209fc17884810b1a0d7416b80610cbe341c12e80df00320384303839906bd011e08b85f1096e0f54140827f05e203cc08b81b1008e13bc030835d081d01861788061038e037a030c22504e1011e1ea809d01e6045c023857104b9011e25b83d50502005c5f48255031a04e41548047003e018419a8096811f045c047826302b200ec6728105036e03cc49e8c490652358c65f8017025a134417b81f1089a0aba096c08f04c6045c09681590076339408281b7055d04b60478263007603cc08b893d1ac632fc5ea8c4906522c0c0ac803b19ca041404d807f024a02b400b8299025a0f7c09e4263822e098c1e1cbd5076300dc14f804c84c7045c097808f04c632fc1ea82ae84c7339465f80f3022e096c12e8c49191a24f403886a2844f089c1d883b30ee9089e3b983b51139023e08b86bf1a162f540478ca3006e085614f85b912f620ca047c117011e11f435f8215025e0aba10ac1170a9a2e545ea8d0b16060a6414881db048e07965c6826b04c62902047c47d1722045c5ea86bf1a1603cc1948c4917ce023c6518037053e16e44bd8560811f03cc5cc80db0652045c2b78d0b011e003401a86c0811f023c11382ae811f085404781e50785120e2418202844f19940f882270c6a091c67a834a88fb11f408b46c18d46322a03ac1db00e91afe08b817108fb11f423f85c88d7b02cc175c2eb045912de25b86bb84d609b44fa46358c6a297a32ccba50fb116de0f88cac8347092c0d1446b88d616da1d7c3af0cb119fe1da83a911d11356511826f14d50b5e178828101dd068e0d182d709aa145c33f87068927124c57a46b983e20fe21dbc3b715ed07a61cf83bf03d10bde05882f70cc905162de80a10ec9050e0a281428d532dac53f8ab3128a28b2060c96f018226ea331cafd07da283231ecad715122b7410e8aba8543056c0aa82a0873b02c41d0430d84de2872177c2ef04ad04de09b830c825b0bc408d812c84671354119823d05ad0426084817682f702c40bd839c8a0b14141da83f08c3f07f401b46038cc62e6430144f1829a13c2199c3330f220ea446b406180c2187a02cc15900b116de22d890889ab1aa42db414789aa18f20a2c145028e26522dac5b5081d089e56d826b149501f666483ad044e01f2114c0b304511ad602585848d672bdc4f280bf130d1aa621384330f9d1a964518813117e105c3bf40dd881e101c06e8bde885b10b42cf4449873e07c211fc26b149905de11f844902ed07a61ce839b016a07a2351c1db04051a7634e8a7d15ed1a763d389b506ee26e234dc241031a06140b4469984060a7a089c119020a044c06d8290875f09ac1318a5a816302c41d74697874202c4197454f829a09ac2a7456f8b5215ba348c955099a072c30581ba8a9b169c2a6467f90221ac2327c77b18a51136327844c8233003465c4091812204621b4cb5506d2276233ec0a10b31153e5338267161111a66418b990a9e325a0bbc23f02ed115e52884248893115c234882a826704cc224465f8aa2341c2f2457f8cbe15fa2fec40b02e60f521fcc67d07f1143628685fc8cfb09ac13689f8889f0564144430d861a113a33dc16517ed135626a80c3018a254a31ec9b315b603044b6431981b60c622f1c1e110f5084610885e317390e1628f88cc811302241b043838c7a0e0c1c28387166d0e0e4e78383139519e640080950ed1191e2568b9e8c2f19e432383830c2d016607d815300b2007a33ccb27166e0dac597466d840a0132323cb2506e22c7a31ecb27164a0e244e2441b8806106a293c52106950f2e1e5840a874b0e94293875c809b0d1c5ec897b0f560134323866d0c7a0132336c87b116e00a4684896a8c8f013429d863d8612328c5684637993a20ea309c5bd184d0f4e3098b04851f148c14741d1877e0d120e7c43111ed01362e48d3b12f62f640e78bdb03a2343c00684ab09a60f4c026463584d62c6a309c26714bd12de25b8a5c81bf037c12e45b997162b1a2b5c6350c262c82286c3b50a19157617b839a87f30fe453445058f1e10ac3a344f38c6e08ca199c3a7066513c613389c082ef05dc411448784ce2c3a1fac99306d2287a1eac3f507a911061bd85b887e3) (ReplayFast.packedGroup 6 0x26e04d88cd03e10cd60f78036838f0dd45b6413b827603140e3430d80ca168a0e3c5010a060f9c568413b861a071c28185010b76005c09d8c4f066a136c662430d838e140c280830d066b0f9c1a281fd15a10c362dd805f03c1071e2818321173e080c28080170a0616ec19d83e70bba1a2409d8509038d0ade66d8ad0826f0034042813680cf157c03340e381c601aa06fc0df00d506fe29e809d0076026c042892704c632fc0b18c3d095a01141128407037e31cc5de85a50ec2344408d82990c2d06fe0b1803b013602144938263197e0584022859d1a8a046c15b82af0a3206fc642430582c61672179cc6701890bb601f8d6280cb01941d483b311110b4e229845910990ade0988469056d0b26040808304fe11a213dc69718a507ce27584dc8093132402441a58bd609ac18241a1805230ba091c4910245067e0588bcc831b135c4ad41798b4e13a2082c26b0591012602481f30319005600b800f002a3394244402f8f4a00ba068c201006d007600e817880d71e840358d268193151406884de80d701ac215880680d72f2c40080c9101a01ac43d40c980d605e44018105019105e6196827b17760e82064c51501921d3a082c06b10f62f2c4068801048a1d3a035c7a100d610c440240c98156067c1d380c880d701ac40687a11a4e041440180290a1e1d3c1d4819f015605e4407856d100203260d086b10c72178432e861d019105e63d08d27020a200c3a783a900d62034014850f09fa14d4345868d02f218ec40481a105a501ae3d08d27020a200c290874f0ff60bb440288b7179611b440083a9101201ac0d242ed88621e82169cd651001041600e880708561e8200ec32d0b5210b2008c011003a0412167c46d07920e4425185af0bdd0a0613a82810759063601385d881cb063407242cd81fa1092142c275050a1192165ca2f04de2a02164c30d14cd037e23180de837f0b2c3dd843310e905460a881bf19d9098641e8260855b0b3444342718b7a165a130cadf15aa0dac56c425b8aaa1564435425584ae09640078646811b02341af41ff960226340fa8aa0839b0b3c16941bf90e20b2440041a384ce1a420c5c2671631057e53d82671625037e06f88968003139400040e5831e0394058413d86ee2baa003cb4916fa2c540038ab2818b048c02380c5037e0cf4176832d03e22be2062c123008e031417685c8818b09841a38123008e07f406281bf03fe01c40f783e102be0cf4176832d03e204f20afc0290ae20d2c123829305fe09c209ec13d090e29c209ec14d15010316014884f018a13ec0e68046824706fc130834703fe01c40f780170416062c09181a30ee2186419a412384c20d1c0df818b067a0cb4091807105320bc408d8c2118a60d940af82ac8247005c130834700e206fc105825b03fe062c57c833d065a0a4c2e18bcb027a0954091413d827a2f5407f83ca84ab24cc301837b04a9096e00c83cd0ab5095612d82f301da20d41a9418b831609841a3802903fa06fc61780710532294424e85e504aa149c66d855908e9062e1308347005214fc0df8c2f00e209ec14c811b1842314c014853f0b5a0cdc131818a866f00a429f827b067a16b4207840b08320f240af8c5303150cd652784d915d1006e50a801a85e7303407f85fc837f06fc17782f3084906fe1a3833d05e6098403781be85e70bcc2ee8d4485e709841a3806f1a8a0cf42f1811682bf02740af828885df011c176c613022d0b760148445048d0b5e0ed8c78805f03b401742718ae209c2159c029048e0bcc13a42a79a16103a151c45311350896672822484e30bbc16e4263813a00ec227402f805e291c50381c9157907860f0853e84c300dc1a3425d8b26011a017c4d9005e27c20c5c18b06dd090e2918298847f18ac1b98352843f087c25742258076041210fc34f0645085614b81ec841f13cc57b417782ee20b441784591055071e2798af881872c345a68b41043a2a5a060c6b3018603020dfc1e110f610920d8c3d50bd9068e08c86850ab5062e220836881230d041df866c80db024420e40058bb60014036417788c611aa0b9c5bd0ec902d605a8c60828b0b6429b4143837e083a0a0c085086900061308000827b173c29d4139910e3454450412d896e1a0458141278a8e325a084c85b0eee08f445040918316063c04840fd81fa03ec00f40e382860502062cd3710d1030e06280c312ad0386058866481bf116c4054097805213ec123408f805208ac12340618ee622741228882808f005c08b83ef008e025c2df80df00c2023c6098346812f01840238d0b011e328c609821480c3011c0478103022e17741578047011e045c08185dd008e023c08183e103de342c04e83ef01e6045c00b80610b7e025c5cc80df01c203fc00c85b508e60cbc2a7833681c3005c08b83ef008e0d1c06fc4d1182a19f204bcd0b05260a9c5f68b0303020ca43408be9001a322a030c047011e018414c809703fa087c24e8d44812f023c02380610532040c1a38403012729446a240619a162c0c10f8206808f011c030809317ae20e414f8ad08127011c60b84b7024e01860308047182e17b41ea84b7053609f401b804b0125018608b80610ada045c03085bf008e023c1f780f309f2025c1838037030a037c1a88346812f011c60b83d5096e0a6c140827f04fa1ae434a80370d69))) (q (q (ReplayFast.packedGroup 6 0x32c05880ef8b1e011a065c0a904b902c605480b10a9a03bc06580c481632f542c4815d01620404062848f050e0202058c0a9049e0312054c3c3011204ec179409381120f0c09d8c6719ca16ec5ea854d02da15bc5ff814101520c5c1088c010d5a11d413040898b760634343853880b7011468c83c280ab33fc26880c48047015c101400f816204bc04483c30162008c0fe8bd5025e059414c894f12b6003c1898092801f05944a780350226004407d834b002e073c07e82db01ee2f54007805500b62f94109849d024a12e468841138cf605e2068c22b18f21732011c0b1004604bc044c3930b91015611581ba804702c40b2894f17ee0b6c07b83c317aa256c0448045187a008c256832905320a440c782dd00a902260588165129e256c5fb82db01ee0f0c5ea812f03fe02242d2820304922e3c18982470aa6089c06882ae811304bc5ea83c3016203dc16d8165129e256c0ff804302aa056c10180570b2a06e42ba857305320924089824701120abc11f84e683ff059412481bb848e0152058c0c5016201a42688d0900860f0c00b8bd5025e160424b805d07c204ec07d80f3024233fc17b8c4903fe07c41948a4b15da2b0457b8af50376199c21c40b18786005c5ea812f031e03140218d0903ce125c09d80fb05f60484058824703e2168a136c12f10ce11441d98b8483c306942f640c99496124c504402d805a032207bc161060903462468a4b0652190a033c5a90026019a048ca6104ce2c1a046c0651665019e276851f0a420d6c033843f0682142c06284d3011a03dc048408d818a148428f833d00be0342033c4ed0a3e2d741a080290d39004e27680170a06164c29f851f0a3a0afc1ad8651011a193c21d8067051a004c0f0814e81770b3c2d385a5017509466a78868847725f44bc838112a1000e1fb8002847319341eb421d8b4e1a82104c345077e02620fac66303ea0fa450541ff805208b412341f587f6198a0f5c0e9000502f649380bc83b3249c16441cf924e0a820e5c9270501071e4938284838b249c2bc4059924e01620dcc927063106d649383308357249c0d541b3924e0b0a0c9c92709ed0626493854080af249c02b4175924e0eb2077c92701dd02064938080820f249c1634101924e09d207fc927032502ee05d83c90f8903de26984d1018a081a07ac2c50559035e2dd813b176d035614b820481a714ec0f840cf924e0a2204cc1ef006e012c067809903de305c1c381fe8133026402581ef01a607d45ec8a9a81a7012c0f78bd91305033e067804b03de2f6c4ac40cf8132012c0f78bdb17b9026602581ef01322f6c4de409983de012c5ec8ae9182e0e1c580405f998a294418e400380062894510805f0702264a02fca210132287c02f82ed1439026600183671449017e0018a2506f22882001c003140a00a4510805f143e0d8c50e8c67013a123c64c88cd00c9017e001823b018a285a001c927140a00a44c98a2100060dec1bf8a1d144604841a0820b06b9009e19d80c4804b1e4c27e8790801f03fc08c8165080d0016014818880070fd45104001800201144d040018006279c1be89ed000227ac15583ff064600340078208800300040698996800300044ee804313ce0df44f68405182a000c1558c5d138627ac254800507ca017c10e891f068a09444d3866904e6014c0f5860f03de0712000c9e706fa27b40018043080a001460a82ab13d631740008165138603542a184ab0676256401383e5004a0f1c21b891506c1009626486690c1e072a000c9c30992274c2c18001135a05d406b8c9306762564012860b17590006264800080bf104420989eb08060f6c25683588007000c0e3400584ce09ac4e189d302ca041a001c00306da00141b38b5a800b000c1b380cf0132001420283ff145e034c5bb400580060d9c06780990992070c5c384a9197628bc165802d07ee03d44c48345023e08e454e805f000a07bc599857d19f209cc0dc4005805a07642f380050c1903d60018367019e026425e8cbb145e00b45c384a9007e0cec5b280d316ee03d42088a1501ee2d2c0b3852919862be455a86b7128a06d454e40f7975618142e5832b153a24dc59940f599ca2faa069c0f50365033e001837106ce2dea04cc00306ce0db404c8b5a813711fc23b85508133000c1b381c7123a2a02012c3e50d4d000e5b6852d038e0df45b9809b1456071c1b3852d06fa2dcc0018a790f3e2dc404c80d30a860fdc13688190d1e1a4c33085e9078a0094209898506762d8a04ccd2f1689000e01683670a5a0df45b9826f07ee0264262803f09f2072c30685e901ea2dc41ff84bd020204fc0b380f700062d1406784330b060f7423881ce8203005c6708beb033e14ec19940f58c1a00b4137854301e9026e2028cba81330d9c296837d16e613e404c8d2f09ad026601f895b013204bc04d4099807e24e46708099119a07c41cb85bd08f20eac1998b7107da0404515428b880a040a0e3c1c7070217da0e3c1c713cd098e66e84b083cf249c1314067897e019a0dec5bd06a505ee0f584b5037a12a417581e682270bc41454033806605ea02cc03b00b10046008811286bf005c35e407d999601f2033c4b500cd0d4e2ba86fc81f303e45d841238a36048a1a8c06b012a1d5a1a7c2990d460a7a1a1c02915a10d062688cea866f32644678c550645) (ReplayFast.packedGroup 6 0x13441a080171266045c02e8cd7057e22dc223806d0136009c03b8c2f0096175c02880c10c61026e04d806d802e0314268834119ae01742238117116e34040568043018605dc07d8345098601b430f867101aa083a07dc017018a13441a08cd700ba111c08b88b7018605dc49982bf185e340405680690086009c64888b70182032c06d82e30afe3562065c2f706be017a061c017018a134408b8933057e30bc02e84971a0202b40348043068203ec17b80c3004e032c124805e8197324406240c3818a22dc02e8043002e0d14036861f0452042c27985a2815b031402184d1002e20d4179893d091e02741f084031266045c66b850b015a079c03f81371932049c1948231187e1ab414c82e50506294419c863d0186032c03d4095812a01aa098c0a902761092075c065070a089a063c0eb0fae0914063412b82620b9205dc46d017504963ee842b117500061c0800082270484127839a80a30b4c028884881f317043e840ef81de071a045c2ef01f20314268887b116e12940148d09035a022c5078479044503e6177834310f503de007811681e731cc14c40d989a203b408b800f013a0fbc67f812101b203cc06f80c1185103ce68183c90b9103b612e811681b31774625821e81ab00a408b8c2f0215032e23082a28193177c3f583a90e9902ce10380a881630ad410b40a9815214bc11b8bcb076102a605481a1076102a66ad83b0813700dc1a2409783de00dc2b2809881272f2c0f8408b8b82005c312853a811304ec07c4073863e1172033c17b013101462308846809f330c028804e805b00b4319404f809e06d202dc0830291014e5c78698807b003c04e4031802e0afa017c62f08660f62016c0310ba9006600c8afb027a2bfa00cc01915ca0df4573401986f2194a007c019001e005c5ea802d08ee11fc0178165007a091c01484750b76063428185010b0e125c0c483eb09fd00f60078ad0805f016c007802d08fe00bc2d5803d0112130434f403d805a11fc1e1802f0b56003c2dd84770032005c2c384d30a0232fc62c8c5b001600341028215065e0c5420f402f801e00645ea802f096e0ada017c00f0b7600b42c984b315a100b600c800f0786005c017803d005a016c2dd8201040e014c03383e306860712033c09302e1016e007801917aa016a016c03d005e00640078bd5025e16744a782db12b6091c06c802d00ce179432c4067801e00f4017801917aa253c4ad824701b207d42048862805b00641e1859d05b6003c01e802d19920802016c03d005e003c00c8bd5129e256c12380d90b0204fc5678a4314062ae426683fb005900f60178019001e2f542c0813f007a019c2ce894f008a0b6c4ad8255048e2b24501812b1571019e00c803d001e0f0c033858f0b12316462d800b01aa17ca033c02f09a607540b8403d805e006400783c3002e2f5401e84d3008a019c123802903c614040e284cf051d019e01e800f197e0f0201ec019001e2f544a7804512b6091c34f803d15922b3c6b1836b159500be007801917aa00bc02dc24715a100be626812f0052253c2b780670a3e058418640198032003c014852b0a4204bc0f88acc803300bc02d801901f200bc02d80190b7601cc1e18017025e04ec27d81df03661092039c5771281016e017800f078631a40ed8bf70a9a0b6c27d401980e6016c16d800f005e04bc00c816119060e0c022822707a60aba00ccbd500b60b6c007802f025e006463b81f115f22c1450c8269109d006612b82590032005425c84e280e7016c16d83c30b1e064c27d817503be03cc039854b09a60902039c0f30ad2003c0978873114e07c40928b2907a6184202dc02f008e1672017cc4f00b60e7c017847f08ee003c5ea812f03e201cc2d5808b0ff20fbc0798d0b09a61a6a045c03d19ca32fc29e80b309ae08b2039c635109e1844576405b88ee2ee435582a4805f16442c9816705b611fc23b8bb718ee0a9401785ab0ff100be09781650582003c5ea85b7109e03b2007cbd5025e003c02d807305b6026c0548c77005e16442c581f10162213c01481cb0c8900be0548073012e00bc02d800f07862f544a7808b030a00ac117408b82d6032c04540b180e60b6c160805b001e0f0c0f78bd50b0204fc0648a4b0bca190c05880ed8ec609b442f40a981362f54123805b001e04bc1138a4b0c860aba04bc07305b6016c0078bd5025e163c2c480a90b66072c04b80ed0532159c3ec409780e6026c16d805b07862f5404b8247019707f412440a9813601cc01781930b122f542c782b30b26093c34e409b80e600bc5ea812f0136164c28185010152064c014851f00ce0c32054c0170485026e65485bb005e256c014894f0a3e11dc0d585b080e7026c023802f001e05c42c6847f00b604bc48081e0805f003c5ea80a901960b6c0b3807300fe00bc2f280f702261e0c4224113891e103207bc0cb05b600bc2f2807302ce02a402d800f025e160409f80f7087a17940fa8219019103de03f848e805f01cc03f848f005d02c60768a4b158228241db84cd039100be02d800f01ee032c0b380b1078607bc09f802e81ef01cc054805b001e2f540978247109e02dc0f8864480e7032c054805b001e0f0c5ea812f036a0a6408d827f05ba01ca017c4c7005d032e058809b8b3a0e4c02d800f17aa04bc14c85ed07aa026c22b40b18152)) (q (ReplayFast.packedGroup 6 0xde01b800b0099004e04580130495016e003856280b304ac0e6404b96b600c6018800b166500c65bf823516f620d41c489e6804f14c4016401188c2094a005c0c509a2002c0078933004e005c018887b185e142c008805b15f2019402c832d1a89004606284d1004e1484005800f0022012c14c824d03b606140c780af09f619c4039848f0286303a025c33f004d002e01380690016048c617400b818a01a4022802709a20044005820300de01c468082e300d6005c00180f5026a0af2005c0c500d201cc013809d002e00440fe807b0016017c0e6814700d61d8c3a080670eed002e013801100f621ec0fe80c500d201cc62f8341013a134400b8d011266002c025805d068a020c662405d85c60172025c32103520ffc0658344801701a466b80c509a23404013807b10f601cc1a0804506461214025800b03da086c1cf80650d5101ee0628069004e13443144069804e16ec344853f00522be40458064804f022c013805515f1009e06280450242134400b808b002207c408b83ef049e07cc08980b5073e009c0778202802707c419681128023022c034807b0026004406283a50a3e082c0078c2f068225940f48355053901ee04080370411004e07b8011818a13440088013010a07c403d814a810b0044043820b185e064c1714011818a134400b8227010e02140138039029e004403240878a3e0192042c09d044e02140548c2f0a7e02642dd835119de26ca042c1d1010302040628c4f0682020e1cf806481030314090844880eb05442bb81cc80cf0b540f5405f838a0b8a02ac02b00a9016625584b909da1572023c7c9008e34fa028c22715f1011e02888691a7a21a469f85dd020601ac074802d0eea027404a898e805b02a468f889d005a0164149805f112a21442de8047048d017e21587c880b3347c44e8309048e00b405480750c2900b668f889d00b22f5c01640599a3e2274428812f00d621bc02c888505b21f24434887701721dd202cc2f5005b0a643e4886f021a347c44e8309110a016403582e90eea12846a3819b0bba02ec00e88a11132222c2fd8129015600b202ccd1f113a1f24028c4311932223a025c82708cd00ee0f78066804731cc14f4007807601a40df822502c2043c0a98159000e008c0038051037e05643ac8080800f00ec003816102b2058c1128c47021e054c30f810715f2003c310804b0a76091a028c0070531008e01180fc807705840ac8163044a311c1ca810f02a600ec0758106807700ec0ac816302c20e541128007188e043c1a2834700b2100c18f807f010e0214041805103e21ab402f8299093a13ca003c0a10526058461f815902c608946238395021e00ec0518059010e02140418081023a06fc20c813307c2043c07b819f01260e4c003844d0381028e050829302c205640b18225188e043c0a98345020e0c1c040811d0b4e106c19e40a182c208940878037014201fc02c8344814305640a98037072a058407f829b02360a0c13f81bf0fb20ebc2c2409b82962be200fc01f03ba0d2a044c03f066d021e0ac81d880f707a404c407985c2003c16f407787e60532039cd0900950106117828301fd00360068035008202a4103834f00b7039c1238029086621ec03d402f805e091a006c00d006a0104059400d808600340628004801b02a414981ef0052010401a80430076003402d802b035e17145eb8263058201b45d78d3302ca06dc1f0846d00d6125422f814d032a099c0d187b710ca1d8c1288197056101b602d8c730055016e5e580558d0634fa024c387148d004e276850b0a0e163c009402b805632142ab82ae805f00bc0158138805f16042e3802f008f02a4014829905ba076c1e78567015e08ac08084f5016100be030802f084e1dbc1228894807b35343e4402b8052011c015822b007a313c422800f00d6018442780f100aa040c320842e807b02a406b8029005608ac0238055007a018463c81f1109e00a4117818f0146003c00b80a901a201146488321009222b420e404980d60d343b4887f0cf218b421489a5133e01244f4402b808e00ac0544047801e02a401482930b7e011c0a2817500b607e461482af00da0274221800f015207bc210810307c2099424a809509e2117a036c0a90526016c0148047055e003c0fc81df0b7e05140ba801708860a2c039810280b700a4023822b045e021c0a28be5001e02a403687f90846016c101406d815201146488203022a0aa2023c5bf00520aec06284d10b7e02a414980170052077c30f80a10202011c2c9806d03a603642b4406d818a134425c85490a0e02a404484970f06126a023c0170152077c0148047036604c200dc25b1121000e001801b0a76168403c8b4a8007043c01c800306760c7c0368c93003601dc5e580f903f62b8203bc01b0a76043c01c800306760c7c0368c930466092c57c406d84ee0be41e6839c80d302a457c405d82e2038a00dc10f0072000c19d801b0022022c0328b4a8023147c008401b81160cec08981f11695004662b84c3073a0d04276827b0c360f442cd4003963a217419d80390006004400d8424802300e419d885d0006043c0088191199e046408184010599004601c833b10ba06c4001c08b17960a642d0853b0c3e2854092801100060f52008c103043a0042001cc5d00060fc2028c3fd01c1012e05680c500d2) (ReplayFast.packedGroup 6 0x18bcb0001000e61480090866000c012889f00661722001c01f000e000c01d8040800700040098005017e000c00789cc800b008400f40018002009401b85570015000600080450009000e0018008800b01241a340018002293a001c029143500060028011004a00340018001038607dc304400d80062b141338024801700f401f40058002070c1038025004e0014012800b001a000c0c5400d804a099c001848b1385000e00680010386000c00e800d801a00540e18001040e00645eb803b002d006600681c30002081c012857b04060bfc17e807d05b200c400d400d8046003400c8294803b006400e402784d60192011c1c30002014c103401d812e004200cc27d005500560008346801b00040e1800392f60042000c003001a005400080250386016c581400d802a000401281c31606002c0068064802b000c01a802280070004012833504d6000c01785f5029900060318013000a007400c831b0096000400e8019004e00540c58024804f00e4011c0250062317200cc023000a00540128019004e007a00cc015004a2c041378018804f09bc32040238046007619a8077003a00b400a8046803b009c002801d004d00be0e1810480570264008c0150152004401e8d3a8053047c0094021800e0102008c0291601003e02d8563106a2f8a004c01f00121f1c01e87cb0aae0092004c741093200240078011017e00ac00940118932001c02180410f95003e3a0802f034e1ed428b823d06ae003c3e540098e82069c1da86c700861f2c31184fd04f2066433b86750f6a19ac3138655071a0e2c1a4804d071e0e8c192832d0f86013c008835702fa029405384cb0a26144420a80cd00420022027c0a918f20b5c0eb81110f7101363a083b5034e010c3e582790ce6195c31187bf01562e840bf82208087003c017c741076a025404e89e6804b0abc0218015055e0bd401e8025005d0026187804d064e002432485d30c7e18041de830a809b0c4431f830b07760ee42e84013804e004a021cbcb10bd00be0178b00807b010c00b85dd025e040c5e5803d002a19040164043868e04bc04e85bd0b3e06145e58015004e0a7c0fe84550085009e0268027066a01da026c027002a012432d8a64809300546b08b3915a2097c00f40478bf22ba2021c0170c95010627e8b00805b017c016403f80be04e201ec05f018d00be02f82508053017c31b402580be213a00ec00b0c95005e00b802e803300644c74017802e000457c401987022be200bc05f15a2002c5808af9002e00140f8809d1932003c0648019003e160c5c4401980be2c0433f84310049005e02f8af915a2011401e850d008a001404e805b007e00645eb8c99003a061c350839f047216a4332839b00d20cec241829e801b005c03582d5001a06940188102801b017c006803b17ae04e403a8270801b04b400686ba802f017c0078043008e02a4014804117c6294c35d824705ca036c006820d002d010602f8043008e0b44007803b17ae06b4337824700b20b940b4816f041a003423d8041092a317405e815f016e17fa021c05f001e010c084813917ae00ac5f1404396020694018826b03ca266462e80430091011e2c18b00806300c45e5805f008e00cc2ab8138808f00cc02f80151602011c27e8777076a2be2020c05f0a6500f6002805b034900c602f8227006200ec57c403180be00c4113803d008a18d201ec05f044e00c431a8ad1006200cc00a803d06060c045f185a7030603741738d44807b017c016813909fa2ce2018c05f044e00c401e8045195900f6018803d1a5e103a01ec0150fed00c600a88350fee017c11380308067003c01985dd007a0104006803b01be1a040278045080a024201ec05f007a013402285dd009f001c007809d00761fda026c05f0bba0104113803b1959010602f803d8bba014201dc05f00a900de02f803d08660182019c4730aea00cc0b980070b3900ce00a81bd00660f246a240338aea11cc653844b00f206042df8bc700160992017c0151601009e011801500be009c5ad402380462ccc01982ed005d00ce1b38b2c805f0e044e64023802a2cd4569805f00cd004e4bc802312ea004c4be836704760bb44bb4023804600544be402386f225e200fc05f008d0066044809e802b022c003c05d001e001c02680ed013a002c2b54007800e01740078037009a002c27c8013013a323c4f38af902260254016876b0ee601ac28a819d08c60ae2003c04500ba013412e82a70b91001602f8007015200140038247000a027400a85a90b4e001c0ab815d053201040ed8079031e354c0474015800a001c04e81670d5e00ba002c007013a059c005800500d9001e003809d02ce002c00c4007923a007c02f809d02ba059c24f8af9000e0cec02781f1002a00ca00fc01f013a057401f80cf0eb2059c079801f013a057401f80cf0eb224f4101800b068a331457c86ab01a5007e02f801f013602740ab815d0132015c04c803f091e24f4067807f050600ea00fc09d02ce008a00bc017003d01a600b80e48067005c0194027964e009c5644067972e00b2032c06516a2002c58e406589f2017c0324013809a004a032c5a1008d017e026853a80bb045c026c04d00ba147c261853f0b760d0419e405d80ba022c6a2405d865a0136005808b0119)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18406 : (runProg 6 (evenMask 217) (s18406,get4 s18406 0) p18406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h58 h60 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u59 := (R u60 (R u58 (R u44 Z3074 44) 58) 60)
  have u64 := (R u60 (R u58 (R u44 Z3083 44) 58) 60)
  have u52 := (R u60 (R u58 (R u44 Z3085 44) 58) 60)
  have u28 := (R u60 (R u58 (R u44 Z3087 44) 58) 60)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5077 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z7082 u88 88),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,Z2169,Z3465⟩,⟨⟨(R u65 Z225 65),(R (R Z5368 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R (R (R Z7275 u52 52) u104 104) u116 116),Z1371,Z1371⟩,(R Z2396 u102 102),Z3773⟩,⟨⟨(R Z507 u76 76),Z5857,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1653 u88 88),(R (R (R Z7564 u52 52) u88 88) u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2781,(R (R Z4286 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6836 u52 52) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1940 38),(R (R Z7840 u52 52) u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3177,(R (R Z4823 u72 72) u90 90)⟩⟩,⟨⟨⟨Z35,Z5173,Z35,Z35⟩,⟨Z1142,(R Z7121 u104 104),Z1142,Z1142⟩,(R Z2240 u108 108),Z3566⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z5416 u22 22) u86 86),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1452,(R (R Z7395 u52 52) u116 116),Z1452,Z1452⟩,(R Z2503 u108 108),Z3875⟩,⟨⟨(R Z586 u28 28),(R (R Z6223 u52 52) u116 116),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u100 Z1753 100),(R (R Z7645 u28 28) u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u127 Z2841 127),Z4470⟩,⟨⟨(R u15 Z764 15),(R (R Z6914 u52 52) u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2028 u104 104),(R u63 Z3239 63),(R (R (R Z4905 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R Z7202 u88 88),Z1200,Z1200⟩,Z2328,Z3633⟩,⟨⟨Z366,Z5725,Z366,Z366⟩,⟨Z1500,(R (R Z7494 u88 88) u104 104),Z1500,Z1500⟩,(R u113 Z2540 113),(R Z4024 u72 72)⟩,⟨⟨Z688,(R (R (R Z6644 u52 52) u104 104) u116 116),Z688,Z688⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z7701,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6961,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2104,(R u127 Z3298 127),(R (R (R Z4945 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5332 u22 22) u86 86) u90 90),Z139,Z139⟩,⟨Z1293,(R Z7234 u28 28),Z1293,Z1293⟩,(R u38 Z2362 38),Z3697⟩,⟨⟨(R u65 Z449 65),Z5827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z7519 u52 52) u88 88) u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u113 Z2635 113),(R Z4118 u76 76)⟩,⟨⟨Z714,(R (R Z6761 u52 52) u116 116),Z714,Z714⟩,⟨(R Z1922 u102 102),(R (R Z7766 u52 52) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3057 127),(R (R (R Z4784 u22 22) u72 72) u86 86)⟩,⟨⟨Z951,(R (R Z7013 u52 52) u116 116),Z951,Z951⟩,Z2136,Z3397,(R Z5006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5083 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),(R (R Z7088 u88 88) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2185 u108 108) u122 122),Z3491⟩,⟨⟨(R u65 Z233 65),(R (R Z5393 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z7309 u88 88),Z1388,Z1388⟩,(R u63 (R u15 Z2411 15) 63),Z3830⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5865,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),Z7578,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2803 u86 86) u102 102),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u38 Z1944 38),Z3212,(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5178,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1176 u88 88),Z7133,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u44 Z2249 44),Z3578⟩,⟨⟨(R u15 Z308 15),Z5460,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1467,Z7412,Z1467,Z1467⟩,(R u113 Z2525 113),Z3881⟩,⟨⟨(R u15 Z622 15),(R (R (R Z6483 u28 28) u52 52) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),(R (R Z7660 u28 28) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2850 127),Z4542⟩,⟨⟨(R u15 Z768 15),(R Z6932 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u38 Z2034 38),(R u127 Z3250 127),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5306,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1204 u22 22),(R Z7207 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,Z2343,Z3642⟩,⟨⟨Z377,Z5738,Z377,Z377⟩,⟨Z1506,(R (R Z7502 u28 28) u88 88),Z1506,Z1506⟩,(R u49 Z2548 49),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨Z692,(R (R Z6692 u52 52) u116 116),Z692,Z692⟩,⟨Z1871,(R Z7714 u104 104),Z1871,Z1871⟩,(R u113 Z2952 113),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨Z888,(R (R Z6975 u28 28) u104 104),Z888,Z888⟩,Z2110,Z3317,(R (R (R Z4949 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5337 u22 22) u86 86) u90 90),Z158,Z158⟩,⟨(R u58 Z1298 58),(R Z7241 u104 104),(R u58 Z1298 58),(R u58 Z1298 58)⟩,(R u38 Z2366 38),Z3706⟩,⟨⟨Z471,Z5836,Z471,Z471⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7528 u52 52) u88 88) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2727 113),(R (R Z4190 u22 22) u86 86)⟩,⟨⟨Z718,(R Z6793 u88 88),Z718,Z718⟩,⟨(R u38 Z1928 38),(R (R Z7794 u52 52) u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3068 u124 124),(R (R (R Z4788 u22 22) u72 72) u86 86)⟩,⟨⟨Z966,(R Z7020 u104 104),Z966,Z966⟩,(R u58 Z2142 58),Z3418,(R Z5032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5104 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),Z7096,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2189,Z3498⟩,⟨⟨Z244,(R (R Z5402 u22 22) u86 86),Z244,Z244⟩,⟨Z1393,Z7321,Z1393,Z1393⟩,(R u127 (R u79 Z2437 79) 127),Z3847⟩,⟨⟨(R u15 Z531 15),Z6059,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7595,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2808 63),(R (R Z4304 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),(R Z6889 u28 28),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1998,Z3219,(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5193 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z7159,Z1181,Z1181⟩,(R u60 (R u44 Z2258 44) 60),Z3613⟩,⟨⟨(R u79 Z341 79),Z5496,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,(R (R Z7450 u52 52) u116 116),Z1481,Z1481⟩,(R u113 Z2529 113),Z3886⟩,⟨⟨(R u79 Z647 79),(R (R Z6559 u52 52) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1798 100),(R (R Z7669 u28 28) u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2875,Z4638⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z6947 u28 28) u88 88),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R u38 Z2044 38),(R u127 Z3254 127),(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5315 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,(R Z7213 u88 88),Z1259,Z1259⟩,Z2348,Z3668⟩,⟨⟨(R u1 Z414 1),Z5817,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R (R (R (R Z7509 u28 28) u52 52) u88 88) u116 116),Z1513,Z1513⟩,(R u113 Z2573 113),(R Z4070 u76 76)⟩,⟨⟨Z697,(R Z6719 u28 28),Z697,Z697⟩,⟨Z1897,(R (R Z7730 u52 52) u116 116),Z1897,Z1897⟩,(R u113 Z2958 113),(R (R Z4754 u72 72) u90 90)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z6985 u104 104),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,Z2116,Z3325,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5352 u22 22) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1309 u28 28),(R Z7250 u104 104),(R Z1309 u28 28),(R Z1309 u28 28)⟩,Z2378,Z3756⟩,⟨⟨Z478,Z5842,Z478,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7543 u52 52) u88 88) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2738 113),Z4250⟩,⟨⟨Z722,(R (R (R Z6803 u52 52) u88 88) u116 116),Z722,Z722⟩,⟨(R u38 Z1932 38),(R (R Z7805 u52 52) u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3151 127),(R (R (R Z4794 u22 22) u72 72) u86 86)⟩,⟨⟨Z971,(R Z7039 u88 88),Z971,Z971⟩,(R u58 (R u44 Z2148 44) 58),Z3437,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5144,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R (R Z7111 u28 28) u104 104),Z1075,Z1075⟩,Z2230,Z3547⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5409 u22 22) u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z7350 u52 52) u116 116),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,Z2454,Z3866⟩,⟨⟨(R u79 Z556 79),Z6155,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7630 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2826 63),(R Z4390 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z6903 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2019,(R Z3226 u122 122),(R Z4891 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5204 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,Z7177,Z1190,Z1190⟩,Z2300,Z3618⟩,⟨⟨Z356,(R Z5573 u90 90),Z356,Z356⟩,⟨Z1495,(R (R Z7489 u28 28) u88 88),Z1495,Z1495⟩,(R u113 Z2534 113),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z6618 u52 52) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R (R Z7685 u28 28) u52 52) u116 116),Z1817,Z1817⟩,(R (R Z2907 u88 88) u116 116),Z4694⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6952 u88 88) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2089,(R u127 Z3263 127),(R (R (R Z4939 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5324 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1283 u90 90),Z7223,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u38 Z2356 38),Z3683⟩,⟨⟨(R u65 Z437 65),Z5822,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R Z7514 u88 88),Z1530,Z1530⟩,Z2594,(R Z4098 u76 76)⟩,⟨⟨Z708,(R (R Z6728 u52 52) u116 116),Z708,Z708⟩,⟨Z1917,(R Z7750 u104 104),Z1917,Z1917⟩,(R u60 (R u58 Z2981 58) 60),(R Z4776 u72 72)⟩,⟨⟨Z940,(R (R Z6998 u52 52) u116 116),Z940,Z940⟩,Z2131,Z3352,(R (R Z4973 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5362 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z7269 u52 52) u116 116),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,Z2386,Z3761⟩,⟨⟨Z485,Z5851,Z485,Z485⟩,⟨(R Z1630 u64 64),(R (R (R (R Z7549 u52 52) u88 88) u104 104) u116 116),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2753,(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z6822 u28 28) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1936 38),(R Z7821 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3162 127),(R Z4807 u72 72)⟩,⟨⟨Z998,(R Z7046 u104 104),Z998,Z998⟩,(R u58 Z2153 58),Z3456,(R (R Z5057 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5080 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z7083 u28 28) u88 88),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,Z2171,Z3467⟩,⟨⟨(R u65 Z226 65),(R (R Z5369 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,(R Z7276 u104 104),Z1375,Z1375⟩,(R Z2398 u102 102),Z3810⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5859,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1654 u88 88),(R Z7567 u28 28),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2790,(R (R Z4290 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z6845 u52 52) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1941 38),(R (R Z7849 u52 52) u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u58 Z3195 58),(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5174,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z7124,Z1168,Z1168⟩,Z2241,Z3572⟩,⟨⟨Z300,(R Z5427 u90 90),Z300,Z300⟩,⟨Z1464,(R Z7400 u88 88),Z1464,Z1464⟩,(R Z2504 u104 104),Z3878⟩,⟨⟨Z618,(R (R Z6283 u52 52) u116 116),Z618,Z618⟩,⟨(R Z1763 u102 102),(R Z7646 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2846 127),Z4498⟩,⟨⟨(R u15 Z765 15),Z6915,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2029,(R (R u63 (R Z3247 u59 59) 63) u64 64),(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R (R Z7203 u28 28) u88 88),Z1201,Z1201⟩,Z2330,Z3637⟩,⟨⟨Z369,Z5727,Z369,Z369⟩,⟨Z1501,(R Z7497 u88 88),Z1501,Z1501⟩,Z2541,(R Z4034 u72 72)⟩,⟨⟨Z689,(R (R Z6663 u52 52) u116 116),Z689,Z689⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z7708,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u58 (R u49 Z2920 49) 58),(R (R (R Z4737 u72 72) u76 76) u90 90)⟩,⟨⟨Z864,(R (R Z6968 u52 52) u116 116),Z864,Z864⟩,Z2105,(R u127 Z3299 127),(R (R (R Z4946 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5333 u22 22) u86 86) u90 90),Z141,Z141⟩,⟨(R u58 Z1295 58),(R (R (R Z7235 u28 28) u52 52) u116 116),(R u58 Z1295 58),(R u58 Z1295 58)⟩,(R u38 Z2363 38),Z3699⟩,⟨⟨(R u65 Z452 65),Z5828,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7523 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u113 Z2636 113),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨Z715,(R (R Z6776 u52 52) u116 116),Z715,Z715⟩,⟨(R u38 Z1925 38),(R (R Z7773 u52 52) u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 Z3061 127),(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90)⟩,⟨⟨Z952,Z7014,Z952,Z952⟩,(R u44 Z2138 44),Z3399,(R Z5008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5084 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1048 u22 22),(R Z7089 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R (R Z2186 u108 108) u122 122),Z3493⟩,⟨⟨(R u65 Z237 65),(R (R Z5394 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R (R Z7313 u88 88) u104 104),Z1389,Z1389⟩,(R u63 (R u15 Z2417 15) 63),Z3831⟩,⟨⟨Z512,(R (R Z6019 u52 52) u116 116),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7581 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2804 u86 86) u102 102),(R (R Z4299 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z6867 u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z1948 38),Z3213,(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5183,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),(R (R Z7149 u52 52) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u60 (R u44 Z2252 44) 60),Z3579⟩,⟨⟨(R u15 Z309 15),Z5483,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1470,(R Z7416 u104 104),Z1470,Z1470⟩,(R u113 Z2526 113),Z3882⟩,⟨⟨(R u15 Z634 15),(R (R Z6523 u52 52) u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R Z7663 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2852 127),Z4630⟩,⟨⟨(R u79 Z787 79),(R Z6939 u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2038,(R u127 Z3251 127),(R (R (R Z4921 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5307,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z7208 u88 88) u104 104),Z1235,Z1235⟩,Z2344,Z3644⟩,⟨⟨Z378,Z5739,Z378,Z378⟩,⟨Z1507,(R (R Z7504 u28 28) u88 88),Z1507,Z1507⟩,(R u58 (R u49 Z2549 49) 58),(R (R (R Z4059 u22 22) u76 76) u86 86)⟩,⟨⟨Z693,Z6695,Z693,Z693⟩,⟨(R u38 Z1873 38),(R (R (R Z7715 u52 52) u104 104) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2953 113),(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R Z889 u22 22),(R Z6978 u28 28),(R Z889 u22 22),(R Z889 u22 22)⟩,Z2112,Z3318,(R (R (R Z4951 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u58 Z1306 58),Z7244,(R u58 Z1306 58),(R u58 Z1306 58)⟩,(R u38 Z2368 38),Z3719⟩,⟨⟨Z472,Z5838,Z472,Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7529 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2731 113),Z4194⟩,⟨⟨Z719,(R (R Z6794 u28 28) u88 88),Z719,Z719⟩,⟨(R u38 Z1929 38),(R Z7799 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3127 63),(R (R (R Z4791 u22 22) u72 72) u86 86)⟩,⟨⟨Z967,(R (R Z7024 u52 52) u116 116),Z967,Z967⟩,(R u58 Z2144 58),Z3420,(R Z5033 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5111 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),(R Z7100 u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u44 Z2191 44),Z3517⟩,⟨⟨Z247,(R (R Z5404 u22 22) u86 86),Z247,Z247⟩,⟨Z1425,(R (R (R Z7340 u28 28) u52 52) u116 116),Z1425,Z1425⟩,(R u127 (R u79 Z2443 79) 127),Z3848⟩,⟨⟨(R u79 Z550 79),(R (R Z6091 u52 52) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7610,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2811 63),(R (R Z4310 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),Z6890,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2001,Z3223,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R (R Z7170 u52 52) u116 116),Z1187,Z1187⟩,(R u60 (R u44 Z2261 44) 60),Z3614⟩,⟨⟨(R u79 Z343 79),Z5503,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,(R Z7470 u104 104),Z1490,Z1490⟩,(R u113 Z2530 113),(R Z3982 u72 72)⟩,⟨⟨(R u79 Z648 79),(R (R Z6560 u52 52) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1799 100),(R (R (R (R Z7670 u28 28) u52 52) u104 104) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2880 u52 52) u64 64),Z4658⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6948 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u38 Z2045 38),(R u127 Z3257 127),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5316 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,(R Z7215 u28 28),Z1260,Z1260⟩,(R u38 Z2350 38),Z3670⟩,⟨⟨(R u1 Z415 1),Z5818,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R (R Z7510 u28 28) u88 88),Z1516,Z1516⟩,(R u113 Z2574 113),(R Z4074 u76 76)⟩,⟨⟨Z702,Z6720,Z702,Z702⟩,⟨Z1911,(R Z7741 u104 104),Z1911,Z1911⟩,(R Z2961 u122 122),(R Z4761 u72 72)⟩,⟨⟨(R Z914 u90 90),(R (R Z6989 u52 52) u116 116),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2121,Z3326,(R Z4962 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5356 u22 22) u86 86),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1341,(R (R Z7254 u52 52) u116 116),Z1341,Z1341⟩,Z2380,Z3758⟩,⟨⟨Z482,Z5843,Z482,Z482⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7544 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2743 113),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z723,(R (R Z6815 u52 52) u116 116),Z723,Z723⟩,⟨(R u38 Z1933 38),(R (R Z7812 u52 52) u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3152 127),(R (R (R Z4795 u22 22) u72 72) u86 86)⟩,⟨⟨Z973,Z7040,Z973,Z973⟩,(R u58 (R u44 Z2150 44) 58),Z3451,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5165,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R (R Z7115 u28 28) u52 52) u116 116),Z1129,Z1129⟩,(R Z2236 u108 108),Z3553⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z5411 u22 22) u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z7359 u52 52) u116 116),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R Z2478 u64 64),Z3868⟩,⟨⟨(R u79 Z557 79),(R (R Z6159 u52 52) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R (R Z7636 u28 28) u104 104),Z1712,Z1712⟩,(R u127 Z2834 127),(R Z4406 u90 90)⟩,⟨⟨(R u15 Z761 15),Z6907,(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2024 u104 104),Z3227,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5205 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R (R Z7185 u52 52) u116 116),Z1191,Z1191⟩,Z2305,Z3619⟩,⟨⟨Z359,(R Z5574 u90 90),Z359,Z359⟩,⟨Z1496,(R Z7490 u88 88),Z1496,Z1496⟩,(R u113 Z2536 113),(R Z4006 u72 72)⟩,⟨⟨(R u79 Z659 79),(R (R Z6619 u52 52) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1848 100),Z7689,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z4710⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6955 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2090,(R u127 Z3292 127),(R (R (R Z4940 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5326 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1285 u90 90),(R (R Z7224 u52 52) u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u38 Z2357 38),Z3684⟩,⟨⟨(R u65 Z440 65),Z5823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R (R Z7515 u88 88) u104 104),Z1536,Z1536⟩,(R u49 Z2610 49),(R Z4100 u76 76)⟩,⟨⟨Z709,Z6729,Z709,Z709⟩,⟨(R Z1918 u102 102),(R (R (R Z7751 u52 52) u104 104) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u58 Z2984 58),(R Z4778 u72 72)⟩,⟨⟨Z948,Z6999,Z948,Z948⟩,Z2133,Z3357,(R (R Z4975 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5365 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1366 u28 28) u59 59),Z7270,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,Z2387,Z3762⟩,⟨⟨Z492,Z5853,Z492,Z492⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7550 u88 88) u104 104),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u38 Z2756 38),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z6826 u28 28) u52 52) u116 116),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1937 38),(R (R (R Z7827 u52 52) u104 104) u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3163 127),(R Z4809 u72 72)⟩,⟨⟨Z999,(R (R Z7050 u52 52) u116 116),Z999,Z999⟩,(R u58 Z2155 58),Z3458,(R (R Z5073 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5081 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z7084 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2180,Z3488⟩,⟨⟨(R u65 Z227 65),(R (R Z5370 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R (R Z7290 u52 52) u116 116),Z1376,Z1376⟩,(R Z2400 u102 102),Z3823⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5861,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1655,(R (R Z7571 u28 28) u104 104),Z1655,Z1655⟩,(R Z2800 u102 102),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z6860 u52 52) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z1942 38),(R Z3201 u64 64),(R Z4855 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5175,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,Z7126,Z1171,Z1171⟩,(R u60 (R u44 Z2245 44) 60),Z3574⟩,⟨⟨(R u15 Z302 15),Z5457,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1465,(R (R Z7404 u88 88) u104 104),Z1465,Z1465⟩,(R (R Z2505 u104 104) u108 108),Z3879⟩,⟨⟨(R u15 Z619 15),(R Z6359 u88 88),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,(R Z7648 u28 28),Z1765,Z1765⟩,(R u127 Z2847 127),Z4522⟩,⟨⟨(R u15 Z766 15),(R Z6925 u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u38 Z2032 38),(R u127 Z3248 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5299,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,(R Z7204 u88 88),Z1202,Z1202⟩,Z2339,Z3639⟩,⟨⟨Z372,Z5732,Z372,Z372⟩,⟨Z1503,(R (R (R Z7498 u52 52) u88 88) u116 116),Z1503,Z1503⟩,(R u58 (R u49 Z2546 49) 58),(R Z4038 u72 72)⟩,⟨⟨Z690,(R (R Z6664 u52 52) u116 116),Z690,Z690⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R Z7709 u52 52) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,(R u58 (R u49 Z2921 49) 58),(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R Z886 u22 22),(R Z6972 u28 28),(R Z886 u22 22),(R Z886 u22 22)⟩,Z2107,(R u127 Z3300 127),(R (R (R Z4947 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5335 u22 22) u86 86) u90 90),Z146,Z146⟩,⟨Z1296,(R Z7236 u28 28),Z1296,Z1296⟩,Z2364,Z3703⟩,⟨⟨Z455,Z5829,Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7524 u88 88) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2707 49),(R Z4134 u90 90)⟩,⟨⟨Z716,(R Z6786 u104 104),Z716,Z716⟩,⟨(R u38 Z1926 38),(R (R (R Z7779 u52 52) u104 104) u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3062 127),(R (R (R Z4786 u22 22) u72 72) u86 86)⟩,⟨⟨Z960,(R Z7018 u104 104),Z960,Z960⟩,(R u58 (R u44 Z2139 44) 58),Z3412,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5085 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R Z7091 u88 88),Z1063,Z1063⟩,(R Z2187 u122 122),Z3495⟩,⟨⟨(R u65 Z238 65),(R (R Z5399 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R (R (R Z7317 u52 52) u88 88) u116 116),Z1390,Z1390⟩,(R u63 (R u15 Z2420 15) 63),Z3832⟩,⟨⟨(R u15 Z518 15),(R (R Z6020 u52 52) u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7584,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2805 u86 86) u102 102),(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z6881 u52 52) u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z1950 38),Z3217,(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5186,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),(R Z7154 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u60 (R u44 Z2254 44) 60),Z3591⟩,⟨⟨(R u15 Z320 15),Z5491,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1478,(R (R Z7427 u28 28) u104 104),Z1478,Z1478⟩,(R u113 Z2527 113),Z3884⟩,⟨⟨(R u79 Z645 79),Z6547,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z7664 u28 28) u52 52) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2855,Z4634⟩,⟨⟨(R u79 Z788 79),(R (R Z6943 u52 52) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2039,(R u127 Z3252 127),(R (R Z4923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5309,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z7211 u88 88),Z1236,Z1236⟩,Z2345,Z3647⟩,⟨⟨Z379,Z5740,Z379,Z379⟩,⟨Z1510,(R (R (R Z7505 u28 28) u88 88) u104 104),Z1510,Z1510⟩,(R u58 (R u49 Z2550 49) 58),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨Z694,(R (R Z6703 u52 52) u116 116),Z694,Z694⟩,⟨(R u38 Z1874 38),Z7719,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2955 113),(R (R Z4748 u72 72) u76 76)⟩,⟨⟨Z906,(R (R (R Z6979 u28 28) u52 52) u116 116),Z906,Z906⟩,Z2113,Z3320,(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5348 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u58 Z1307 58),(R (R Z7245 u52 52) u116 116),(R u58 Z1307 58),(R u58 Z1307 58)⟩,Z2375,Z3725⟩,⟨⟨Z475,Z5839,Z475,Z475⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7539 u88 88) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2732 113),Z4210⟩,⟨⟨Z720,(R Z6795 u88 88),Z720,Z720⟩,⟨(R u38 Z1930 38),(R (R (R Z7800 u52 52) u104 104) u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3128 63),(R (R (R Z4792 u22 22) u72 72) u86 86)⟩,⟨⟨Z969,(R (R Z7031 u52 52) u116 116),Z969,Z969⟩,(R u58 Z2146 58),Z3432,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5112 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),(R (R Z7104 u52 52) u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2215 u59 59),Z3521⟩,⟨⟨(R u38 Z262 38),(R (R Z5405 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7345,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3854⟩,⟨⟨(R u79 Z551 79),(R (R Z6092 u52 52) u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7614 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2814 63),Z4358⟩,⟨⟨Z758,(R Z6894 u104 104),Z758,Z758⟩,Z2002,(R Z3224 u122 122),(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5197 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1188,(R Z7174 u88 88),Z1188,Z1188⟩,(R u44 (R Z2264 u36 36) 44),Z3615⟩,⟨⟨(R u79 Z344 79),(R Z5535 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z7471 u52 52) u104 104) u116 116),Z1491,Z1491⟩,(R u113 Z2531 113),(R (R (R Z3986 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R Z6591 u52 52) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1800 100),(R (R Z7671 u28 28) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R Z2883 u64 64),Z4678⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6949 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z2046 38),(R u127 Z3260 127),(R (R (R Z4937 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5320 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1273,Z7216,Z1273,Z1273⟩,Z2351,Z3672⟩,⟨⟨(R u1 Z426 1),Z5819,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1519,(R Z7512 u88 88),Z1519,Z1519⟩,(R u113 Z2577 113),(R Z4078 u76 76)⟩,⟨⟨Z703,Z6721,Z703,Z703⟩,⟨Z1912,(R (R Z7745 u52 52) u116 116),Z1912,Z1912⟩,(R u60 (R u58 Z2977 58) 60),(R Z4762 u72 72)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6993,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2122,Z3327,(R Z4963 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5359 u22 22) u86 86),Z194,Z194⟩,⟨Z1355,Z7255,Z1355,Z1355⟩,Z2381,Z3759⟩,⟨⟨Z483,Z5847,Z483,Z483⟩,⟨Z1606,(R (R Z7546 u88 88) u104 104),Z1606,Z1606⟩,(R u113 Z2744 113),(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨(R u15 Z730 15),(R Z6819 u28 28),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1934 38),(R (R Z7815 u52 52) u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3153 127),(R (R (R Z4796 u22 22) u72 72) u86 86)⟩,⟨⟨Z976,(R Z7041 u28 28),Z976,Z976⟩,(R u44 Z2151 44),Z3452,(R Z5044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,Z7118,Z1130,Z1130⟩,(R Z2237 u108 108),Z3557⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z5412 u22 22) u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z7380 u52 52) u104 104) u116 116),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R (R Z2501 u104 104) u108 108),Z3873⟩,⟨⟨(R Z562 u76 76),(R (R Z6160 u52 52) u116 116),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1736 u36 36),(R (R (R Z7640 u28 28) u52 52) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z2837 127),Z4454⟩,⟨⟨(R u15 Z762 15),Z6909,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2025 u104 104),(R Z3228 u122 122),(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5207 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R Z7190 u28 28),Z1192,Z1192⟩,Z2319,Z3620⟩,⟨⟨Z360,(R Z5577 u90 90),Z360,Z360⟩,⟨Z1497,(R Z7491 u88 88),Z1497,Z1497⟩,(R u113 Z2537 113),(R Z4018 u72 72)⟩,⟨⟨(R u79 Z660 79),(R (R Z6620 u52 52) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z7693,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,(R (R Z2909 u88 88) u104 104),Z4718⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6956 u52 52) u88 88) u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2093,(R u127 Z3293 127),(R (R (R Z4941 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1286 u90 90),(R Z7227 u28 28),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2358,Z3686⟩,⟨⟨(R u65 Z441 65),Z5824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1542,(R Z7516 u88 88),Z1542,Z1542⟩,(R u113 Z2632 113),(R Z4106 u76 76)⟩,⟨⟨Z711,(R (R Z6745 u52 52) u116 116),Z711,Z711⟩,⟨(R Z1919 u102 102),(R Z7752 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u58 Z2990 58),(R Z4780 u72 72)⟩,⟨⟨Z949,(R (R Z7006 u52 52) u116 116),Z949,Z949⟩,Z2134,Z3394,(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5366 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R Z7272 u104 104),Z1369,Z1369⟩,Z2390,Z3763⟩,⟨⟨Z503,Z5854,Z503,Z503⟩,⟨Z1644,(R Z7553 u88 88),Z1644,Z1644⟩,(R u38 Z2767 38),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z6827 u28 28),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1938 38),(R Z7828 u104 104),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3164 127),(R (R Z4819 u72 72) u90 90)⟩,⟨⟨Z1004,Z7057,Z1004,Z1004⟩,(R u58 Z2156 58),Z3460,(R (R (R Z5074 u22 22) u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5082 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z7085 u88 88),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,(R (R Z2183 u108 108) u122 122),Z3489⟩,⟨⟨(R u65 Z232 65),(R (R Z5372 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,(R Z7307 u88 88),Z1377,Z1377⟩,Z2401,Z3829⟩,⟨⟨(R Z510 u90 90),Z5863,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1656 u88 88),(R Z7574 u28 28),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2802 u86 86) u102 102),(R (R Z4297 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6865 u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u38 Z1943 38),Z3211,(R Z4876 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5177,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,Z7131,Z1174,Z1174⟩,(R u60 (R u44 Z2248 44) 60),Z3575⟩,⟨⟨(R u15 Z305 15),Z5458,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1466,(R Z7411 u28 28),Z1466,Z1466⟩,(R u49 Z2524 49),Z3880⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6482 u28 28) u52 52) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u36 36),(R Z7650 u28 28),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2849 127),Z4538⟩,⟨⟨(R u15 Z767 15),(R (R Z6929 u52 52) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u38 Z2033 38),(R u127 Z3249 127),(R Z4917 u76 76)⟩⟩,⟨⟨⟨Z87,Z5303,Z87,Z87⟩,⟨(R Z1203 u22 22),(R Z7205 u88 88),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2342,Z3641⟩,⟨⟨Z375,Z5735,Z375,Z375⟩,⟨Z1504,(R (R Z7501 u28 28) u88 88),Z1504,Z1504⟩,(R u49 Z2547 49),(R (R (R Z4057 u22 22) u76 76) u86 86)⟩,⟨⟨Z691,(R (R Z6691 u52 52) u116 116),Z691,Z691⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z7710,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,(R u49 Z2932 49),(R (R Z4744 u72 72) u76 76)⟩,⟨⟨(R Z887 u22 22),(R Z6974 u28 28),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2108,(R Z3316 u124 124),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5336 u22 22) u86 86) u90 90),Z152,Z152⟩,⟨(R u58 Z1297 58),Z7238,(R u58 Z1297 58),(R u58 Z1297 58)⟩,(R u38 Z2365 38),Z3704⟩,⟨⟨Z465,Z5831,Z465,Z465⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7527 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2719 49),Z4158⟩,⟨⟨Z717,(R (R Z6790 u52 52) u116 116),Z717,Z717⟩,⟨(R u38 Z1927 38),(R Z7780 u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3063 127),(R (R (R Z4787 u22 22) u72 72) u86 86)⟩,⟨⟨Z964,(R (R (R Z7019 u52 52) u104 104) u116 116),Z964,Z964⟩,(R u44 Z2140 44),Z3417,(R Z5031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5087 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,(R (R (R Z7092 u52 52) u88 88) u116 116),Z1064,Z1064⟩,(R (R Z2188 u108 108) u122 122),Z3496⟩,⟨⟨(R u65 Z239 65),(R (R Z5400 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z7320 u28 28),Z1392,Z1392⟩,(R u63 (R u15 Z2421 15) 63),Z3842⟩,⟨⟨(R u15 Z519 15),Z6031,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7590 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2806,(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z6887 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1977,Z3218,(R Z4883 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5189,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z7155 u52 52) u104 104) u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u44 Z2255 44),Z3596⟩,⟨⟨(R u79 Z340 79),Z5495,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,Z7436,Z1479,Z1479⟩,(R u113 Z2528 113),Z3885⟩,⟨⟨(R u79 Z646 79),Z6555,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1797 100),(R Z7665 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2859,Z4636⟩,⟨⟨(R u79 Z794 79),(R Z6946 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2040,(R u127 Z3253 127),(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1239,(R (R (R Z7212 u52 52) u88 88) u116 116),Z1239,Z1239⟩,Z2347,Z3661⟩,⟨⟨Z406,Z5747,Z406,Z406⟩,⟨Z1512,(R (R Z7508 u28 28) u88 88),Z1512,Z1512⟩,(R u49 Z2551 49),(R (R Z4066 u76 76) u90 90)⟩,⟨⟨Z695,(R (R Z6704 u52 52) u116 116),Z695,Z695⟩,⟨(R u38 Z1875 38),Z7728,(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u113 Z2956 113),(R (R (R Z4752 u22 22) u72 72) u86 86)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z6980 u28 28),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2115,Z3324,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5349 u22 22) u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u58 Z1308 58),Z7249,(R u58 Z1308 58),(R u58 Z1308 58)⟩,Z2377,Z3739⟩,⟨⟨Z476,Z5840,Z476,Z476⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7542 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2733 113),Z4242⟩,⟨⟨Z721,(R Z6802 u88 88),Z721,Z721⟩,⟨(R u38 Z1931 38),(R Z7801 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3140 63),(R (R (R Z4793 u22 22) u72 72) u86 86)⟩,⟨⟨Z970,(R (R Z7034 u52 52) u116 116),Z970,Z970⟩,(R u44 Z2147 44),Z3434,(R Z5039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5141,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),(R Z7107 u28 28),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2229,Z3546⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5408 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R Z1442 u90 90) u124 124),Z7349,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u127 (R u79 Z2447 79) 127),Z3861⟩,⟨⟨(R u79 Z555 79),Z6147,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7615 u52 52) u104 104) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2815 63),(R Z4378 u90 90)⟩,⟨⟨(R u15 Z759 15),(R (R Z6898 u52 52) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2015,(R Z3225 u122 122),(R Z4890 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5201 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1189,(R Z7176 u28 28),Z1189,Z1189⟩,Z2295,Z3616⟩,⟨⟨(R u79 Z346 79),(R Z5569 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1494,(R (R Z7486 u52 52) u116 116),Z1494,Z1494⟩,(R u113 Z2533 113),(R (R (R Z3988 u22 22) u72 72) u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6592 u52 52) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,(R Z7683 u28 28),Z1808,Z1808⟩,(R (R Z2906 u104 104) u116 116),Z4682⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6951 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2050,(R u127 Z3261 127),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5323 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1282 u90 90),(R Z7220 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u38 Z2353 38),Z3680⟩,⟨⟨(R u65 Z434 65),Z5820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R Z7513 u88 88),Z1529,Z1529⟩,(R (R Z2593 u116 116) u122 122),(R Z4090 u76 76)⟩,⟨⟨Z705,Z6727,Z705,Z705⟩,⟨Z1913,Z7746,Z1913,Z1913⟩,(R u60 (R u58 Z2978 58) 60),(R (R (R Z4768 u22 22) u72 72) u86 86)⟩,⟨⟨Z917,(R Z6994 u104 104),Z917,Z917⟩,Z2130,Z3351,(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5360 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1362 u28 28),(R Z7265 u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2384,Z3760⟩,⟨⟨Z484,Z5849,Z484,Z484⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7548 u88 88) u104 104),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u113 Z2745 113),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6821 u28 28),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1935 38),(R (R (R Z7820 u52 52) u104 104) u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3154 127),(R (R (R Z4798 u22 22) u72 72) u86 86)⟩,⟨⟨Z982,Z7042,Z982,Z982⟩,(R u58 (R u44 Z2152 44) 58),Z3454,(R Z5051 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5172,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,Z7120,Z1132,Z1132⟩,(R Z2238 u108 108),Z3560⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5414 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7381 u104 104),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R (R Z2502 u104 104) u108 108),Z3874⟩,⟨⟨(R u44 Z580 44),(R Z6208 u104 104),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u100 Z1752 100),(R Z7644 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u127 Z2840 127),Z4458⟩,⟨⟨(R u15 Z763 15),(R Z6910 u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2027 u104 104),(R Z3229 u122 122),(R Z4898 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5231 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,Z7191,Z1199,Z1199⟩,Z2326,Z3632⟩,⟨⟨Z365,(R Z5581 u90 90),Z365,Z365⟩,⟨Z1499,(R Z7493 u88 88),Z1499,Z1499⟩,(R u113 Z2538 113),(R Z4022 u72 72)⟩,⟨⟨Z671,(R (R (R Z6643 u52 52) u104 104) u116 116),Z671,Z671⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z7695,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6957 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2102,(R u127 Z3294 127),(R (R (R Z4944 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R (R Z7231 u28 28) u104 104),Z1287,Z1287⟩,(R u38 Z2359 38),Z3688⟩,⟨⟨(R u65 Z446 65),Z5825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7518 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u113 Z2633 113),(R Z4110 u76 76)⟩,⟨⟨Z712,(R Z6750 u88 88),Z712,Z712⟩,⟨(R Z1920 u102 102),Z7755,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3056 127),(R Z4781 u72 72)⟩,⟨⟨Z950,(R Z7009 u104 104),Z950,Z950⟩,Z2135,Z3395,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5367 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,(R Z7274 u104 104),Z1370,Z1370⟩,Z2393,Z3765⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5856,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1645,(R Z7562 u88 88),Z1645,Z1645⟩,(R Z2775 u22 22),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z6832 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1939 38),(R (R (R Z7830 u52 52) u104 104) u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3166 127),(R (R Z4822 u72 72) u90 90)⟩,⟨⟨Z1010,Z7071,Z1010,Z1010⟩,Z2167,Z3463,(R (R Z5076 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18406 ok18406)
