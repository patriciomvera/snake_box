import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 1062950674377801784) (lf 57349)) (node (lf 12953329809) (lf 116553870114840) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 963875879816708160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 6936723446222775697420) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92918464454789) (lf 3178857) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094042149) (lf 85768349843484) (lf 4094042149) (lf 4094042149)) (node (lf 131405666967755) (lf 74773770788872) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663525072) (lf 1062930883168043028) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114909770817673) (lf 79171279847440) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661834773) (lf 9298023796645367906344) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 91266445205542) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 936849882931986468) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 116557896908816) (lf 14698373275) (lf 14698373275)) (node (lf 11584834534455804051482) (lf 1080963973643681844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12839492372788973043740) (lf 630578717843881992) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952513) (lf 891813885987192880) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3211591) (lf 103361878491196) (lf 1597579)) (node (lf 100617059377319) (lf 927847081589604376) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910645915652) (lf 14227865684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 8707664920497642422284) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 117658213859356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756686) (lf 909804096918732812) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727329415253) (lf 846758101591228436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 7084306408210998558736) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 8855401018067335692328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 12818743344) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 107759119400996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638229) (lf 963849491537641488) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 16107044916) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1062924286098178056) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 103361878130736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 113256140750872) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 8707745985290935238668) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 4362477609) (lf 95668786282536) (lf 4362477609) (lf 4362477609)) (node (lf 133605092925651) (lf 945837291984273428) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 828753594659684388) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 7895990169053459496976) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 8855256906177794457646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120868889) (lf 936856481008582724) (lf 8120868889) (lf 8120868889)) (node (lf 909407) (lf 129750157590564) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 864776894657298456) (lf 270359) (lf 270359)) (node (lf 68723570810909) (lf 8855301946572114755638) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 74774575710216) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 114356189265968) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 1117024657037197336) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519691862294538) (lf 9298239993616737894484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 945837291111481364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 1597536) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319405306755432466) (lf 7084369471799921393704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433491) (lf 111057050353700) (lf 7852433491) (lf 7852433491)) (node (lf 140754200477880) (lf 115454224236580) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1677893641) (lf 819734303461523472) (lf 1677893641) (lf 1677893641)) (node (lf 66524279119897) (lf 7896161322331974303790) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 111058459811914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 936839988938145830) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 963862685005709336) (lf 1564823) (lf 1564823)) (node (lf 1581247) (lf 9150666026733141884986) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 666609718449569804) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 882803391284674610) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 882808888037507132) (lf 90119)) (node (lf 417827) (lf 136347495333912) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1116998268757999680) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 828739301008605196) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 756683911430455428) (lf 3309929) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365937) (lf 102265050841116) (lf 7315365937) (lf 7315365937)) (node (lf 131405666967695) (lf 666609717040283660) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896947) (lf 7231925398996240449556) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155233932) (lf 6198808649475800924176) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412501) (lf 11275075624) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 105015977410608) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727732084829) (lf 882808885621522468) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 131951059927056) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107379) (lf 102261024309300) (lf 12685107379) (lf 12685107379)) (node (lf 139103053717661) (lf 666607514057605128) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195139) (lf 990893079265738800) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8117513256112264724548) (lf 872488965)) (node (lf 127005875314855) (lf 1080969471201902616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 119861129461846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389533805) (lf 8707691942095406694412) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946263557) (lf 3375481) (lf 1946263557) (lf 1946263557)) (node (lf 131403384938639) (lf 136349911810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 1062954524816015372) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 891794097865015316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 7895963147455695224848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1080956277062631464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 97864320278578) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104127525053) (lf 108859436351524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719763613) (lf 981863890047156240) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 1080977167783411764) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 747672311913824264) (lf 6510223393) (lf 6510223393)) (node (lf 3293461) (lf 107759119401008) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999399) (lf 1080980466318344216) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027366537) (lf 9150539936938691559502) (lf 14027366537) (lf 14027366537)) (node (lf 16175194347) (lf 990868891620835340) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 107212047581200) (lf 9731956871) (lf 9731956871)) (node (lf 7583834161) (lf 783718700582027304) (lf 7583834161) (lf 7583834161)) (node (lf 133604958691475) (lf 81371645861908) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 936839987327189028) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 9297942718657935556624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 7600923345159537033262) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248956272664) (lf 1062957277017636932) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105583) (lf 891803990382477350) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 981870486713761816) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 136351656640566) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 846751503716155400) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 115455700910128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 92369446043676) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053962173398212802) (lf 9150666042126304673878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991999184944) (lf 81371645378580) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44533509398537) (lf 702640708586242064) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 7084387486198430908456) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 6979837988) (lf 51132995624981) (lf 51132995624981)) (node (lf 17181909176) (lf 7785021476) (lf 17181909176) (lf 17181909176))) (node (node (lf 1946378259) (lf 837748701971038224) (lf 1946378259) (lf 1946378259)) (node (lf 66524279021593) (lf 9298113871936450363438) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 115455701016658) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 91267250585638) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 1134999473395925016) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 828739301008506892) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 1062947376379822130) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707773033276978577468) (lf 1106053)) (node (lf 30239724216359) (lf 100062001020952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 909804095509233676) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 7315169293) (lf 7600923335263932383260) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297806) (lf 76972189679628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 8707664924895688933396) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 7895909104260166680592) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 927833888658145320) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960574963860) (lf 114354578513968) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329235005) (lf 945859281344233508) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 927820694518611984) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16845873339) (lf 105559559241780) (lf 16845873339) (lf 16845873339)) (node (lf 138553297895580) (lf 747672307484622856) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326211) (lf 882808885621522480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 107759925002308) (lf 1409392645)) (node (lf 1035927981531660455) (lf 14227767320) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12027736546106338197510) (lf 138552827412566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 7453331359479384997900) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719377) (lf 9150539909450900865052) (lf 3288719377) (lf 3288719377)) (node (lf 131955422773392) (lf 81370236092436) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582258228) (lf 8117513229723985657876) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46731190542357) (lf 9297915697060171284496) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9298239969427482083368) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272597) (lf 882808887433527356) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513899808129212) (lf 1062963868517138468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 1116971880478933008) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575925) (lf 1080980466318344244) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 846751500763267080) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 945864778902454320) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 1080981565829988376) (lf 57727649128485) (lf 57727649128485)) (node (lf 13289160840) (lf 9150666037728258162766) (lf 13289160840) (lf 13289160840)) (node (lf 16040943823) (lf 747678904554389524) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 286744) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 819747494782468136) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206034056162730178) (lf 6375735332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 91267250044964) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 954842291477315600) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 91267250126886) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1134992876326060056) (lf 1319067) (lf 1319067)) (node (lf 1135012671898730652) (lf 7600923351756606799930) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 990866692597579784) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 1062970465587003440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115119) (lf 8855193845887406506012) (lf 15772115119) (lf 15772115119)) (node (lf 8634058124478159274122) (lf 666607518017028104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279994892218925104) (lf 846758097833033748) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072136) (lf 819734300642705424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133053122240658) (lf 105564391079976) (lf 133053122240658) (lf 133053122240658)) (node (lf 6241820741) (lf 129749620613156) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 891810587452260388) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 7600923328666862616592) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297257) (lf 1080959575597514798) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 1062970465587028060) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 909824986230177840) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 954858784151683096) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 138551351017536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 909804095509135372) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 846777892800528440) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 8707809062073997606972) (lf 1138823)) (node (lf 56628540203047) (lf 864793387331960856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221260487139394) (lf 131955220676686) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1958123) (lf 76972793659404) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 1351139265865973772) (lf 9150449837458353291292) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 62128917192783) (lf 846753702135431180) (lf 62128917192783) (lf 62128917192783)) (node (lf 1126035163082014898) (lf 7231970434992514236436) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10403094675) (lf 9150287701274697891856) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 954855486422417448) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 12818645040) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 103361878130724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 8855391997673941401616) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 14227767348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 846751500763168776) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 945859281344233520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1062964968565866578) (lf 4630683653)) (node (lf 1384489) (lf 16107044888) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 16107044960) (lf 13893165191) (lf 13893165191)) (node (lf 138554371817700) (lf 846753702739410956) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 3441021) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695688745) (lf 9298239962830412316700) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 81371645935636) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 7084333429808762830864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 954858784151732270) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272537) (lf 1062952873400983612) (lf 6510272537) (lf 6510272537)) (node (lf 1056879) (lf 120953259130916) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939724) (lf 9298275985030361579536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389140541) (lf 1135039055815114804) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 936823494652854280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 108859436351536) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3293529) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 1135026961187029016) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033081278475) (lf 8855419056655101018196) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 846758097832935444) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 1116999921246863400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 963862685005807656) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 103360468844580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 107756703318052) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642887) (lf 1134986279256490000) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 131953073193006) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 108859436556358) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 846767996390572070) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 837761893560287256) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 129750157590576) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098951421956) (lf 3162467) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15704998062) (lf 8855220867485170778140) (lf 15704998062) (lf 15704998062)) (node (lf 44535523139599) (lf 882780300131205128) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663541484) (lf 936830091722620948) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 114908697059465) (lf 927820693310210064) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 8043645199630836695080) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704818709) (lf 860288695038050342) (lf 5704818709) (lf 5704818709)) (node (lf 16980599003) (lf 97864319909924) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 864791188308672564) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 7785480287) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 1062947375842476080) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 1116988373152940056) (lf 6509830161) (lf 6509830161)) (node (lf 141300197728441) (lf 7896161332227578953792) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 76972793561100) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 936849884542795832) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1062950674914705464) (lf 90117)) (node (lf 105563922071696) (lf 117653515960344) (lf 105563922071696) (lf 105563922071696)) (node (lf 1153027620231151776) (lf 8855401031261475225664) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 747674510937079820) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731907717) (lf 3211625) (lf 9731907717) (lf 9731907717)) (node (lf 3288637453) (lf 1080949679992504348) (lf 3288637453) (lf 3288637453)) (node (lf 114912858300559) (lf 1062924286098661384) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 81371645476884) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 1080943082922508304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299827) (lf 113260972589096) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 105014501474342) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 101162049536036) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 117657408552976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751533025091634) (lf 1116992771199516724) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053766869) (lf 6789032397843495747592) (lf 139103053766869) (lf 139103053766869)) (node (lf 1157563659344281792) (lf 909828284765110320) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1062952873937961020) (lf 1597587)) (node (lf 96218610196615) (lf 954868679756480536) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369674949) (lf 131955623329876) (lf 15369674949) (lf 15369674949)) (node (lf 7584194667) (lf 6936804511016068513804) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957195) (lf 3309941) (lf 1140957195) (lf 1140957195)) (node (lf 11745419407) (lf 119857237147676) (lf 11745419407) (lf 11745419407)) (node (lf 1513262256791076880) (lf 936825694683004940) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727329415221) (lf 7748515297854340235284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 92368640737296) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150548923247225389096) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 7785406512) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 1062957271447273508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 8855401004873196158992) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 16643981364) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 74774575611912) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 891820483057057840) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 1080977167783411736) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027382981) (lf 138555109113976) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 8707754992490189996044) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 7600842277067709333544) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 990873288258060308) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 846767993437601828) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 783705506442493968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 7822257252446690033710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967193) (lf 945863680263340100) (lf 8120967193) (lf 8120967193)) (node (lf 115457138689183988937637950) (lf 828753594659766310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 10469212184) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 9150449851752004452406) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 801715508247674888) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1062963868517138480) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513416) (lf 6420223628153316507676) (lf 101166412513416) (lf 101166412513416)) (node (lf 99740291233317385788735498) (lf 1080981565830070358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 990873288056274964) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175837705) (lf 16644595832) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319406406267060242) (lf 100066832859176) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5704933397) (lf 114355585286180) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477880) (lf 120952453464100) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410069) (lf 8855256889685120040976) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 954858784957300782) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 114356189388880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 8707800042780114944038) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 92365419511832) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 113262583201856) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 747674506507878412) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 891810590539431986) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 8707746011679214305340) (lf 155655)) (node (lf 3557105701) (lf 864791188308672536) (lf 3557105701) (lf 3557105701)) (node (lf 614467) (lf 1135012667535917120) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 846753699786522636) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 7315267597) (lf 837755299040804892) (lf 7315267597) (lf 7315267597)) (node (lf 113813078204559) (lf 105012755988492) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 7305712375291212873748) (lf 8255332403) (lf 8255332403))) (node (node (lf 936836693155233928) (lf 6420169578360718196752) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538930286629) (lf 131952670539816) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330671253) (lf 107764957872176) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889558109) (lf 891816085010481188) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85835946946058649289785356) (lf 136349106503696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 1080966172666970164) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944788) (lf 666607514862911496) (lf 138553297944788) (lf 138553297944788)) (node (lf 3219847) (lf 101162049536048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 945863681672626244) (lf 1409359877)) (node (lf 100617059360903) (lf 1116998268757737496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 14362083414) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 828739305035202572) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 1062926485121916940) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 936830093333495828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 756683908678221840) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1116985074618466344) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 105015709335608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606910172) (lf 111057654333476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 103914386137229) (lf 9150566924451595370512) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 963886874261880884) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 8707610875103090622472) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326229) (lf 1062957271447273520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1135023662652096536) (lf 57727112241161) (lf 57727112241161)) (node (lf 13960265924) (lf 9298113889528636407886) (lf 13960265924) (lf 13960265924)) (node (lf 16175194343) (lf 1062926485121990668) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 9664225296) (lf 11745239183) (lf 11745239183)) (node (lf 7583703057) (lf 8855220874082240544808) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 105014500835364) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 990883183660941348) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747780) (lf 819734300642934800) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136309) (lf 7822284274044454305838) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1062957271447494724) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 936839987327270950) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 85768349646872) (lf 778263) (lf 778263)) (node (lf 139101174472861) (lf 8855392018564662329398) (lf 139101174472861) (lf 139101174472861)) (node (lf 1089999768121016514) (lf 8707709954294892953608) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326245) (lf 1062964968028782640) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 7822176177757792567324) (lf 101166412513416) (lf 101166412513416)) (node (lf 981897982089117834) (lf 1117024657037197408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225344864161882050265136) (lf 747678905225494548) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82208726765350394861289480) (lf 756683904919994384) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 837761896110571560) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 12818645028) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 828760191729549348) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 8855274904083629555728) (lf 3959660571) (lf 3959660571)) (node (lf 94298575369917379513745432) (lf 963865984212058158) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 53332555817045) (lf 1062964968028889170) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 828760191729549360) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 95661001654296) (lf 2214830097) (lf 2214830097)) (node (lf 35738222010417) (lf 12885688384) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986815079) (lf 846753699786424332) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 7674692312553558081592) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 936852083566051388) (lf 1138821)) (node (lf 30239321546759) (lf 1080963973643681816) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663171) (lf 116562057658446) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 936825693676109836) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155211) (lf 3375473) (lf 1155211) (lf 1155211)) (node (lf 7315365901) (lf 7822284264148849655836) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092566125265038) (lf 860285394758287372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 801722105317441556) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 8043483056850111528976) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 8855364989270316662824) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112082825364) (lf 114355585286192) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792889672658419772) (lf 990895278289027108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 8855364976076177129488) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393243) (lf 1080969471201902644) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 74770012209160) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 891816085010481200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 1062963868517335120) (lf 2483134469)) (node (lf 1035923583082487942) (lf 14362001432) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027736550504384708614) (lf 14630518874) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 7674692288364302270476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3375485) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 963856088607408156) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 945837293393559572) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 783705503489703952) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 9298275998224501112872) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885333) (lf 945859282216828988) (lf 8120885333) (lf 8120885333)) (node (lf 1139548160517701820) (lf 114356994572324) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6936696433977169445004) (lf 1134986279256850448) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 1135023662652096564) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 882780298319101960) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 990900775847247920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1117010363385823256) (lf 31338833158153) (lf 31338833158153)) (node (lf 13960265864) (lf 9298239990318203011150) (lf 13960265864) (lf 13960265864)) (node (lf 16040943791) (lf 81367081975828) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 548888) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446929) (lf 864783491727261736) (lf 62126769446929) (lf 62126769446929)) (node (lf 8043744303020015894674) (lf 105015708942372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147497) (lf 97859890708516) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 963849490866274320) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 9150449847353957941294) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 990900776048754758) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 7305739406784581795878) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 783718697226534936) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 7822284280641524072506) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 1062924286098735112) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 120954064437296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772016779) (lf 9150341751067296202780) (lf 15772016779) (lf 15772016779)) (node (lf 1695823) (lf 74773166325768) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 882786895388868628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849055752) (lf 837748699420622864) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133053390676114) (lf 7600923341861002149928) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852499029) (lf 7785406500) (lf 7852499029) (lf 7852499029)) (node (lf 8255135803) (lf 936846584397053988) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 7822284257551779889168) (lf 10537361547) (lf 10537361547)) (node (lf 136902151184553) (lf 1116988373153349678) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 120954064461916) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 936846584397054000) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 963865983540641816) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 8855365002464456196160) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 936825693676011532) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 7748515317645549535288) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 945859283626115132) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 12482723864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459212463387459588) (lf 136353267253326) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250187) (lf 1062926485121531916) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269899) (lf 3539313) (lf 1269899) (lf 1269899)) (node (lf 1351139265865875468) (lf 9298023790048298139676) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 53331750412305) (lf 882810539720867852) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 7674692292762348781588) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 9297861653864642740240) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 8855392010868080934952) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839151175) (lf 6980100144) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792886373586534460) (lf 936856480001851428) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 9150539902853831098384) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 14362001460) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 882780298319003656) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 990895278289027120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 129750157590632) (lf 4630814725)) (node (lf 26940786663461) (lf 16643981336) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 16643981408) (lf 15503909063) (lf 15503909063)) (node (lf 138554573168868) (lf 8707709956493916209164) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798148) (lf 3506557) (lf 85771571798148) (lf 85771571798148)) (node (lf 35737416622097) (lf 9298275991627431346204) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 891794096455729172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1062930883705405460) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 95667175669776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 95663954493486) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885273) (lf 103361878417468) (lf 8120885273) (lf 8120885273)) (node (lf 1056863) (lf 1062970465587003428) (lf 1056863) (lf 1056863))) (node (node (lf 8117414155484147122316) (lf 756690501989793816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 105565330604086) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 990866690986606600) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 111058459639856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3342681) (lf 10134560903) (lf 10134560903)) (node (lf 57728186064937) (lf 131948912312344) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175328519692063694914) (lf 1080980466318442580) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 882786895388770324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 92365419610152) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 107758515421220) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 108856349163556) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429905047) (lf 7084369458605781860368) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542169) (lf 136351119769646) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855819) (lf 936859779543466058) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 8707709970787567370278) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 864783491727163416) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 12483035194) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 6789068428839538032652) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 6936804531906789441586) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 92918464454791) (lf 92918464454791)) (node (lf 15704899722) (lf 837755296490618908) (lf 15704899722) (lf 15704899722)) (node (lf 100949364644900102929465414) (lf 891787499385962504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990160) (lf 945837291111579668) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 88520417976457) (lf 954842291477086224) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 864783493874843688) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433429) (lf 1004417077253636134) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 846777889042399268) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 9150449830861283524624) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780456) (lf 12214255668) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12839492374438441861204) (lf 129750157590623) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050817) (lf 97864319909936) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 100059182432280) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728417) (lf 954868680561950784) (lf 141300197728417) (lf 141300197728417)) (node (lf 15503777959) (lf 1062926485121433612) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 8707800052675719594040) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 7674728343549600366652) (lf 286725)) (node (lf 303139) (lf 6442876952) (lf 303139) (lf 303139)) (node (lf 1153027620231119008) (lf 9150548936441364922432) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 8707610877302113878028) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342520453) (lf 3228009) (lf 11342520453) (lf 11342520453)) (node (lf 7315267621) (lf 1134992876326256668) (lf 7315267621) (lf 7315267621)) (node (lf 131405666967751) (lf 74774576095240) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679251) (lf 6789203541226405904404) (lf 7852679251) (lf 7852679251))) (node (node (lf 7674566190327676371080) (lf 1116971880478343184) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785989) (lf 105015306240048) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298289549712696230074) (lf 1062950674377408548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 119856431841296) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 864793387331960884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 6936606350433440595976) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 936849882931986480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 873778601320824964) (lf 3260743) (lf 936856481612562500) (lf 873778601320824964)) (node (lf 127005338443943) (lf 963875879145439256) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295801989) (lf 136353669906516) (lf 14295801989) (lf 14295801989)) (node (lf 8389501035) (lf 7231952416195958210572) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946263563) (lf 3342709) (lf 1946263563) (lf 1946263563)) (node (lf 16040452263) (lf 10469769244) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099088) (lf 990868890211549196) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 64329148440629) (lf 8117450179329202356244) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14161240211) (lf 7600815242275805528080) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9298122875837170237480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 846774592856358962) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 107759924707364) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 9150548910053085855760) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124085) (lf 16912449588) (lf 4094124085) (lf 4094124085)) (node (lf 6510321697) (lf 747672308155727880) (lf 6510321697) (lf 6510321697)) (node (lf 3522833) (lf 936856480001851440) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1117005965339246616) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 954876377143345230) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 8707800028486463782924) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 7583703081) (lf 7822203205952626606120) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 81370840555540) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 882796790993436708) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558702747794) (lf 8855220860888101011472) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515577) (lf 8855274920576303972398) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272724) (lf 990899676537126980) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105595) (lf 846767993437683750) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 954848888546885656) (lf 778273) (lf 778273)) (node (lf 106115557187741) (lf 116560447045686) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 828737105206640648) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 114356994572336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 11208417415) (lf 11208417415)) (node (lf 12349415590) (lf 756690502795198492) (lf 12349415590) (lf 12349415590)) (node (lf 129207314800843) (lf 1117010363385905238) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722499121) (lf 81370840072212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 1080977167783411747) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 8855256902879259574312) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 115455096930340) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712122552) (lf 6979715108) (lf 16712122552) (lf 16712122552))) (node (node (lf 3825410057) (lf 9150404794865009737744) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023593) (lf 8855392014166615818286) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 1062963868517261392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 990883184466690086) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 1080956277062172696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 116561118134336) (lf 1564855) (lf 1564855)) (node (lf 15839568068) (lf 76969035464716) (lf 15839568068) (lf 15839568068)) (node (lf 3326257) (lf 936846586813218866) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 882808888842813500) (lf 155659)) (node (lf 88255274414891845003001860) (lf 12214255640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9150666030031676768320) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 882782497342357516) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3195245) (lf 5033271307) (lf 5033271307)) (node (lf 4093943821) (lf 9297996768450533867548) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125297862) (lf 76972189581324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 7674647256766074994708) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155217544) (lf 702640710196887568) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286613) (lf 136350717116456) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960574963908) (lf 107758515421232) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329366109) (lf 909830483788398628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 138548129792016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 12885426228) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510666338460) (lf 6567707497755597504520) (lf 121510666338460) (lf 121510666338460)) (node (lf 3285391) (lf 1062950674377408560) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 990899677946413124) (lf 2483101701)) (node (lf 127005875364007) (lf 1135012667535654936) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504854511682) (lf 131955757547606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 7231970430594467725324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719401) (lf 954848889352650780) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595473) (lf 105012756643852) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329169461) (lf 8707800032884510294036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465171) (lf 8855193839290336739344) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 1134999473396383784) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 101162049855544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606910140) (lf 1062960569982205988) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 121506572181645) (lf 9298140877041540218896) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 981901273039798324) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 801715503818473480) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 107759924707376) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 981902372551442456) (lf 31339370061861) (lf 31339370061861)) (node (lf 114362498449544) (lf 963883576398102606) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194319) (lf 76973599424524) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 9150368779262130241576) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953375891) (lf 91265840758820) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 91266444738596) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 864770297587728400) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 7896071250339426730030) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 107759924928580) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 91266444820518) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 1080949679992307736) (lf 778255) (lf 778255)) (node (lf 105565801365660) (lf 9150666024534118629430) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 882780300735184904) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 115456506216496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 12349415560) (lf 7895963154052764991516) (lf 12349415560) (lf 12349415560)) (node (lf 1053955576127045770) (lf 9298276037806919712880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991998988336) (lf 801722100888240148) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429028706310520840) (lf 783705503086870544) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102266796662930) (lf 8855274917277769089064) (lf 102266796662930) (lf 102266796662930)) (node (lf 46734814781461) (lf 6980100132) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 846774590507466788) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719529) (lf 8855401021365870575662) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057755) (lf 115456506323026) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 846774590507466800) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 864786790262095896) (lf 4362346525) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 131954281152576) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274567) (lf 882782497342259212) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 846777891995222072) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8707800054874742849596) (lf 1204357)) (node (lf 56628540153895) (lf 1116992771199516696) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728707) (lf 117661569302606) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 945832893065068556) (lf 1941739) (lf 1941739))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 1351112876781502476) (lf 864776896805077020) (lf 1351112876781502476) (lf 1351112876781502476)) (node (lf 8781650092016033906830) (lf 801717705861644300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 6936804515414115024916) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 702640713149677584) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 9150512894450206359592) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 115461539381296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658288700) (lf 103361072824356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 9150512881256066826256) (lf 103914386186389) (lf 103914386186389)) (node (lf 12550824091) (lf 1116998268757737524) (lf 12550824091) (lf 12550824091)) (node (lf 794719) (lf 801715503818375176) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 909830483788398640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 114356994768976) (lf 4630618117)) (node (lf 1035927981128999046) (lf 14630469656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14430101703) (lf 136354072559706) (lf 14430101703) (lf 14430101703)) (node (lf 131957302051044) (lf 7748479264659274694668) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 3391869) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 9150566931048665137180) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 105013292957716) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 990873289667346452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 6715398548333900709904) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 819750793317351470) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167513) (lf 990895278490615868) (lf 5839167513) (lf 5839167513)) (node (lf 1153060608667254972) (lf 990907372917112868) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117288054694580748428) (lf 9150666003643397701648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 117654187327540) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 891787497708060680) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 108858631045168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3227993) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999397) (lf 119853210615832) (lf 57728185999397) (lf 57728185999397)) (node (lf 13960249480) (lf 963886874932985940) (lf 13960249480) (lf 13960249480)) (node (lf 16040911055) (lf 801722100888141844) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 1597464) (lf 13892706439) (lf 13892706439)) (node (lf 91882494649641645491159056) (lf 11274715176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929188018558074372242) (lf 101161445556260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131113) (lf 101158828245028) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642899) (lf 79171280076816) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 116559910174766) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 108858631249990) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 828753597881057318) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 92362466721816) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 864793389479493690) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 74774576168968) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 129749620686896) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115083) (lf 9297915703657241051164) (lf 15772115083) (lf 15772115083)) (node (lf 44535523139655) (lf 74771018940424) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 891794094777827348) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 79724190736521) (lf 864770297587499024) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 7822284270745919422504) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241820693) (lf 105014500917286) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 97863514603556) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 7896071233846752313360) (lf 12550643867) (lf 12550643867)) (node (lf 105565532897448) (lf 9150666020136072118318) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057749) (lf 129749620686943) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 990889780730806320) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 95663954444312) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 9150512907644345892928) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 945832893064970252) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 8707746009480191049784) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 990895279899902012) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 963872580610506776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 117661971955796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056427) (lf 76973598965772) (lf 2056427) (lf 2056427))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 113260167282716) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 882782499154460684) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159701) (lf 8117414150532183326740) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161191059) (lf 6420223621556246741008) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9150539916047970631720) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667591) (lf 129755190755376) (lf 7986667591) (lf 7986667591)) (node (lf 139105067180253) (lf 945863679390810148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730843) (lf 9298113855443775946768) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 14630469684) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 936823494652755976) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 103361072824368) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 16912449560) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 16912449632) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 846753703544717324) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 3359103) (lf 1140973579) (lf 1140973579)) (node (lf 62126769446959) (lf 783718697629237288) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222074355730) (lf 909808494965243924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 91262686642212) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670547) (lf 7600842263873569800208) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1080959575597154350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 891820484734795844) (lf 8120967253) (lf 8120967253)) (node (lf 1007735) (lf 129749620686884) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 85765396856856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 7600923349557583544374) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 74773770403848) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 945870276460675120) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 136347495694360) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500754599946) (lf 1117009263874277460) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 891794094777729044) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 14227767363) (lf 26939175854093) (lf 26939175854093)) (node (lf 92484965266054652776169490) (lf 1080956277062271016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241820755) (lf 122608700391460) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 111055640854564) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 7822347324439237607470) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 990902975072010314) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 882796793409601574) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 11274616856) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 963872581281824826) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 6936642381429482881036) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 828760195756130354) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9731907719) (lf 3309923) (lf 9731907719) (lf 9731907719)) (node (lf 15704998026) (lf 864776894657495068) (lf 15704998026) (lf 15704998026)) (node (lf 100949364644900102929432590) (lf 945830694914506760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 990873288056373268) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697043081) (lf 963849490866044944) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864371) (lf 8855301938875533361192) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 945860936248999974) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 882806686598234148) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261800) (lf 954863182198259764) (lf 136352328261800) (lf 136352328261800)) (node (lf 105181121531399715726983196) (lf 5460866824533992112136) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018097) (lf 846777889042399280) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813393) (lf 105557411659800) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 8855392024062220468288) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720617126) (lf 76973598867468) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 936849885348102200) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7748515319844572790844) (lf 548869)) (node (lf 319523) (lf 131948911951896) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1080969471202164800) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 801717702841729036) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11342585993) (lf 3260777) (lf 11342585993) (lf 11342585993)) (node (lf 4094042125) (lf 7084387479601361141788) (lf 4094042125) (lf 4094042125)) (node (lf 114912858267791) (lf 860268902083624972) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 6936777493816350752788) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 1134986279256260624) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 117659019165736) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785941) (lf 105015708942384) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 101162854842404) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 9664462864) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751533025091610) (lf 954865381221548084) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103053766813) (lf 8707493781512778776584) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 945857082320945200) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8707800059272789360708) (lf 1089541)) (node (lf 100616656707719) (lf 105559559241752) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369543813) (lf 138552693194836) (lf 15369543813) (lf 15369543813)) (node (lf 7584194661) (lf 828739304229896204) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946296333) (lf 3252619) (lf 1946296333) (lf 1946296333)) (node (lf 16040452239) (lf 131951865233436) (lf 16040452239) (lf 16040452239)) (node (lf 1513271053890756624) (lf 76972794044428) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867093) (lf 882786898610257940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 7822176171160722800656) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8855419032465845207080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 97863514972210) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 1062958370958917668) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682637) (lf 9298122862643030704144) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 113256140750900) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 6936723444023752441864) (lf 8657838161) (lf 8657838161)) (node (lf 3277077) (lf 990899676335603760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 116554675683352) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027382921) (lf 8855392031758801862734) (lf 14027382921) (lf 14027382921)) (node (lf 7449731119) (lf 8707854071681992327180) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3539327) (lf 9731956875) (lf 9731956875)) (node (lf 4362477585) (lf 7895990182247599030312) (lf 4362477585) (lf 4362477585)) (node (lf 120410819158163) (lf 1062930883168428052) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 909818389160312868) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558232961156) (lf 9150368766067990708240) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 107759119622212) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105591) (lf 882796790993518630) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 963856087935844376) (lf 221207) (lf 221207)) (node (lf 139101174472891) (lf 12214599734) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 990907372917112880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 11342758024) (lf 7084306414808068325404) (lf 11342758024) (lf 11342758024)) (node (lf 120410416439435) (lf 1135024762163822678) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454063665) (lf 1062930883167944724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 1117024662070427760) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 9150404808059149271080) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 120952655151140) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477880) (lf 129749620228132) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84626873552489231146975240) (lf 7822257235954015617040) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 9150539919346505515054) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 990907373118521426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1062940778773151782) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 1116985074618007576) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 801717702841630732) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 97864320352306) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8707755018878469062716) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 963870381587218456) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 891789696731316236) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 7315365925) (lf 105563585773596) (lf 7315365925) (lf 7315365925)) (node (lf 8191291231262545068174) (lf 105012756086796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 801722104512135188) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 7822122127965194256400) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 138549740404776) (lf 64325524332597) (lf 64325524332597)) (node (lf 990909030104334484) (lf 111057050353712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 936852081955274788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 7822347307946563190800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107355) (lf 954868679756480564) (lf 12685107355) (lf 12685107355)) (node (lf 138553297944732) (lf 666607519426314248) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 101162854842416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 1062957271447568452) (lf 4630585349)) (node (lf 819750800968704134) (lf 13825064984) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12027664488512300269574) (lf 136353804124246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091621) (lf 7305757406889440149516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 8855392004271011168284) (lf 4362477615) (lf 4362477615)) (node (lf 16174948497) (lf 76973599350796) (lf 16174948497) (lf 16174948497)) (node (lf 112434676557187077582389332) (lf 936830094138802196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004497941) (lf 9150341744470226436112) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 9150666016837537234984) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 105015709433912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 114356189265956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730837) (lf 1080943082923098128) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 116554675683380) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 828737101985349640) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 936857579513495600) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 117654187327512) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362498449544) (lf 1117005965339394126) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194287) (lf 1062926485658894348) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 107213658325016) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446953) (lf 9297942731852075089960) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092909203) (lf 12818186276) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 1062940778772611108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 9664102416) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 864786792409727022) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978075) (lf 909835982755938374) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056439) (lf 1062940778772693030) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1116978477548142616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551351550138) (lf 105565599039546) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 936823496263729160) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 120953259130928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 22541129293829) (lf 22541129293829)) (node (lf 12550791307) (lf 756690505747988508) (lf 12550791307) (lf 12550791307)) (node (lf 1053962173196812426) (lf 630578720997998600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991730552880) (lf 828743699055116308) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072140) (lf 79168327057424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133053390700723) (lf 9150422822457658785832) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135158293) (lf 129755190755364) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 882803388063301668) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 105562780467216) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184567) (lf 9150548926545760272430) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 120953259155548) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 882803388063301680) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 11677319192) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241712) (lf 136352327729216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 891789696731217932) (lf 7047274535) (lf 7047274535)) (node (lf 3408183) (lf 8707709980683172020280) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 936852084371357756) (lf 1597573)) (node (lf 30239724199943) (lf 1135007169977434136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 13825212494) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 990868890009862156) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 3482023) (lf 1171595) (lf 1171595)) (node (lf 1351139265865973796) (lf 8855301932278463594524) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 1712209) (lf 860290892316508172) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 828743703081713684) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 8855139796094808195088) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 7896161319033439420456) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960574849172) (lf 120959097602096) (lf 120960574849172) (lf 120960574849172)) (node (lf 114852675792889672121417788) (lf 1062952873400696868) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 954842292282884112) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856947) (lf 13825065012) (lf 16845856947) (lf 16845856947)) (node (lf 778331) (lf 828737101985251336) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 936852081955274800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 990907374527807570) (lf 2483200005)) (node (lf 1035927981531652230) (lf 786456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503843527) (lf 138553095848026) (lf 15503843527) (lf 15503843527)) (node (lf 138554573168874) (lf 8117414146134136815628) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798154) (lf 3416479) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941189333009) (lf 9150666010240467468316) (lf 26941189333009) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 81370236190740) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187076642734132) (lf 1062930883168501780) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980732527781374738436) (lf 6862972500923845558288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 864786790262145070) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 103361073111100) (lf 8120967255) (lf 8120967255)) (node (lf 1056891) (lf 115455700910116) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939732) (lf 9298239956233342550032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575901) (lf 131948912312372) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 909801896485978120) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 1062958370958917680) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 1080983764853276696) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8855401042256591503444) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 828743699055018004) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 131954482479128) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 954855485616848936) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 105015977410596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 103358119936036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 1080943082922737680) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 11677728814) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1062958370959122502) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 7231970444888118886438) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 819747494782369816) (lf 1564833) (lf 1564833)) (node (lf 138551351550108) (lf 9150449853951027707962) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852630117) (lf 666609713080860684) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 7785480240) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061028098951421958) (lf 3539297) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12483674250) (lf 7822203199355556839452) (lf 12483674250) (lf 12483674250)) (node (lf 61028331806795) (lf 74773166424072) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011731837136) (lf 909808493555744788) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059469) (lf 9663873040) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286643) (lf 7896071247040891846696) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852433477) (lf 860285396503117862) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 1062947375842476068) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 864770299735310352) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 9298239972726016966702) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555767837) (lf 12818743400) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 97863514603568) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 1080959575597105176) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 9298086860234290741312) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 990868890009763852) (lf 16577781959) (lf 16577781959)) (node (lf 3309881) (lf 882806689819557944) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1062952873401057340) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 12885426200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 119860995244116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925323) (lf 6936777489418304241676) (lf 1925323) (lf 1925323))) (node (node (lf 1663115) (lf 3195253) (lf 1663115) (lf 1663115)) (node (lf 11142328850567662002190) (lf 116558702215196) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 62128917192721) (lf 891789698409218060) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306159669) (lf 8707709960891962720276) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013723795) (lf 756683905725431824) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 963862685677174824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 129749620613168) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 990899676335603748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223348365) (lf 8043744265628499492880) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 786484) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 74773770305544) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 1062952873400696880) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 954876376337989656) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 136355548954736) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 8117450174931155845132) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688721) (lf 7084333443002902364200) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953392339) (lf 936830092729516052) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 801731996492808228) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 7822203192758487072784) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7822239238048180518958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 909834883244310596) (lf 6510256153) (lf 6510256153)) (node (lf 1007727) (lf 7785480228) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 819740897712504856) (lf 270363) (lf 270363)) (node (lf 8389107765) (lf 864791190456238134) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1062924286098276360) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 990906273405468720) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999369) (lf 138546787385368) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328513094792527882) (lf 9150666041026793046100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 936830091722522644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 14362894422) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 1134999473396023336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 108858027065380) (lf 5704933445) (lf 5704933445)) (node (lf 17181909238) (lf 114354578391076) (lf 17181909238) (lf 17181909238))) (node (node (lf 31337759285257) (lf 7822239221555506102288) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 927837187193028654) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 111057654505546) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 909818391173873702) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 954855485616750616) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 1135009369001033786) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 8707529812508821061644) (lf 7852564517) (lf 7852564517)) (node (lf 3522863) (lf 846774594265645106) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11342520455) (lf 3342691) (lf 11342520455) (lf 11342520455)) (node (lf 128655344124042) (lf 10469408796) (lf 128655344124042) (lf 128655344124042)) (node (lf 114912858300615) (lf 990866691188293640) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 81370840170516) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114909770817677) (lf 981863889643962384) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538661834789) (lf 9150449844055423057960) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 105014501376038) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 891813885987192868) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 113259361976336) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 100062001020980) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 630578717038575624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018049) (lf 882806686598234160) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 426008) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 9150539929242110165056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 747674507178983436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 945857084602859576) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c39744d5882a13528b5c2c5055a0b0c6068b5312f645a61f380cb211921de0bf80c703c91ee60f78877031a20443dc4a4f8a8214f42998a4e9417192c32485ca915722b4455435586aa282c4ed835113ad282e1b3835715c10d561b4835506ca282a8b3c05d22cb00fc04451639d4e138c8154ae78e8e1d3c39544d58d2e135250acae7142945862cf86c9087614b28afc59f20da4534364852ca0373a8480d84ed201945767d68e8309da3f3226ac12709a9456e228845508fe11028acc4130c3e172a1ccc3e307312f0e02e808895cf2f0c1b1834f15cd2f0e57f83531785285650a89e7069a28aa8abc11d09ad45568a5914ca2a700fc0a19151803602228a7c4dd09e23c728a6c05d0469452e2fc85f50ebd0b7e10482dea2930afc5a9514785120a4c6f25145882a047426a51438df60e62869c77921a510063bd8400a283105426a513f8bda014c3028075212b22243cdc8690f351f6e84a87daa27b0304150513b82ea06e289cc61f013e09f289bc7630d521c52155c3e7055544d61f081ff07f944ce2e98604a263195c32985ca8837101c20d512f88aa11442428440a0c30d2c51d4b838ba6107a504d06114122e545bc836717052e561a78357172928268308a0913f60d444fe512d8e9e44ae3a286e6a25300d4210c5d90841206e434881a8f5321a43d45127880e062485290cb224b20743d5c8030f55448e2e185c50e0944862de85bf0e0941b62fd906ca23f04d40c6511d8c8a0f7c15f80c1053d446e0658108a2330f2c88bc77b08050fce3b383d903f60ee41f951158c8a18a433651138ed20fc2888c5950ee2127c2d5510f8402100a886d0eb0eee1d7a885c4110b42167c220510982c213ec09c47e7915e1f9a086c6291879041e08681d5020d441e15c82cf1271441679185d71e49440e09384d8864f0f7419351018f2e205287fc53121fb14e451850d987b2436287dc02f0839438e208806301ae110267dc4110b42438c67d50f9865641b287bc17702e611aa87ac59f0c7600940b881e492ff127c24c897ea1e72014878c8bf0fb543be729823f1cd543b643687b3916e1eca875c6f70dea172a05dc2010196042a05bc0b7002602ea874c09508d910161f0877f06de1012873c3e1080942462d080d72121439604a846e89231044155849121c701a422050e18dfa13142b150df8b2a07ec86c85ab21bb2034439c87510e5436e100810aa1b307ec1fa50d78086038401250d58de605bc1c250d38c921d7a868c59d07c61c0c3af50cf8d2e049c17850cd819606f61008102837706ec0e881bca1970c242818111027543261b183531775431e2ea820ca18b17c402b8432a18701cc3e2879791621e5a860c043028142fe02181ab02811ba637d875e8dcb1ba43a386e4a17b1de439550bb81b602d285cc787102542de0d880baa16b1ca431b50b3a15606ac07080f5016142c60588193033e0792857c38f03c942b640b888f914e223a855c1a501f602c2854c19903c9429e366815b067d20ae41588af102542962ee80390a061082851c6950e060bca850c4ef022604ea84fc6cd02b614aa84ec13b0f4f1f1c44887a6a137193433e509983aa074c15587550681423632782aa82971be42b14145829600540a24d87a11a0a141418d86a11b35fc1458da0a0ff024c058481f8826207a340c0e1028119ee33d87490d01207e30f809f08d9038608c811703c901be06d80c300de038483f881ea0f71494367489d8fce22bc44e47cda11a1f3240fc02f005a00a483d8ded1be6110c6fe8def0ba2207a848c6590921207e2f690892122207a83fc0270e6b024c05a47338b42196424a40078e661d1439a4003800e000c83f50978c7607923eac5a109211e4e3c987d4904f21a44135095917e224a849c8af10551e1e3c3881ea1231e1c44086d50c09001600280010bde086a847c81f211b22bc440508b904220b2426c881113a421a3c6c78d109942260038001110717b4218478b8f16220a843c6050b6a1aba410c78b1041421636a8dfca107110c70750818daa387283fc60d08bd41f641788a7109541ee01680291bf11f3e45887cea0f322bc3e650778bde181283ac8710f43225c3d0463b82aa056401246378c7616f431b507382ae054c01250718b3a03340648025098e158c2b0861b08d9100e1f08402a0df1be40bb8562a0db01a411a506b878a07fc20150698ff222fc459506787b20fca832c11b05e1020603d80810049418e05380eaa0c3418483183610696282a831d06117860d24515506186ba0d1c1ad8a14a0bf3d04774828b1bf9417614882851c39294e29f853d0a62294a5e9c3a517a5416e3338665200141660e981d90371415e51d8c3b0a7230ba82ac17302ee11ba828c1d503b606e2826c32b06ed3f6e2e282e7046d0bde17b904d1fb5387e70f8deb060e38f2826d0511e320be47ef42f7a09a0c3c17b830b1df1412e825830f06163ba2829c74d0e8a05d41cc505185fa0c4c776504f9dae0c1c7b64fdb9fb64136826830306323baa826cf0705fe3f72825ced506323e3a7edcefb1fb60c1c7f85049a09219943308f9ca0933e7c333901ea08f018403281e4a08b0af41698946a087011421450418086052281fc40709f2106a6bed03f1afa00a40168dd69afb40fc6c480331af940fe0158031006e35fa81ec1fb07e1) (ReplayFast.packedGroup 6 0x48460ed810aa0cf0edc83351ab83f646aa907c11b028d483621c8492a41741cc1bc485f90be21b2833d067031e1edc4065209818603ba903c64f240b1de433f5203a3aa107a900cfc3051e3b7a8ffc22b05ca00928fec781221d05ce0b88173010147ee05790f4a3c305ac8f051f982e205cc01251f782f207928f0c3af23c1445e10091169127224c33651f582e204f40db51f38d8a1d7a8f8c6ff07321a46348875ea3df07fc8f6c781080547ae323829ea3d307fc89d51e78c0a1e2c3e251e5829e0ca28f1c5790ece16aa8f0c6f1070d477e30a8278a3bb1e0433f51db9142201a8b5c77122d644428ecc20f04cd475e155865304f947563e5881ca3a741cc1a051d1818a11f28e7c5790f4147363818566a347083c194416982d206323d0c1ef093e0b2c0539111234621c40e487a101dd472e2b38565097e16428e4c49f05a646aa060c2bb018247128e3c0430165471683391b101dd470e44d866ca383021c08351bf819a042a8dec05d046546ee8b585aaa37346c483351ad82ee15928d1c1ef235940f6378903d0c8a224c87887f923460a7a8dbc1810e06159239cc435091d19c621a84930eaa14b2335c6710e7219aa8dac1ed23671dcc83351b18f4620328d7c77520cd46b688890ed031d46ae3ba906721bb43742d551a980b202228d3c0950171469637c85649137203c44d51a383920e1a8d0c5ab10e622628aec64705411e968b7915c8cdf1e9433751778f1a20628b8c6ef0aa145ae38b9163914221b28adc24b1dc9451e02c805b03c91e3e3c787be8f4b1e9444d513d8c9a124a893c0b1222b006404451138bba4622884c4350a59441e76c90fb8bba3ba286fc629014e386a869c4af0cf5432e44a866ca18f049c34b82f289230f9c2485071818e41c2859c3e722ed42c602190b08827104c8ad50ab808642ca843c5d1210d21362e8884ca1330b048b55063a2de458a81fc02b221140f63b2911499f70f6486f4b9583d6418a5c1c2c122e121de2ce8876942b00bc5c146f78dee434a214c4130851231e147914687bf0f7c89e48c586922e521aac3551429230e168910691830f648894421880e108245fc59f19f522de20390fa916b00e489348b183ae4262441c409110522be10290c6914f00f485548978072432a43ac6bf0dbd21a63bb872e85bb082416e43f587b20fd214fc3df053d118e20584628b5716542d5442d881210b2219c40908650ca61ee8328843b081c10e421b840e086a10fc207043d0a861ef82a088bf102c22f432587ba0c921c1c3db07050836102820c85c7082417142e184120b8241bc3d920790fc61ec83f087df0f641f743ed87b20fb220ec4070839204601c903e8833101c20c44b9881a12e2217c409085d10c62048430896b103425a44bd881a12f225bc40d096d1ef640887bc901f20444074801902220023fac8110fe91f7e40887de8f4b20443d241cf90ea073a3dbc8750f6d200e43a88368f4721d43d147af90ea1eba007c803001d1f9640187e48f97200c3e5479f90061e7a3cec8030f391fa640187e88f1f21a43c7485990d22162421c8691085213e434884e912b225c44a4835912e20d2450c8b71169217e45b885e8ff722dc3fd47d9916e1f6243dc8bf10f51e4645f879090bb22fc42e4831917e20c23fcc8bf0ff11fb645f87ec9123224445048679122219a42bc89110ad21964538864907f229c41f482f914e20ba3f0c8a70fc1214e4588852907b22c441e4879915e21e23c2c8af0f09211e45788468e87230c3a148bd918e1d0a43fc8c10e8521f6462874290f722f43a145b990f616e243cc8790b711f0643f85b88f7f21f42dc41cf8f7e073a3dec7c1039d1eee3de81ce8f231eec0e7400f8f22003a3c7c78f001d1e263c4800e8f0b1e14007519f808e142c8cd438187b60e021c2c3db07090e1e1ed83868aa3165c2a8447b8b3611ea23ec59b08f91176205845c88c3102c230445b8816116a25dc40d097545fe207917ea2f716748bd414b8b3a052a200c3e10801410e2079042a2870f8c8a15157882a455a87cc5fb21f144460fc9110a33b1dd486c511b8402446a87bc41321ed440e34b9102a1cb104c87250a5880e429286ac3db21a943a620990e8a18b102486250e18b3a4382846c3e7211941be2c3906e892b168424a455f8b3a157a8cdc40f085111c6209847088d7104c2354469882611a2247c5a1091d12362d0848c89271684249433d87ca0cf21a0c3e506810d0e1f2834289a3105426844d9882a1362269c41509a514be2cf852e8a5b167c296452b8b3e14aa19fc3e5067d41ae1f1906a88831044220446d882611b2237c41308dd135e20a84d68a4f167c29345298b3e14a21ffc3e107fd0ff61f083fc8acf16742b345638b3a158a2b0c59d0ac115962ce8564a0ab104c82a5175882245d288cc1ff2231427e2cf909ea14f0f948535199807e45440a051978c9e19fa8cac10b2327018411951919ca605846c948ad807a02223d6c8ad0f59463e8368450a31b04740a447f1915a1fc244ec89d05bd462e3278678a3131acc8c3c41f230b206c451518383fe100a8c0c7a9114545fe2f18428a2fb18b431785caa2f705fc0a5517980ba01a422851778ebe0aa40f2517580d217ec220517381a6033c012441f880e107a8b8c2c3058a25e28b7c4e109f613dc751516d8df2)) (q (ReplayFast.packedGroup 6 0xb843f487c0a63b08ec647531b802a007c05a5319803202d298bc015003e02ca98ac53b09714c4e1f183e524654c4611d823d1a0d4c3e1f183e507ce0bb4177801f0b8e09fa986c5ed0cc2180a985c5ed21154c2603990950c05422e3338602800711d4001908b21114c1e15882c716a14c162f68602932711d44c95303857e0b4c4f65301835602e297fc31304194bf6017841f220201ca97dc5dd0626480e01d92028f7f209c3df52ed80524bb297cc5c30c714b1613c92c504ed4bde2e18630a5eb0f8c1f2811b05e94bce16982bf16954bc630990e8a5df014c03a52ed81c601ca901d20304192a1601d8a8504194bae1f183e507ce4ba617782ed0b8a4b9e00d8236a5cb004405a52e397da0abc5ac52e18c3e027c13f52df805a0c1c45745b98b72181296cc7591aee078429692d925bb1b4496dd2d11856497451952d99aee1d640f0852d0e9a415e36f9056a5af039c4c4435386a61d343ac86df25a14b569528376a5a700548cd52d18a32415c29b853b146d0d4e3ac83531aee07842968a330e9a4b4436f8c2ea5a31d641a98d7703c214b4967c54318554b1e2e88309258d479e2ea91e7115d4b362ef830704194b2e29d8543134126964d289050a7226c289fc5d10daa44fa1a8c8f106a223d2964c16100e94b1e34392b89aef0f941f38d2f8bf601a411b4d2b9a561b6c36c8d769a5734ac36a8d2ea58b170c961c019046d439630990e4a583006405952bf88fe207a95ec5ed08594aee2a990e4a5731b5427d86b2a56f0f8c1f281270d2e0bd295ac6130c614ace3838630a56325ec1588b52a55f0f8c1f392a0a55b0f8c1f391de9a0706ac1e64ccb97260aec59e435386a6332a67fc1ad028933de00f814686a70d4c67b8cff060e340a951c3e507c20dda542c7c91036107253dca7d14f60e8c5424cff99fe1d343ac8d030dbe1b545d152a1812609da94fc5ed00a610ca3d3c03702721e9c1064cfd8bda44ca67cc6d9174532ce346811509712de608e814695a31d343ac86e286a70d4c11c83e307ca0f84867923319fa32cc68184ef063a00dc2ef820d0f8e224495186d106ee282467c435395a233dc94f8352966b22443e34ad199960f941f092a106a70f941a983e116f22b441f38b3499eb1c1c0c283d0966b33d459a435387ca0f841ba8352a55701048cd52a98d0e1aca951c3e307ca0bbc34186b31a050d4e95183e119f24aa41a6835313f94aa64ea834f15a54a9e1f283e106e94a963a687590dbd4a8e665929f19ee0f941f092a185f20dd467c4cf5856a33d294fc3e307ca48cc6598d03063a332a94ec3e507ce4a6e02e822ea27b12b489e529987b61bc443d52978fda201294ac77303ee0b4c8e252938efa19e2348c6950d211c5e3788716a5231854318528f89621152946c7470eaa19e2945c4a921214a260c087030ac54a1e3bb86e2a50b031c0648024a36346c41fa528382d61bc41c252818d960d0a93fc7670ada16aa407c839101e05948ce520983f2126c904527d840249ce1b99272a4f70aac8eb874920d549e678b8dcb049e3e7a43fc7fb10fd374e7ea8dd3049e3cf2129c2531dc949de2f0841ea4eb458c38d52738efe439a6e2cdc504b6093479e4dc59dce09547ea4d979b2e3714781824f1f15371612e82571da9365e6d78dc504a2365a938c63b0a5949be00880b8a1af024c86b526d86ae053c35d8328a4d749ac148828b1dc949ae70c82851bf149a69348e09050a37a2934c29105163b52714ce2905063c1281dcf3d1faa0a0c725410d821a30e2801d00320021b6481d50038daa1b6c80152678a76150462a523b82d60ebc378923aa4cb18a438d526382b614ba930c56d13a1497e37791baa4bb150c82b4125824a04840f24f3b85163cea92dca3d0af2270a92cc011003202e292bc1f3076a1da41ad83f0a4ab0f8c0ba81e4a41b0354326920ca4a71d1433f52519892126c4cd524f8ee218a4377856d0e2d31469278c6b136a126c628524fa49e127c24e8c4ea49f26c424c8994a49b196406b8492a4974614357524983420382923c0932481486e90d841ca483185413d429fa1e60a7a8d7c1fb235d48ee3fc83869127224c4c5507582ea450a449cc3b093e30fa3eec6f30fb91eee43d88928f63030c0f5849b23c641d4077422b81a608ac1554791807a02c206fc4bf0a5503760b583db03d6037c0c580dd01c61eec3d6816681bf1ed43d887ad0f22037c0b350dfa1be30fc91d8beea47f0cac133522b8cb248aa91dd23f078a30ec91d85690ada15d461a92411849491630e827ca487082c773523fa47615a461d856d0aea30d46128177227248fc2b0524182ee100c3a28563247f12fc82b50dfa1be262a91ec18d038e059a86fcc3f0e0e02dc31b82cb21be2aa291dd0cb18751ffe3ff818ca4730c1c6e0523784de41ca91ac2e522e521c641a8870a1ab0b6486a523382360bb2918c15b0a5946ee3b391baa45f0aac111822b06f148b68b982aaa457035c15547dda23a1f741c35229a2724242913c01b028144460ed87d48fff1edc3ff47dd8ff61f72865c6290596127c3b3911122d621c439f90caa44b010c83f522383b615922dcc78b0b71488611082ab03be0d0290fc4bf213d48763cf881c82d304b40b4521b8c0a48663c58814a42f01148bf51f187c647c290ac03f228e0092909d1470111) (q (ReplayFast.packedGroup 6 0x2ae655c824727c63b3a55cc7510e921cb455c5395805e01449b7939500e52ae655c8f16a7eb03f49f9c03d01694fa60fe81b2a21f2c2c16082c317da443c4c44481890243a255cc74915721d2416493e923062c041df8ad2a7e31e2c9f7c6d50c11303e2f786031102222483c881b000a107255ccab9077e0ee41e18a8323062e4a55ccbb9077a0ec455c9183181d4fb698a841ca7d74fac14482871bf54fae6f5828b1e2d4f8e2de85bb27c54fa616482cb27ce100c1008931078624229f3cb010786299a9f2c1fd02050b7e08882dea4c30144409881d102a41e43ce878b24c14f8e152823327c3006413d53df854a09e2248d0e3092141c60ed9070822b103408a521b8ba6486a9eec75124a548be069922ea38b07dc8e250ab803e42aa1efc1f707bd4de62eb9378a53b00d420e478f860e1e3a92fc56d24bd40ee935903aa4cb1d94932503d875a40f2060c1f70181455694e915494a713dc9e44a4f949e294a9cfc5d5273d2276184889c8dd30f8c37453db806a107a986c5cf2619473e1e191cea39307e48e453d98bc24f62941c78121cd46d61db91b4a41b0ebc94151e383de478a894c407225128562038a14906f1dd441b513d819a44f2837c4a9241916762ce906ea7b300ec20e53d783a2076c08453d581ce03a46bf53d38ba622da9e8c045234d415e2779056a79f365c126825b1b3d4f36581849b16114f2e27c841ea793177420f53c78aa611ba9e2d1d704ed48c63669230a78316149e053c38d760c9a438c5ab10e211f29e0c4bf277d02ce00f801501fe069c05953bf82ee158a9dec7550ea21a6450553bb8c2e11c27f2c75d0eaa167c0ac852d00c7018c0f2425384b2097c12943df85760fb487983de9fc707f406481e49d73044484e4ea98bde086a746ce8d060a0c747f24e8d9d5e0c1c7464e8b9d160c1c1828ea89d173a2c18e8fe29d1f3ae47f3831d1d1d3ae618383051d714c469888352a7731a4417945a18b4203340f24a93882217ec87549cf939e04cc5584a8195022a4c5c7812f14452a4e09a813113f92a064e08a7d02662a4a52ec39d07422a02529ca5314ba294c29a8c6486430b6419053b78c3e027c2c3846ea76b19fc133864b046d4ece32885caa0cf07bc3ba906699f71dd467d53b18c521d9433651b5859246d29d7c09304f94eb63a487510e554eae3bb86dea5a711d460c44d3a5a6134a82bc037063a415a16fc68705bd4ea60d59224a13b00dc84e820ca74f449409d53a587120cfa623cc4718b6126c4cc489d82221a1c44e92c6a7470f2439753a189de1aca9cfc25704192cd659a820ca73b2ebc29c8baaa737205c447862aa31300ec8c452df84ae4b7a9ccd0bb00e54e5e130914ca72b41e43ca53938b8e16fc31c5391812609ea9c7c1ab20814e363ce8828a66f139499b534ba7164d2c502538b8a6e150c501538986560bba845c5d504a2422a9c3d37501714e164408600a7071b54357538191024dfe3c390c4822b045434687e8a6fb19fc31b537ba43244ca9bcc70d0d5d31863558c60a6ef007c0a45375803e05029b9c11b0281428623a90a0a6c74d8c40a5371807e45440a3536f8bde0144125821aa6db185413e536b955215bc61d5369a2ea11429b3c04722fd4d962a68218a6c71e2c30052cf82360bca933c54324cd428602b85f10861415e3428a552141296641792628eaf1d5c52c859f259d1d5e3a5859f0eae415a967c53b259d4d86306854d08b54b4e2df92d2a5f316ec97c535f8bc6467a9aec5c709b14d6e24c8a38a6ab0e241e7518187120f3252fc34306ed29663a587570dbe4b449aa4a55a3021ad24e4c9c914be29542bc8a5894bf15bc2b98a5ea3d703148f55359a24a04da86cc85310290a7e3ba90d9018a191c14f487f8de621fc86a53578ee60fba9aac59f14654d4e04986150c6e4d461e3827ca69f047426c534d9122221a9a5c53b1769440e20a9102a6470c7410652618c064c8c03949cb8c2611a24e4c9c924c2272a9a4c77d0dcd1ba63bc86e8a68f106498ad2190c053f6e1958fdb05e14ae696589a4909f174495c41398f52213c98a8138a68b015c10d52b38cba4aca9a1c32b046d36363fd83849b13363418383091b1136366c6831d1b294cee30a933aa6830e2489c533f87120cac176533d86560e6299dc38904f94ce636a8544a66f153460f53358c2a18e2999c6150c694cc6309846ca65f150c610532d84f6170c119532b8c3e11ba994c25d1dd14c9e2c581770b214c762c5859102ee159a931c08d0c1a117a67ac5ed00a610c2656c32b046932a637d872c992f17b43024c9386560bc2643c6cd24c51f86220805f08a91f463f087d096fb007c05c47cf8f9e1f123e0c55322ad12ee40d82db807649da10bcc8b042e4abc6548c96842f322c10b84db261e4abc6498c87195a1a1c182811106a64c7416d4217842e12ea3c7c5df0d0e083416f87e70f8512ee9578c9a85b700dc2ef84bb0419085e64592af190e13e49878c9302220c142f0803b080e0d4c1f183e507ce2df45c38b3905b6084410687c30f96085a10ac207042608543c744bb87c60f843e487c70f52224409d8cf50d69086608a868d0975085e1a9820707c60f9c10c82170f821e14305808b04fd32a614792ad19514c963098638a6470afc10d4c8ba55e322a990d133263f222440d84188fd3) (ReplayFast.packedGroup 6 0x524c2f78ae5088e526c02b8ea920f2220481d945f0c052b960659435021222c45724eff95c2482c55c87491dfe00f48739413222a229a77fcab924162b8401e85c10b7a2e0ca2c80fd01ea03eca1a8eff27c650b49d7923515ca508612d82431d993bfe14e803d0b8217342dd875d0eb63c0c9f18093285a3b040f282470bde18eca1f8eff0c06015c44090791d512b86905942104da2b82a5dcb75056226d2a5cc36111d9252ea5c894b11de0d2c478494b86ae0d844a554b992ca2e8c1a4890495c31d2457094131b0e40eca4c8259289a52dc36b905ea96f24bc1658b2ea96b2cbc1b08adc95c309b457054b3a9660b1c1a38962a96730341a58bc0a93349a47824ae19706501ca2c93e311622b82a10d20b0e9252648739413284152be48588ed025e24caa55d4a517462e041ab8a06a94b52941b0834b142552965e6834914c1249e16582c5124d24964968925293f12644955499a41609b4a18547ba60e0b2416582b31271416e82d8ffb0cc63fe2a18d47529092b86a4282c9058a50c457089db06922b4aa0bd41705820da4514541793ca0d9c57e53fb80ca08d2572c9e515fa0d3c57253d5a7f60b041628c0ca4174f54905808728f51f463e882d49e5316f42dd911b282e0422778c0571d5139767948e5d06123bc2a3dd3d5293251eaa48ca4f293d2dde5bb82b1136d437e86f89b4a8f74f549058261157216f42e69435294a0dcca3d94ab207652bca48829d056248dc4da94b18a8626baa55cab927aa52949058085295552be211946f112552b604a80b4a95716f4a54d3af078a41faa52d4350e921d54a52903b20be1b7c36a94a7936a0b1c60654a5a7aa482c0428734a947431c1a1549da93a3c8aa50d23125b5527ea378c5ea93b0a2c6f6549b9bde0a2c793520ba7aa482ca4cc4490bc9524e767828b1bc551c64f28b2f0a762c82a1bd03b05960b1433188eb27c650daa33c9e5163614fc5945405a8ce0b2c15982c512392e0ea028b8305920b2c490520b95724f542e085bd0b761d74a38949307ee482c32d91bd019a042401e807d28120de4a2480910b42525e0ad92daa4170fdc2e0875d0eb6032c88d803d2812525c0f280932415525e88d9495807a50e2a49d40906f951c6a1a9471131151eea3d948b01260f143c85491a9260a2c6f694911bc5524e7918ecf2923091c607548b9e620a2c6f95489984618a4613547f89860092a2cd45905920acc1628abea7ab4f54a3f82670b7a16eca4594890e921d5422a84230dbe523ea378a61291b317c29f8c6aa917099c2de85bb286a522625582a50cb52ffe5158c090a7e2ffaa21d443280d52060229438a8ff4f5455c85bd0b765204a3f865b28b20fdc2559418a8ff52049ea8ab928fe5212a43c543165d5216585948385822fb2a2cd45915fa0abc5654d9f80d208ca6c8cd91048e367aa40d3d5157216f42dd94350956196ca3a947f87ee4334a0780450bc951f68808078a8eb0b14a2fc2c915e150ee032943aa8af011405c4b0f8c522c3a9ead3d528ae26229ead4570b7a51f4133947f06e64f54a3a941128bd4f5615293d4a8ff0b1ca2b8beca8fb0b0c5859457a86a51f4a3f837305660b2ca089456a8ff0acc16582c9282224e2a3ec2c50596248aa3dcf3105164ebc6f9547996360b0c4cc47cd8bde4dbc3e68602a7ab4e449ea54779b12368aa3acf3105160a949c88df2a52f1dbc0f99296a8e7301c5148539180551c61618b0aa8df51b452d853d149151b62a1854118b551ae5db8543140d31863548c60a85b076ca1650dfa1be31b2a34c18102ee0f52a33d467125a0ab44a2546785620b0c565523792060ac44fb4b3d92ae0ac459e5235a46e1d743ad875503ca48d41a154659726518e1638956a8c32e4c1578b3ca8bf0ac45ba89f70a862dc2983d30712f20abc4a2545d935e26d4a2dc5431205516616082ad16a15016a028b831259515e4a388ed28ab150c4a15453897e1432a28c8ef12aa513e2a18ba2a87f19643ae875b0882438c00c943e9d6f23d4756c54312ed3aae75586670cca3ada755cead0cc63aaaa26c7490eaa1b9aa25d23106f151263ae8755241600941a181230b41511e223852ca88708dc008806528854b0600892c0a88b45e411a5443a8721682a20c389275d50662de85bb283150fe03390af23ad50f63e98827218950ee1988234a86b50ec3329434a8773cf43338f30a87302440cc80b8a86f3cf476786670bde3cc422384491e4e3c8c02b8ea90fa641e44138881218a14ec89954358cc63cbaa19c05325f94a5e936929707e150c678286631e0550be3c38432a85b0e3c04d91d6a8570e3c13e54298eba1d6c17882ef0716047c0f2540fa81e501aa13c1af028950961e382f2a84717bc301542183fe02daa0fc75d0eb606ac340541d8b1202daa03d4072837077c08154198176042ca0bc0cd0cb5505684a8072a827080487354118cb212c2a07c5bd275e024c1e280b8a81b06c405b540b824a1362a04c7490eaa1b7a9ffc24701c64e5255ccab927fe0a2478a54078b7a16ec3ae910f02061684065865aa80700bca015405858e0b0c57e540380e6440445b54018c522fc29ffcab91e794ff640d93d2a7f72cbc1648afea7f3032c9fbc1fd02152ae655c85bd27d6024c13d82a504ce00f404380b4a21f07440ed810295731d2455c8663221d)))) (q (q (ReplayFast.packedGroup 6 0x1d743ad83790c6e0f2c39494770cb6033425594191e52020c91e943903ca056c196851729aa499c4e78e8b0cce3a3472f52678a2e499aa6ac2c505662af2a3bc0051b9e1d2431b820108060f1c2de947729aa032c00287491b9e0804201941306f218dc1e590b30212111c91882c51656535e29c8b22a9ab00143a48dcf0402100c31b83c70b7a5354a3bd3af21994e36029929f271a01ca6c4cd8928ed535606580050e92373c100840328260de431b83cb216604242239231058a14ec2a18b1ea9a72cbca68c2c31369517ea2f9162a99f26bc1588b7094f3245c1588a78a99b0ab45ac54cb8dbe0de2a64c05f091d531e184831d1de953163a4875506e61b82a58c2b30596251a49ac2b3059624d2a1ec2cb0566250a9ead43d0fa13ade88c8636939f04bc4e74dcfa962373c9ea8eb705822792a58d3d51d6e28a29eac7490eaa1b7ca588dcf1d6e0b049ea8543165152c66e78eb70e921d5436f8c070a864f526e7ceb71b9e021ca6187490eaa1b7c6e780871d6e529ca628087058e52c2a62ceb71b9e021ca538543180d530e51482c7120553060fe85a09d6f0b2475b87490eaa1b7c16294c115f5505e0aa84d69d6f1d243aa94171d6e1b7ca1b4eb785960b2475b54438a8623d2a0bc0871b9f510c3a48755298a373ca2194c305822ca42a189e49b9b3c841278dcc9b9f5024a61944315fa4f54a0b837d1b2d36766e7825d04a23672a61c2c929851e5e0a793c28f131e5c3c454c58dbe4f52a61c2c528861d243aa8afb0dbe530657f854313b5373e797824f1b9d4a3e2f1928ea97f0edc54150dd8eea437441b4e8b9d1e399272ece8b1cb952f6133822128e9510ea21826704421d243aa86df28eb0ddc1365443a8f616f42dd865b000a178ca0fc4ab08a94f8e9f182b3059227b29f1ca29055e27da10dd42d03c90016002821b010e099c15293e2a81f17b48f353e38436001404385bd0b76196c2559391020d315e29c8c56a7bf024c93d80b8a74b014c9a2d41526094b0e070815ca47b010ca0f5133872a0792876c5bd0b76196c3a4820108060db43ae82612885391e21a865a9c8741cc19f8ab982460792413c22106ed02c60c0817909ad001610d8ab90e9202c48768ef1000a09949d282a503a6439ca3d4005850a0a0c11c882721da40ec77880850b7a17342dd875d0eb61d241308e050bde180c440888920f2206c002829d0562196ca3d827904f648dc1fb906b01a22cf43408917025e377a002d0ed05060a143e880051c861114720841f09b613c427c8e47284e377a778c5bd0b76099c13682a528f609ec1b692c29b57220483c87d09217056c1a048278b7a1d246d58281050a0a0c87682b3059640ec7258667104e0a949ef88ed20d60f1c48589331292250c0f4812f0321209e81d82390b9a099c7028447089217bc7218e411de2015c01d87d320f2209c40d8881226610ca854c43525b5392e72586671c8936ae11c85cd1b560a14141947b05660b2c16482a51c0a40ec47a86671c8a111c2248e431c823bc401d87d3104e3a4640d841f0a6a43126d5cd8f28f502c610d8dab1dfe16ec136826706da02c46c7823681631d743ad87490022006403080650162460c0ff90a89b573bfc6d54e2183e2497a6d5d47b0436363e152826695cb0b244b747d18be24d123dac1b12759086e55c85cd15ca1ed46c782011e52501c223828505064f8c7218e050be2015c11d87d10566086c22487d320f240ec720882710362204302803b083e14cc86247d185060a149f18e05047608047949407088e390c02b85f10e92100c1cd849707d2036c2de87d1053a09e41e383c507122ca45988a7115ba38840f7830503211f463e8821a8f6b2b9455c85bb050a363c748823b049e36ac91e87b5216548f62de93909d233a4458547b58e92080420180ad03321ed2748cd8f15720a1457282b315821d2410084030b763a4401e90b3287202b43da4e918e92080420185bd281e010c7488ad4a417058474f4d8f957251d46c782c104162e4a6d5d3e31b55363ea3a8b0a9b1336246c783051b8542ce01e88bb812602e2455d4690ac91ed610087492826032c859927a8e7b1aa43b287b50f6e22ac45d91370e361cf4a5e4ae595722b94905823b050a0a0c9f18e04a267107c29991328f5b07ac2bc91e3032221bc43680e30f5a1ecc91e520ba1da458c142828324160e2472783071c41482e2df85bd050a0a0c13e8e4f003e0c1c1798e20a2c7482c56e50ed85020a141418e3aa1671d443ad87490eaa50ec8594fe991661c4a75dc57923c6458c9324e919d220c7418294411fd13a4675d8307275e0e247484ae595ca02da0c8c57923c643b40c84ae595ca2e0c2de83c5275d52f633186dca8bf0b0c4ab520b8596247a572cb830e92460c05b4ae1858a0b2c4844ab98e922ae49058ae115ca517c87381d3296709949d2c5bd0b761d5402e82a527be4e9411b549b98d62984634c53918d152665d4895709362eda4a5c94b059652aaa32d49929665192a4cc2c9059650dc4ad834b1299517e5728ae1010e482ca2f8ae4a9270b241658972a8bf51ec1528264a87f529ca1bc2c9059625ea91ac17901013bfe01e873495cb2b8490587491dfe2b94a09940529320a743a48755207650dc12d89e51652150c3738b2e95cb516414e8b830b9a40eca4c93e304b6) (ReplayFast.packedGroup 6 0x41c90b8454aa530cfc19e81570465549e31c867aaa4b05f413d552383be042aa90c1df0211547e260852aaa3b0744201551b83b2052a08ac2090229447e0b583a7223d425e3ae875b020602bc0cc80ad212d18ce3078632aa33021c13555178c324e42906c7510e92545a3ffd20d075e05ac3ff55178e5a54563078634aa270db4a095511886a53d29d9c6552765543e00b802101714efe26293beaa1b111c136550584425412a85d17508a5542620a84110a4d541e043826caa0b056c1a1909f2a07105434b85caaa03088445854ff833602e2a7ec2e7073153ee1ba86e2a9f311040338342a9ef110422842d785ae1a62a7ac4c10a4d53ce0028634a9e3172c9e7c4c1213d09669e782591b2d52cea5982b1169d53be59b82b1129953b606c81e4a9d753ac16182ad128d53ae56682b1125d53a6a348566a9cf0d6c5d154e587921cb2a0bc52d282e149aa71c09704f5538662186ab1749537e2a18b32a533150c6214a6b826629aa356c6ad17453fa635486a715ad3d864f782af143d00167b080050c9e4a64a6f89d30cf6178ca638fe8a9bf1d247f494131ec2001432794df06da021c9da54df800a4a6496594dd855a277294cc7490eaa1b7c94c53b5820e4ed4a6d94d980220064a68c1fd01714a6694c8f611fd2001432794d129b2533ea6e82ad299d53765a782c11591534694c8f611fd20014a6894d98cf6178ca6354d1800a193c2a194caa5331d243aa86df000a3fa47b094d125320ab43a494130402193ca6e8b08a9a33d84a6887491fd2504c00282010c9e5364a6ec36d010e536e08580c92769536615694d58a862c32a68c0050c9e150c5ad49d393a60b0415689ec93a7274c15789daa99f0abc57d54cba9960b041568b52a9972b341578afea98b0d841b38ad29b53094411d8da89e5f531479754c7810e11527b0cfe9095e0012797cf2f04763d828cad1bd2329531612882471d91512612e8245049e3b327f4d4491fd2001432794b792de0abc49d54b392ee52461578942a91b23b415788f4a8933fa4002864f287b0b1c1588b46a80f161c8d6528f930e150c47b4fe99fd25314947898b251e23dc9479406a8530e2413c54078a86261a947c2b1000a4a3c965c64f13dd4a3e94782b1000a4a663278b56a51f3fa400285430562193ca628b5aa1db04bc8765275803e006c06c4939a4ea4a3c16082ad12714a3e93a891d055e248293ac2c3058e0ac455f526782b60d0a7f4c0050c9e3fa416182ad12753fa63278fe8a1db0f040c850dfa1be0b0c1568932a1bf247c1588abc9fd3248c1588ac09de7150c4754ef18eda1aa47464dcf878e18da002c0051b9e28e275dc2c51c9b0acc4e94dcf9b9e39343a48ebb21da504a75dc2cb000a23da541c3bd15053a362bc91e3078249d2726c005058a2772598c09323ad2abe16282cb11d52a0e3548eba922f245c53849b796620b0c4db4991955e26445414aaf825e04c45d841e98d5604cc0f4499182662aba0f4ce6905063782002cef31b9e0014a0294c5287900167798dcf000a07a4a2f94c51e5107a60028c390e921d5436f81e892c3126c58941e99b9e3bcca038659000a0fa43a494ab0a862f340a781e90e7b460c88c81ff0736437a0f4cc51136a165455b812f077a037405387ad17c231b41e380b7096238ca002cef31b9e499ca62800505965142002c0051b9e196493394c5280e3bcc31087491de2100c1cd8e8d059626444d889610b361dac35d873d03d125a61418e4c8e7b1d2431e906b223225a44d986f125321aa47f441e99d1a3bcc0028dcf24ce531416589b11322166ca0389610e923bc487383450806178c3ae875b0c7a1d5448a81e9025e4b2c2a089970e7a26a425f80df0a26077c340803f251d1cf635d876b073605b443f8969078e26cc2b9873d03193a366e79267298a3bcc746854318a13a360028dcf1d6e501c7798dcf24ce53143a48ef10596100c0fa85bf0eba1d6ca2481df28524a3c042868109623a32947cef3251e0012778cdcf24ce5314779948d059626444d8859b0ed63bcc6e794c51362501c4b086bb03fe24541de81d303a21d4431e8755259615042958997219e12fc4d4887f12d20e641fb94b31de121fe1ee887ea91b373c0ff81d303ce499ca628ef3059625fca24c7710eaa150c48c812f077a269429f852b133612fc4d5856f02da1ee63dc85aaa4cf1d243aa86df24cd501e7798dcf2892501ca1ed43d290f533c2a194baa87b52c42a1943ca8ef0acc1658932a80f373ca248ef328da499ca0c94d11de6150ca03546d86da088413252679de6499aa24c7490eaa0dbc3705419a90e2ca248bc2c3122d501e16189aea4cf48f41628543059624aa91ec2c5296d3ca6a358ba29de71d246e7941321da373c3a494130eaa532c77987491b9e08042019413000a178c2e085bf0b7a16ec3ae87510eb60dbc31b872924ce196c06684ab28323ca403e8083237a48f4a249439003e02540f2856502b6136428a9490a4cf032c00287491b9e080420186370e520f1c1e5941306de3bcc2f185bd24ce4ebca0352678eba1d6c04186810a2e51b4a464ef38e92373ca098ef321db021c13382a521d92ab62a18aac9de71d243aa86df24cd3a3e74686671d173a3c74594c71e7d3a367468f331cbe0c2477952678e92373c1008403282600142f185bd0b76)) (q (ReplayFast.packedGroup 6 0x2716289858a937f2dbc15e8c0491ff23fc5b549bda25e17cc22849ab97da2fac24c8be2932b07bc0c8496d8bb2500a419c75d0ea21d6c3a488328c2f185c236491998d6302415e8b7291ff318c15e8c0091e7024404781e491e34f3449148e7a4f602da10dc75d0eb60a94153821a919b446405b48c98eba1d6c3d694e3215d22c6091838b05d921fe04894fe9073186413d483581360792419d14b046d1d0e0c980b881bb1d0c06e883313de0acc51c483381ba1d0c41994dd13dd20ce06e87431ec21d2406e8839040220d23dec1d124211d0e43f87bd055e1d0c5f6887f0e8620cc61f487f919222c43de82af10fe44645f748c991621ef41568b0d119a20e406e8005119123663248638919b22c43de82ad107254ac58648b18f7a21fc46688391162236488c81fd000a12bc04381070216099c13694c7015e076c0ef904d081e4a14505813d099204a246cd119055e0ab457848cf882a51fa466c839116220cc06e800511722326257864d0e92021c0838267276a543c50593cf2a1522e62a194ce916320cc3de82af0caf150c32b47bd81ba1ef45ad48ab83a6548243fc64910720014a934839907221fc15888f690ff037441c88ed05964b2c4fb4871a91a0ac416389ec907303744388833107221fa38bd0690e2d21fe06e8871106603745ad487190d621c44359455058e2d3c2a1886a90e30ac41578eac90d721ac4a382c716a521ae15882af12f520e6158898a906b544c4354833906603743de8543106a1d24a09820110720de4435c087095e536a41cc749055a544c58448358562261a419c5430e8630e2418c56d17391ef606e854e8e870374159874316b51eb630c82788e870374159854f8a862d5a06ec0dd0a9d1cf600c80d323ad0536163898881bb03740a682c917d5195e2a08bfa8b93016c0ae45a5850a0a0c6ef414d829a153e06e864f1871115e3148ba4829b1d240a6941308ae0de40438d8e88af053406e8456890304c456b44578e92544c1628b08829b0374165898681bb03740a6845688f714dc52844578c9e28e20fcc2a51161063e9348e28829b150c06e864f187d03760a68a3b059203740a68bee81bb053416280dd0cb2063c24b84990176021c58a418f8e920374a09820108060534464865303f20de404390cd031e194c06e8749282623240a681f906f2021c05d90cd0902028410084031746032c2e4845708f6425c92e447b873607d43a88abb0a7e18a492f8ab1156a1314a74445783ea43b494c41f98e920b14a89853f0a722c749e78b22829b0b242a18a1f0a8607e406e88c90ca61d24100941306f2100c04390cd029a063e1e393ae829b194c04380bb219a120405084970e920804201839b28260d143b880cb0b9216543a8863d0eaa115c35d818f0a7a14dc0a6906b212e06c450e938b115621fc526414d8d76021c3b8925b137a27444e289c70d5218a438d84c1117214ac13387f1029a468a0c7c6bb07361dc40c281ef24b616ac437886d0fe21ecc0c781c723b20ca222bc9fb142e2a0c4df90970a6e283a1eec585277d07e616482c501ba23243298657000a1d542a181f913b6541429b8a2483f31d24a89853d0a6e277c9e789e081bb193c32c874907ba115c23d94a729a6314487383ff28da07fc55b89b5014e29845e6814f073607e4a53859512962e8c09790ed01ba31b41e38be088f7115c1ee88c90c9e1d243aa854312060b1c51490e703a614dca37951f14a1115e1ee88c90e921d541658457286e439c0e989050a7e266ca8f89a488af0b2c16483dd119219643a887490c7a115c2a188f511e223e487383ff093207440ff88e911de0e6c35d87710b2a2a0c48383c711e621fc29e88ff11f613142c1856288af2364a3688cc87bb16543278659000a1d241a288cf08ae0f74a538c51136a2f34530814f174611ec55b83bd025e03743d68be118da0f1c906447b87d21cf21eec4570c9e516c3b68457119e23242ca864f0cb218f43aa81f90a86284c52183dd0d76126c061853728de2944a7a84c1085614ac23e8871029a076441c88350ad21ef43a190e10a9e295a22bc8cf1192193c32c87510e9218f43aa82cb0ee21694a1b8c51120a26544b2945103ea269429f899b098253d4295842b03b2074c20184570b5615a487089ab24fe15bc4dc91191231115e1cd886b10da1fe441888a108f6115c2b389ab21aa493c4b683c71371169616582c928861dc416588cf068a232432c87490c7a1d542a188ef11e223e424c853d0a6e23ec47e84c129ea14ac215814d03b2074c201839b11ce2abc0e181ef0b4a11f447488332232228448386a924c92abe2d5856921c223fc93f856f120e446447448e78ea21d5443787f105ae4f0a467c8cf0c9e51b4a1f88cf28da193c46c85432985236616482cb2885233e32788cd119e235e48182c313c9233e3278543136d233632789b70a862aba464c8cf11920014898840f0822021c22848c98c9e001489888cd0c9e2322466c8e705962332464c8c90a86235a464c2cb0a862322467c64f000a44c446788e7058a2362467c64f0a86233a8b1c37921cd233e46b82c5119d2b868b182c528bd245e5708916936f48f4a694931936e0b141658930924f249ca3c552b895e021ca95867aaa67132c34c55318b8a171c32d5527895e549aa97c1d30a5554b62c190e0aa57) (q (ReplayFast.packedGroup 6 0x1caa5b5c43524992bf66eb83091bcd2afe0fe93e90e5206d255ac64d095a481203cc1b50142085a03bc6c10a59000603c800100ed0afe15f8acb125a0aec57e49339fa613c47d6432796de2daa11ec327047a09541248ebc924317dc3af491d956a24ca15fc2bf05a60af448e42bf957e0afc4905493804a45cc02e82aa9eab08ec1268f54a8fb07dc7565463860a3a5a5fed463058e2ff2a31d46312e52f4e5e983b1073e2e1a5e9cbd3171d518e164899897fb524c5fe51b9a37203caa19d43317260b2c4a654338592518a97bd4331f4e3f4c2818e7ca52b16ec97b47f5893a4a52193cf8b28fa3b520e0c1c1037e1fd20e3c809100a1fc43fc81c7064d526e2c48006a68b1d443a28678a387056c918909f1b3e528a5fbc74517a31d3c36f43ef8ee6470c1f74a918efa19fa4e3c0530cc6173c12e9344875f2a445e883af17ed24664e38918a91b0a94a2a53cb80564f2a82bc5df20ad522e2e9929ca8ff176494e503d856640f2a03c673259549ee2f0927aa41b06b4906476d8d8a547a3b5c76b0ed91e5e1ab8796a73f1b14a7a51d18c8e4742529c02f14a541d6016939e87bb1bf41ee4ddf8df2501a485c6cd1215367e2fd8d9e8fd30f2483a420984121fa209cc113027126f66ef89bc847b3d3411e8ee4a8fb09047a1546f971230fa9b5cf8d1c120a4476a4ff99ff24daca378beea6d70d941b48a1ea15b18ac856841897132e2461c4c35a6d630d2a3cc6d90db63f5aa37c3631475517e07e867aa83709047a7523ba47613dc27c8e82a2df3cbca0d4b1f96562c7c29d89e2a0c7418c8b784f909be3aca524ca4918b522767e78fd31eea227473e545580ba49a2a28c1d90ac551264328816950b1784542544397ca0edc54f51878bba00e428191870d6d50de70c82411bfd500ea018f9ca36746cc5855433a8663a0c27e8e72a867140427f8faca8373b7c7e082411e95500e76b82411e894f362578106a343032c0814c578bea08c25f3ca1f0a722f9a524cc57149229462988a5098af14fc62b515b8ee246843364d919b22456a4f3d3cd13ce14dc4f053cd8a86535a44dc89b1ec12c8629c8b20a77f14d458f53b58baa014c106539593ba2bc41a78ae2a60736fc12b8ee6a3672c2424c8b029d5b46cc44dc89b1d594bce27184f5206d3ac627d84f309c23ac2969d17b266106266f28e5303123b8a965c5e32a2936a66118c210932304a6c8d4491b52364294cc5dd1e7d49fe583853913b93fe64ee94c516191d6e3ae87510eb61d540128ff9226149ee2ec85d31e7949c62ea85db0bc240ba934c5f50465497612091e6a49f00bc8895107a20e177c2f08faca3ab092c9ca423f847e475291ec6870d6948ee7d684fb1ce5483602185072319456e8ad8dbd241a364a8add23b22b63af291dc257047e3d3291acdbd04aa364a908cedb28663b6273bce771cfa39cc99b8e7a96fb00545be520d84ae09046d251d78d0a1ad26d3d1d71b9236641208da6a3af475c78a824b1d85475e11f82571eb12b0e1578ac287432bb41d08a70a3ab014410650c3854a20e2106c02d218608328d1c8b7005e51f28a4c0390a06444a897c05300a23d224adc69712b543b62ed820ca1ab372c80f8f17201600bc9e991d5273d42bea4582851c8a0a0ca4550979dbe0a4470950698cc24b4a822d0f123d52ffe2b78c1e944740041488f028caf2ffc32b8a22979f0eac5e750139d6213ac7524ff9824a1a627b0c77307e9288e5118a269d5f386436b8e1c8f1f04443c74ead8ee619b2511c53d1445391ea9291429c53074c0ef81049bbf104420784509b1f049c2894d8d81be163a50bc17b142d332e2628590979b17cc72347f5979a4f0a1edc3db0d760d2c16c88bd0fea2004634d3c3038f071c1c24c0d8b061caa604c53712e930162a18bea980714fc4cd4be1a18e321a10ec05704392f7e195826c979b36343f747178e2e47825c4c54314710e9e1d383a915352dd63d5888a96e709b4198826696e30c5c7574b6fa5e62ff415d8b6496d72dac4b94b6d9ff21b547fe4b6b93320af449f4b538a8628ba5a6c9f500492c8e2a188ee962b10d49184abb8a7625024adc12709ad0d4655d835106ce0d5c4ad4abb92f624141a7896493471aa4355899c9267268c4994ab599960b4c15f8b369347255c15e894c92832aec4d1894092872ad44a14abb962a0afc15d8c02956b2aec1698ab4962b2d341698b6c9287250c4d749a392ea0af44d14abb980e0aec5b84a8d951a2aec60682bb16e92aee8229148951b2a344da4ab195624c0c47a82bd11d92ad615f8b4e956328a448182bb13ed2abe26c85129287250c15e8976951b41144bd4a8b8eaa54449d94a5fa4620dda52ec11d0a1901ae21c806a94af439c0e98340949b157c0c149f58eba1d6c08f8ab893e705f491a49eda47620124dfc26114bd246654a8bd5075e302a23dd49b123211ec52d49198a8614ec63148ff937e246447f847b13d924664df891918d227d24dfc9bf11fe27b429b8a25057a27ca47fc5430a7623fa4dfc91913ea14e44df4a2b8be6110250ed0150cc6404a50bca170acd1dbe066848e8edb1db43b78c06942f15942638590941f130c29549fb83a6506a4faca6114560af44fc49ed94b6289c15e89f487675424938439d873a0ecc1da8a8c93a3074ca9149c794ba2f7c54583c11711) (ReplayFast.packedGroup 6 0x170c31a4219995e086407547ab84ae19842cd85950942211441e88430f96223444490750c12180c35485b30c5505262cd8595195e128441e882c8147028c2f184970cf605222bfc64d0efa19da2a4c77d29a505263d5800d0daa028c0a486610b36166424b8c2d183230fc213d409298d05260a485e30b9a33c468f866704a21b54213860908b7215c4434427852613cc27084fb1ae235ac9068cc6852716642ca93388293178c0a486610cce347a0a4c1490bc617342cd8595094220ec4218787111235841498cf11aae1114641825727dd0a4e2cd8595094220ec3c38d611082219c42b81850526109c22d42938b3216542bf829119be111463986d50a920a4c0b08cd9035e32c22bfcc8d172a0c6418e8c99035e3222213c5970b2a0a442138ca488b7165c2ca8cf119ce109e386857e8293178c2cd8595029233c433084a1107621043c388571ac2337c21385990b2a108c2228c730daa15242a2816109c232c48c68ce48293178c2e68865195619842118149008e01046448c6f063a095c22d9074992b16642ca885126710526655866102922e565ca8c6f005a095c22d90ec82930c740a48c88972b111464f88998bda358436a878727090526183814902363252432c5e305060a4468f47c189b6141425a8d6a8f57028c2f18d750b2a125c68d867b0cca30e2251c28f1a61116e9f887c481471eac051800d0946116c6988cdb0502343222dc72919b6166c2ca845b1a7e18dc32e84a11076211c3e08c9d050634323e0c5bd0f81116e66d845b1a8d205e12a92fe89471eac051800d0b3616546a584a3102e20ec69484a0902f16f48498847195e34fc3e0d2bb1a9a350a251c0a3193a028c6a5800d0b2a166c40b84a31076424c6578d3f1082215c3d585bf1a8e16642ca86d50a8a136c27d84e119721f046a14817814635b23d5c0a31a8e028c0068d450b3616642ca86d509e6151442a883f0942199c686445b9a1a166c2cb85950cce128441d88432126222422d85b321151d060c280b68e770c7483a466990321062051c00d014617342e0c5990b2a13dc36a841921b2151222ec59b0b2e2192051c00d01461734640845d1ade13f440b80e91a3511762e6802f1af235a42df85990b2a11740e68cc50a06107c2a3c81910ae321222ec59b0b2e16542a98d5f116e204c40a9093107a32bc22e84a3094235d404680db0cba329c05b85870c6d028e00685cd014613dc2cd85950832205441e84a10cca346a0e6c50722ad03ae2cb85950a8d028e6bd8ced2a7253d467693d910261e1c40e87ab212601b42cd859901463314075804b00be45da075c5cd007635e46b4803f27b2204c84985c11ade4f6440c886710ae165c2cc859509ee15142bd86a9011208e454240a38e82166c2cb81c5039a1cec165866911321e8c0758b9501460a3444b845d1a6e349c1c491391abd17062e085bf0b36165c01f8507023a455c0128553011611746af4d7989d635e28bbc42f1aa935ee27b80db0b9a205a6bcc41f22ee12d62cb85990d0a12d240bc59b0b2a128c40b84189ae703ec2d04d4d8d0a165c2cc8d4c9adb039c6864d59812a00926a6c4e1096934ee04980249a53199468645478e1a15ea089c5990b2a05842718547022633ce42388509993215c41244bd811e02543ea400d801a12f2657c59b0b2e183422d4c8582c2151a006cd79001a33246a68c85108a1f2c6918cf3050641d4657828505020c140498d7b1a764cec6944d4d9af212f441d87872a6e35346b084451ab135862cd8599257912f625e8d78983f215c2a34865811a1172089c5970b32044c25b4219a126218a006cd792a6e353410c8d61001a20ec25ec59b0b2a12843338d22801b166c2cb85992126211c22d845d0b6e1834006808d1af612f46578d6d0a12485a10cd5371a9a011c10c8cf310ca54d465748658506348a10cd5371a9a011c20785971ae621946bd8219233616fc6bc86612a7e307c8ab84dd1ad954fe6b9859b0b2a308460b8c3909ba41bc2338d6d2a7b04740124219aa6e35342848219251254ee2cb85951865086643295371a9a14246bd953b10920862a9dc59b0b2a20f425086611af14ace029842e90cb35cca9b8d4d008e103c2cb85990bc6184c8cd84db0a1235b442584b50d06172c4329289043121962cb859908d230a421f86c90a4d086626d82191ad9212e2cd85970b2a2124425883d10ca1284959857a8433165c2cc84b7096a0864087868305e634a2a9cc59b0b2a4f6440b84a2aa6f348c679859b0b2a4f64a7a8815107a0b2c25154f58b361654a7a5535835a469aa95c77b07fd11863068460aa4f00a403955258ee216aa5d3c49f093a2e9a86ec1fb21b9548ea1280dd0d2154863d692e10fa9547e1f286c30ebd544e3278a90a657027c9955047800a19fa777d047046d3a26777831d060e3a22a88c6c90a59543e20a84c322e549161c892449ddf396c1848eeea9ff53fc84646ad8d220bba353c6a70d591a3e349868f0ebd542e6138b990d523092a82d29f211e4c12a7fc0cf04f953d69ec8817094153a62538817907e205a8aec13d027e45ca37fc39902521c0c37f84d0818b03148ae54dd8d7e1af42e554db8e7e1c4a078c1f701e1535e36691c2a9a71b0436f54c78d8246c621a910903be124a078d1b101e1529e3bf9412a9471d3c9d54b6f8eee))))) (q (q (q (ReplayFast.packedGroup 6 0xbd634882f49943136c0a292f69937145c9e38512992b056c36690a706863226110837c82f705ec26385608a4b1494220438b87160bd2634cf15035e3992633c1fd036d070e01f953c81e7007c00c82f305da431c2e2909f0882111c84840ed81da070c0794c6589ea13cc7414c55946e2f769ad8a2e8feb030c3fa434186fa0d025ddc0b71b012e563c083fe96eb0c247744b358f02504a460c27704f2007c460467d895e19f255cc71f26892ace3bd8201078e100a527c64f23b90ea61df90ca826f0ea409b483584ee025c41a48d586de1b0c37348c18b86171c17995289153542c35394e091332354012488d911a539c51d488d86ba0d9c4ff487d8c2611ba425ca1f17760d245c64849a5860792410d21d01551ffe7448fe1060a3a9a3fec5d325311fb602f91f90a4207923f5ca4f1462307429d8c248e2b427c83646dd8efa0dc437346bb87ca054c55c86c3067d1a8650586788d3b1a2443e469b9a164ab46a492af0516326a32fc0e10b2700fc0a3455d83e607dc48044c5953e309c2bc8c2087b716dc2da83db0c021a6c34e90ac87b716dc44488851036223c20c86a10c550e0e28d929e8697024c9fa432589d64f6c8c291d68643177c59a91d6863f024c0e5c0432601071e3b482c90c52536c1f741c18bc64ad20a8c9e514e204bc56e413785b21bc409b87fd070504de35486f10ec60b641a584c511661c4c31087150d7622a436e85cf0fd60c8418f8037038e070446087f1064a1e5c9e182410bde072c0a883db0c7a197c09b8a270996296a09bc4f50af204dc5ba860289971e0433c41c186960b640e044c58fda1fe463444658fd205d489d81b70086483a21cc6c10a4d10b6505867e82ff05fc6934415807a3562209c78708590ff610083fc881f12fc61042d78dfa172c2328564838b0604381839882931b04884411388964aac22940a38e921d1c8d8400d829200340898b9502263284a9d80a3001a16642ca8497081e10542088435087210dc62a86fd0a1a144c64485690b0616140958c671566071423284670b960b5c34c94dd1092319216bc11b004a00fc20941c58b3216540e288410faa2f743aa93b305ae1ffa20ac4970226112a207c113194254ec05185930b32165424b8415193211342658c55098e13149d9848d0926119c2ae855303aa078c90a851682273284a9d80a30b32165424b840f1a52044c41084350872315426384c5084a00949d9846701a21f52410c40f0b3216542658c55098e131421285052766226424984671095132e2658c948227125c65080a3029254ec694800d1042044a424c6a91769044e20785990b2a114c6408d69022610d421c8437198a315437e850b008e22342b184671a4d20862cd85990b2a11149268d551ad212d4424882110a610b486285450bce340436c91bd04c234b2694c00d014605246944d4389f63312698c047233534a627984fb1ade467c6624d2782f60092639c4f318e5332600993749943166c2ca8c16992b4ecc246849308ca077ca8885ca9913076c2458566985314a429381df0eaa124a5cac4f71a8d2266246848f0ea2488a446c55f0ac21d4488848418302473237ec6fd0e02172a41fc64d0fa91f0606684928f5717746bc45c1813a11ba250c01326ed10a63bc867c829300343e085c10cc2174405184970f56052441f84a1111a226469e8d4f0a0a10a40208452894319842cd85950942210443384f301d522362e888991aa520fe3d5800d0b82322441f8b95111920fe2798c948f5700343e085c10cc2166c2cc85950f563224614888d0daa13cc250883f0a8932262cc85951a861b542708d1f0a8930a63d58b95814600345ca84fb09c2467c6604b95801a1b543e086610ba2028c149885110ae214c4238887113e12d430085b5233e1acc660831d19c922366b384e117291eae00687c10b8219842e8859b0b2a1b542508841107a210c42b888d11120a4c30084f30b6618ac3878cc9088a30a463f87ab19cd30a600685d10f8219842cd8595094220f444686d51086222430085b30b82052442088570c561c3c664829309b6028c8218c2919c20a446504c298b2e16642a98c891851332614984fb09e6136c6a28cb9284e34c2626c4f31a8921966b08c7a9097035401248458b3616642ca8c4c8f8321143e0886501460034020919b088a136c4258cc91a4e141464acc950f0e211c6b084b51aa1349e42a8d529993165c2ca85690a2230cc2cc8595097e30aa425c0a30082466c26d8445001a467c2848b952a76349c42584b51aa221566b08cc9052520fe41f88549a4f1844309855e972b2e546b34d1f99e612d2432cc9910c9336627d8c70993316642ca8c2b1913166c2ca8435182d31ce27d8cc290cb125c22947c18f8235c4422800d0b32165436a84f30a8a21443c38d611aae21942228c8290cb00342cc85950f8235c427986d50a8a21144288847096a35ac051885b0f961e1c6b08d5710ca1424663873b19e121968cd8445004e011c6788c8310ca331a3e0c845014600342cc8595233e331c36a84fb0a8a214442d8787108e1f2c6b087c11aae466c222802719e2320c432c257063a22ba422c86510892e5625a884910a60a4a22ec03508ba20ac20e4865801a17062e885c0908b352c4228c9d1a1a0a0c66d48458146185431a86390ef2125c8cb9246905b) (ReplayFast.packedGroup 6 0x396c222828904863c221edc8150f16180c30485ef0daa3b42121c1b120fe021c0a84213801e084c12185d307b6199c2c982850516169c20c824309ee164c142828b00aa37f22d3c8150f16180c2f780551bc5164e10983db0cce090c2e9800f0b263b3c2f786031112206c94e80551bf5164e10983db0cce090c2e9800f27b220543c582830c0617bc02a8e0487b7084c12185d3001e111c2c98f311ec617bc1ed86030506015472543db888e222440d805507b5164e2e9800f088e198c1428ec90bde180c444881b00aa4a746f944598bee1b0422044078ba610621edc5d3253a3912121c213088e19ec00784450486409c33380551c82039c58580871311090e142828b088a37b402ac05f08220152109c05f082240ec02ac03d1a75003e223805f0822015433d8f2f08f219941ed85a70476003c109803d01064b5c6fc42139a7640ea007c01f021e00542228ec7048600e42238f2f00aa11e493d83db0b4e08ec2c98419102a20f440e82070cca101c33d823900be022406d84a7094a11cc2d48a49291e05547ef8127099a35e462c8bcb0422084c5b2800f0196116415593bb181116a6763812b24f6106440c88911d8e49ec2d4475b9fbe0de22d4cf3f0a26049c2618ef51d164e2c9544243888a3b1c2238f2f00aa11e493d83db0b4e08ec1218ec10b26106440a883d1026211c67587570cca19ec11c805f1cca00fc04480db094e12942d184731e7216a479b875b022e046c77a8cb30a3211ec220928110ea1dfc1ba475b9cca0a2463481408b5300fc208811d0a0e463452481fd250a1fb22c9c4db09be13e479b85931cc9169e1ed805508f20a147664593823a164a1edc4451d8e111c797805508f249ec12382511da2091c1a9875704a2199402f841109ee1b541ed841910322054448878b107a4de4357860105123b2c38385e71d860b0c14584a51bc611cc01e81b10126110483f83d5004a229c0aa80f523ed11e623c824704a23b3a23ccf3d04763d9a171c6c30685015622280551d8e13dc171824704763cfa171ced104a23da216ec77d039f502433f4187942e163a02ac4471e5e3d64728824700aa00f402f8411248e024c7438025030e3d940bc869d0556450c00282eb2261061e208805f007a024c0128e87248e33ac3ab8445114e0e248558187055600143ad41879d0e0e2492380cb216e3ce428b8e8b0b462eba02ace51048e3d642228ec7088e3cbc6fc803501ce106c40a883d00aa3ce42d182c5094d015672882471eb211147638df9006a106c40982871e2a1f9c02a8013007e4db4732837f07123bd40888f3f1d16487202ace51048e3d642238f2f088a3b1c6fc80350836204c40e879f050e3c543948815107a039c203800d00be104416e8025011602ac1628185094a129c2d385a90c2a027c04b8c0908f211dc34e80550282399202ad4291dea1f9c6748207030e04443c280550426073c171469d85564234002863285c733a4a1482791dea0dfc171868b0d390b7672882471eb2111c2228ec71bf200d420d8813103a0a1c78a8815107a1f9c203805f021e007c7af8f2f01ce091c10382c5094a11cc9b6837f07123bd416e8213001e023484c42dd9d160b727afc01f0e5208e40d7808907ae446c9204e519eb2111476384471e5e08e402f84111d9a174c333841910322054448878b1ebe3b0c76886d50c0216d435986af06060c6c3888ebf1ca23b2c01f811b01124dcc94281fd035a042284cc81f18113d96065931a9ebf11147638f59088e3b342e98419102a20f412d8ec11e5e199c16184a70b463b2c3948637266a411c3be83f91da21b5484c4f59888a3b1c2238f2f00be1044128823b27b2205441e82c505860a0c14084a71c063d642d1803d01263d9401281b116f93d7630a91b09e5703ec0444ec79d8e3b141238f209d8f094411d8f5c98133024128823b1ebd302679582471d8d2d461238df8928b104421d94f0918730244bb42b591860ad44a2497983aa0aaa15ac2b7056a25e24a2c945059a2d424d7d45b135d133e208843b02aa133a90ec68705c1483e2e98c0e899f14ac26785caa40700d48f9c5d30bde4fb2781cef312553b067aa8ec1048e3c0a8ebc67b01ba481431c4f5584a23d528e6cf030daa3c1a8dcc7470eaa19fa09cc4e3027146c69b68279012e0aaa8bbc093292544ee2f09202a1db1994a1a8dc515092c8e876913b1645455e86390a6a277017c2fd910b20da367c1f084470822020c100911b0196455c8ba913b0e29455e21a938aa277056c092911191e60092876d46b05a2150c4ea50d9a19e3dca865c64d14551b9e36086e6a15b1ddca51872ca0873f1427b8fa49fc3032c15544ad819a193425687d49fbf1b042954e9383de15bc2d54e878c2a4eba6bdc4af2a2515463798550918f0e6c463828127d5231e4638ee7051a386a6bcc6cd24cd35b67bd83051d05359e9bd93d28fff1ffc7924d59886a12ac3e047158e2a45d26a6c0130111156630d855908dd307e60f88249a930264241846a9a5b154c26b4d29860e0c6418e8e869a4f349c18283171fbd349e75082ff1d25342e11082aa97c307dc1db80a723712a1e1a782bd1135217e5f090a68aa307bc2b7952510be154253dc27701a254821d3c8ef010e27521ceca7b073a0e9c5434d0387c60f846814d01859624122cfc59f23e5)) (q (ReplayFast.packedGroup 6 0xc9e1938c07058a2bea193c2c105922ca2109d1971af61d843a28779064e0b041f8891914de2cb41098aea87e30b0453983b707e220143fc85a9114f537c4f445a9a3c227642a18aee864f18842d48327145a270450c857907861c5a2d4c91918162a545ea87170ad215cc2b28be8864f0c9c2a18a98864f0c9c2a18c10864f18842bc83c30e2e150c5eb421393da0fc2103c6df0bca1d1434c9158832349141fc875e829b017c4564055888e081c85780552636111c10390af00aa053419383e70322032c07d8213041e17eca1d88bf03ca04940bc92290e29081e0a6832707ce0644223867b00be104410380830196084c2fd943b114e10d432c92290faa027c01281791ae6446c81d86670b520b04a3945a9963e16a2453c327040e0534223867b114e015488d903b0cce5212453c14d064e081c06582130e2a45d402f85fb22160f9c223867b0986049410080fb2076199ca41946684270c9c02f821324560aac3aa8a2b0ca600142674207829a017c45684470cf605345c181912076199c10385fb272e0dbc4db847b135e10d4161874b9626126c5944207864e111c33d800f24562ca44b0892c829b0644223808704c2084c98d90af064e0644130922b029a0dcc223867b010e314422282130e9608e414e81f1207626bc10380e7114d05362238191010e0984109874b0cf60532453c2851c82303c702414d829a2fb23a5d435263627da193c191088e19ec02f890b001e084c00a801f064e50d415982cb13ee0a0450e88a70e96021ca3d88ed0f220f841b9894125711d2e3a587ed85662b223a5c74b05663aec56685390a7e2b1c3f68ac48e97150c72643278322242c00784470cf60c9c59484470cf60644485800f064e279459081911216003c223867b064e283c109815512862cbc3a5946692871b441bc43278322111c33d8087064e2ac41b9946e9283104421a80d921e90c9e0c8832706e6111c33d8087290d0c9e223867b010e2adc0c8890b042625044a181550a8614fc546874b064d2ade0438191088e19ec55b8373260d2ade28c844718b1283e0c8890b0426111c33d8a61141e021c1b683711575283e0c8890b0426003c223867b141d29866bc8127213d283e4f28153141e049c84f8b1e941f0d0c6bc86c328e1242e1308d9e8323111c33d81910dca242c0438a0f15622a3448e836120b64c1a507c90b04ca088437281911412283c48580872636063a507c90b04ca088404286e50322017c2088025012628240c7490b888e283c21a890b0e2a41b485381271b3e064433d90c71706017c208808304de0092485ca0f0dca0644223805f001e084c4858015011219ec1aa905b1951283e3728191088e19ec02f8411141e003c1098265002a007c53091d30bee1104915945894c319ec1aa905b28e1283e50786e5088e19ec5308ab70dca0934223943518b319ec23d4a618dca279a507c6e5088e19ec507822114c22ade82d847a94c31b940c88a08941f021c3728191088e19ec55d45938b2631a41a78349172526d629f8c628fdb130c3c2c1551fbd1d2e3608a0e83e349c493d910483231b943c2874b088e19ec0f8952b226a2adc3f689b5174631b41df81908fdb1fb45304ab7a86a0a0450e41f18f0a09943a584470cf611140f8943520b62adc36d8c5905660b2c142894b20660884a5c90ec98b34094332902e956f31649d489f7850a0a0c72541f18f0a1d2c223867b03e227dca5d946d245252ac6288f01050a3fea4fbc05f0f0a09942fd910b010a1d2c22383e10cf611142088a610fda27dc0ff948f08f6063c9d481b10a1e1484261911094c319ec4d741f187361d2c223867b078a0f1ca2e81918f0a1d2c223867b0fda29845d18ab718d631b40f8812f014e06446288cdd886a11ea3f6c2650cf627dc3f6818e93ef52ac1108b3d05620d844fb47ed81261e423c2c74b00be1fb4836878511af1dfc46a4785888e19ec3a58785007a337446b8ce9296a063a674c18f06be3ca266ec03f088e50d482d8eab049a0c440b189d48e97111c1f084110106021c10094130e8e1d2c3bf8cdd1b3e41b4065911b0126390c02a4cdd810e036c223867b001e084c659943520b6279c0aa852b023a3aac1888163074d32ce0438ca9a83216a255dca8d15762ac2634ca07068e28a2166c2cd15b93166755905b02c63402604cc091d3213dc7504c0989f213ec8064bcba456207a539ca730a8626ea5e0c12500aa042250ed04914392c7e5908b2893cf279c58f4b81961253544ee4a178d821b341bc47ed84260054044478580be0222312c77b1951169e7f984e11fed164e5c08a1306b62f02271cea709e63a921edc27b04ee090e30e8398840f084c0078445040e090c1ed859325390f6e12183db083a00e4271803909b6137c27b85a7023a39a22d4c08713c9169e7308cff1be9138e26f84f11e6a047473142439e460a2c6f682431e3e13d48a7811d1cb5090e66e869b003e0a2478488a7215606c472d879109c603d40928f1c840f003c22384450486081c2d3828b1e45169e20c859385162054767878b2845090e78d8ec9083217bc98a42078426007c00a84470cf6003c22283db08323c8c7628ded040e17bc30188891086090c78f85a32176129a121c603110e224444084450486047478e8f25081a1a1436a88790c4a1aba121c445002a) (q (ReplayFast.packedGroup 6 0x300e35f85fc97c34d6420f4bd7a09e3e8226ec4f709c240a215fc4f309e2137481542b5856a0afa5eac5670ac21be42c84ae98146426a471c77d0dbd23863a8872e91bf1d3c39747898f1201d244cd08f192d19b624f82cb0cd9169e0978e528973162428a41ed8ef6504a011c5a709ee137c7ff402199e612e200ec37304c9005e0f688df00460074010801711322ba4470854311c52f06420858e83db008c00e8021002e238429c8898831b07b40b6818c97171b945d14b519056498a275c03b09d60c82597d0a30abd2cae3bf83fe8dbb1b0c36e421d8be20872593c74f0e5910461638be0847b104411e4b23835e144a55bc3c5156d2c866948d26963f0ccc11a4b1b83fe49ca580c53b174510060ff83cb08012be67ba8fd3060e3b8a57ac78123152bbe3bd83c72a3a450a576ce491ba2038c7e94aeb83b2074c0db4ae98d825422563c64d09192aee06b8732956f414c8c143258bba0c92558c36f0d860cfc0e98404953316ec2e286a0952b41b4915490b921624aa546c78123da06448734a7385860b044b74a6f9ffa3ccc185901694cf3a7c78b831d2045293e51683191a4d28b65168e6906063952516c30106363be250ecb8b17262ee41d190dc8ab71d7c2ad89c094331c8c38e875e941f36342c849f7840210124edcf15048e3b0a4ecc47f2661270634784d6872751a41c9912292f31de497c496186f2504a4abc71f25f122e61598a628fff472c2c747ed8af207bc8dd427f8c3a0e4413f44119eaa508476043278aaa1c120e7c1cf04762d420e7ce0304a2378a02ace890ffd003e00780550efa111c0e7405580aa516402a8957001e111c02f9119280a020c10093ab0eaa116406687d5234e042202ac00f12ae015402f922b029b11649d540f38c1e18443af400f829a03cc02a800f19661fb20a6c7ed00aa45a42238961029a00148ee88b913a505363f6805522d2111c0a688ab001e258419389e30822279c2a08b190eda282c8ee94ce864f25843f6805522d2111c0a688ab001e10444bc89e7064e1db450591dd13a525e62a1896180aa003c58647ed81e6015400784470e2a03748ee87ed1e0625842a1890a92c30b1c4ed490b858e2bea3f6c92f29d6293c4b044cf91e653b20a6c14d00aa03d43f684cf11ab533ca65854313a5133e06e80f300aa003c22391dd0e29124688b91fd0c6d03ce02a849101e6133a3f6c0dd0555133e02a800f1d760acc3f685431599124602a800f161a015400782cb1e050b364bc84028427133c51540f381ba3f8202ac44701e6367c248920717060b342238d9f0922481c02f80f3011200548b380550bf6442c8368d77088a1dec46a890b1d1e084a485c77b0656548c1ff4715a8322792109d48f117e11ec36682130ebd0b362238d9f0922481c83680f3059a1dec46a8ba3141e2862248c05f01e6459c02a89c10bf6442c6cf8621088e11144ab8a4f0c9e19fc3be8747121626bc84884910e2a148406f89f7058e0b0c4ec8ad293ef4a3c4a049d9858e0b0c58083bf13b1242e2238d9f12ae193c33f877d0cba03cc48549578c6e0152166c9f717260b344ab4a1996462eda507cb2312aa0b4456d49f793ee25341688ad293ef0b3c169891e93db0a8c8fb936c93b32bcc57c89db16022bec24d8e20939b0b1c57849c180be03cc6a649b18c2a172a4d7c6131935242e4858d9e92c30b0c1638afe9217523c52786571286242c16083271255250e1638656928325ec160892e92330cdc899490b9476300c4d843278a7a0c9a379c98b130214f44c345a99322273409a8a0681e7104402f84471aee17ec8858083010e41b46cf80cb03ce03cc100911b234e42445e0871483cf47e40fe81e5021202b483940f381e60514079808720da367c0418055088e111402f841103ce16a404f9139234e070c8ff86fb27ae0e64394850c83cf079c02a84470dca03749be80871b3e079c041906d08221d1c2d4809f227241cc8ff833e8b53079c02f8083010e1b946cf80dd01e641b42fd910b088e12449b990a681e7079c02a80871b3e032c836808300be17ec8858d77088e111420885a90de61b9428980dd1782074c9be8747067e049c012826f013e03ca379c615106e037437988bf0ebe1b34248809f193522fe38e85168de71c8c28b45a983ce021c8368083088e017c2d486f3106f1b0c94346f380be111c02a8083010e079c2d48d9f20da17ec885841101ba1bcc012936d02f247fc8a190a70e4a19fc37fc47b058a279a379d06d1b3e17ec137809f245212448ab87148b5341b46cf84110dca03742d490a7213e1a5c093802504de0bca2d4c5fb221610448ba84912452027c8d391ff004a41cc9eb86f283cf01540438d9f0196017c2fd910b1aee50ec0f3801f26da05e40f282010b511bce1eb86fe8b53367c836833306fa35ec2a8d3ab0c6d0fc64f18b2b0a822c621d0c3270a7e14f451d432793be150c58e41e7810e41b41998d9f0106017c2fd910b088e104401282130126027c248911b03cd084e3a486df01b9079e043906d213e367c208805f0106009419985fb28760d1402a80cb221635dc223826f013e026c5e081e703fa084c19383f105820b241d0883713ca2bb453888050a7e05ac3fc8b1b070e037c3798b2687e3427c259843517da0b145798a6715d2276c29f849902d62bd406f855115f1) (ReplayFast.packedGroup 6 0x464c8078447202a408c36a90490b59464e80f85d501264c1482493f5202946261ca81e4a24b4a040a984d8a027486493b4eb3a046299c281913a85bf0c2416f48978a06225c89293c89d4f14ac0aa81469d4700fc34044e5a026139475984fd1d45139627284e71d4d404e8098eb4a2fb1bec1e3872ea2ef0f8419983310322186e04d81e48ac73ba47eb82571b8111ae236846b0c36158a8b9c0ff1c9d3b261b98b9482fb1b340ad91c314c20094728817d03c91d5e3ab8ec89fff1d5c7ff40638eae018a8aec7572425409e3ab90268be71d5c2f946ad8eae1ab24f6c75713d9133e3ab84ce81e71d5c079455b8eae156a4e0c757138128663ab8a1883231d5c0c84a8d8eae2a3248cc7571231079e3ab81e690931d5c42448358eae20d217ac75705e9197e3ab865e8d771d5c35d51578eae4ee2479c75711e51a3e3ab868e9ddf1d5c77751558eae547a7f1c7571fc51ba63ab86e88d231d5c348514f8eae49228a5c75724a9393e3ab8e4e824b1d5c0924e4b8eae392a8a3c75723e144de3ab9146a1631d5c85846f78eae1bda899c7572295390e3ab915496331d5c72146818eae1a02070c75701c11d7e3ab875e83cb1d5c0f24253868a094c12c9234962f1d5c347940a956b162428b851109b2377c512c095156a4cc24f0ca270a6228924efc9df13c22c6429c8b1693c314fc9df49df93be278429889e28dc7398c37151318eae064c34046b38ba21acc9a6860488bf185413c8f03236d10c69d39276801316dc2da845f001210c288ec41708952ed629f8bb4a22b306c4c5849b18752c4624f8b10a223423c8504a59a14211d452c882284ab09548f3510d8f164c12885c53d0a662ed2882cbaf0a6e2eaa501c531140543d63ce8920848f091c87a50ff8a16509a87dc5130fd543d69308a14920b007c13e48fd920223f429b8904a1e7004491350ed807e4dca875c7070d5d2efe1a48bbea1cb00fc0a050d78a364312596c9b305862cb248dc5df060e48f248ac01f09b1244e48d89130ada245262dcc5b188942ee01b925ca16f17748c44b4b85622d2a15ec2bd1d5942ae0f98a36a1470db4919509b911a2fbc50f83611719426687f8a330a7e307261bcaa3187a30cc2b98aa4954730dc555856d154541ce51e856d146930de2b78579186d3d967b28ba49e5f07ec7974bffa0e615dc5ff5073954615ac54f50718b8e16fc31a505f8daa325a82dc5e30c69413e0089318a06704ac288502f89ae1bd43974249a6220922815c0132229316e24d849d18b540a62779022a04f00f49095025a32a536411949f9895e0b721f8c3f113e2150c5b343f18a7a14fc4fc43a187420fc27ffc3e10f021a3a7fec345166a0d527fdc5410a7e313a7fbc1a520fd3fce28493669d573aac0aa85289fbf1b5420c8f6990322054448878b210d3d9e0c0870307323c0c86788409ecb20c45cf4e85863a3a12763c8c90e8e3b1a7b1cf731f8a0c1c76f4f5f9bca381c1838e1c9eb33e3c76a83071ed53d5632684a915213ce63268f37895219fa79ac4a9213539b66c992391b59143e25f8528898f3a0c73683071ca501e60ee81d700f1019e263813d0a1d018e03380629e5f0b247564f29814e0b1c8e24f1b9cca06d2781c09f0c3e09ea77cc1750792319a398d0e508de186c3984eed9e320c2477640d581aa0092766c3b723553b2e92c81029d93079415191929d8f12fc06f85832a353b1624e949e9d8309442ea802d00a603a4a0a930a9d57149c91886c505e12ad604a8045016a178c3098639156a18d23a1c7bf0861024604887428c1343a44204607808e047428481468b5b18242d68606924300ac96445f38be624824d8c3bf226d005e00b89b083cf005c0f34a99802e2a62752c0172459070e00b81c2882b005c20a42d7802e0b5a37ec0170df91a8600b86a082ff005c0bf442d802e10b2747c01729253a3600b915c9d13005c8fd4e65802e47e2731c01729b92d3600b8b4c93e7005c4f94173802e05ca545c0171515396e00b93bc9ca3005c9424e4f802e435a726c01723fd392e00b92149c93005c8be4a0b802e282a721c0172219390600b90ea9c43005c8394e05802e41c231dc0170c75020600b8080804b005c01245cb802e172a701d4b1297533ae675905e9bf74d2c5d14afd95fa37f26e8c017010645dc0844d8d85060a147204ceb85060a147274b7596ea3b4a1efc64707bd106e01a841a99a700d46fb424986a633ac1248cd2981b1b049a444dd89e61372527c39b149d232637c8c0c902f175440b421b84362322292c5f70a49342e3278d0a8717048c1c547fd8bc21ff22aec1fb0ab935ce35e93aa997f024c922400d801a32fa689c00d1a2535060068d409ac700346b14ce3801a338a651c00d194535960068d649ab700346ad4d4d802e45ca3dcc1ef0f71232630c88c89a771d9c7464d2984ae4ed2693c4fb25e501ae06a806a9a030d3c94b47dd82de1f723edc0cd0fa90a868d790f3054119b63228771223a1f6c3364cf389b644ea674c12f1cb119be3b886430cde4822078c0c301e11cde47186e50e371b0c1ba47198e361cdc38c4cb38cb2185a654cc3b1836126461f4929925e24a429b892a98d30e64631c61d2721316604a91c68b6716cc9cd4c118bde17541208604981f178487d4be180722f82605cbaf093e2542603cc651cf9)))) (q (q (ReplayFast.packedGroup 6 0x12b4040867d169e0dcc06e83e1050a0a0401e808700fe3c0c923809320fe12ec13b8025156e07fc732848d023e133a256c67d01022d3c1b68283050238cc71c8f031c6212b41338d851a5e3b0471744ad84c238042f784ad21152d3e33e83e1050a0a045a78d6d1d22036c4e887bd040223cc0f280c9248e4cb46e59015203e49e47ad802d0baa17bc028941521493a46a0291ef016d35b61428281001e2ef407d91fd01ea100c3a484931e06491c1ff9011202a403c23c847520922c4a5fac47516252ef601e940523de449a5a7c283050a0a0471d8e331c72490400c809713d640aca028d8523ba3b0406e864d0c9638bc2a4844093d70804084467d8cfa274c11c8285050202044f5834b04ce2ef406d92471b96407c01685d517ea2d3c8074bf5a48e03dc257820f06a60a14140806922e6482c9f14b4f80a617b49c680730f3a222c302930505920acc29b8b4e977b51ec05b92472a2e4e4404987350cf2170c13b8ac380224d0c82949eb8cfa274c14182850502020471d8e392482185400c809b04f227ac1338bbd095e2b0c31b85bb2686450a5dec281050638e44f58d85005a19f44e982670baa08e4a3d865d177a38bc02985ed260a220444487870f3610cc03982c7296614e49774bbd85020a0c33e89d3010234bc1b8886b13e71b5471e49eb8baa19f44e9823905060a0404084470892021c1308e2f1c5a51ec70088710bda00ec32e8603110222243c38e9093a724e425794588cfb0a1414080810cfa274c4f9826713d61ef49238dcb202a407c0498ec104ee403c6348b2b865634ba4f5c9eb0cf92bce20b845493e727cca2c4a2180a217bc98449d38cfa274c04389eb93e651ea4e9c93928b2491ca2f467d85060a1414080811c7638cc71c92410c2a006404d82790cfa041c6c2893928f63b0413382751c5e19fc6978745267919f614082831e0638c42ea82510cce27ac49c82611c0217bc30184ad910222243c3881b214238bc22293d91c590ffe01e805d13a5020633e808104d9093699993ea81033c0c0408a211e1a0ffc1fe824d010e516400784af095a3c2c78784750fed28861ff83fd010209344f5826d14412b0e9998e3a9443020412683ff07fa27aca2c84af020e27ce923867a93d70a0c1428f03010e516400784af095a1fdc4f592472022403c23a901493d738c471784751c651fde5618af28d770c5478c43ff8fee02046b68f150d762e541ff877f1c061b5c78c46bb8fee020478a86bb1ad91fde916826d245a01fc0428283010235b413289d31c721fdc5ca83ff0efe380c36b8e3c93a74e4404985c313d609da3fbc283010235b471c86bb8dca1b6c435467da45a0ff4a2c84af07d648b4040824d13a50fae3be944d0cfd0dae3be912d0dba0d5e899823684c723cc05a415f8ba611d4844841c81031b9413183fd0102491c6b69507050e0a040af94ca84c71b9413142758ea2001450594fd1065098e1318b950102491c1438d6d07d60a040af92b084c702049238287050235b4a3d83ff0efe380c0afcdf90dae37f2040c2891ada231c6e29517010248b41fe89d328b21df433e4081918e024c13b93910b86545c6b682810512371478183eb01021aec06d83fd04ea098c6d083570022010c11b8e6706460c340af836b0fee1e6c000435785120a0479688c707d627ac064822700d2019424a8f2706ae452c05c435781fe3cc423a8bf5177a0d5c51049eb804a08dc0bc82e518d109d60498277272200f403d89f304ea31a235dc8c701264fcc35d427584ea282235dc6bb118e024c13b93910b860a241408cef1ada098c6d089eb10e2057c73391c70086064c634905504ea3bba4f5c8c701260a241408cef07d6074c0ea90b11cce0c34a7746bb918e024c14482811ada44d48e387911cce3684186815f11de0ac44f54081a5260204595947a81034a4c14088c71ada0ff413680fb01fa03d404094350d76164a916c939172a50124e9c9d31adb35b41408289050e3c149238de893a70ff44e95227823600924e9d4cb298a274a126cd6d049a096c78a4d6d9df60a141418fef248e388a5bacd6d16e9243e02c94c8921b243c48688ef026a23a2486c13102662432487c8fb12a204bc487509786220c54774427585ca09d4012505d9dd241747ec4f3ba15e425c7e14df79bee3cec77152239dbe384c1468f96a43b075c0f18108a433047c0ae4d6d863a35b290ac18f26d5484e2ef803726453ec631d852896931854a14499f90ae15124bac409081a3ec2156c2c1055a2d222b6c99f1342269c4ba856d21b93a6e18e8e9aa4131a4417851ff8df2060a08ac60d022947ee86391b7220547e618b83191d053db67b68f7d062e39ba7b6c30b05f23db28fbc179004947c63c585aca3c33f8c92c415382a604a2702c5851c09474e3be918aa38b07f48a54eed96423bb472c4dd58bc6005a2b1c563049e09446ea51c38712431a8ddc675115543de23f9174a14b4124301505580ca01840f2476383b643dc82a865109251c5e24c89008d2f049c34b8c928d6b095c89d42e18bba00d434381110a06429418488971026206488987e711220b8435a87630e2d41de2e89076a36301148078dcb005a014c9cc51a78976024c9fa844aa327174c2f68cfd058a180225dc4452016408c27b8f9f001e08e48c98f17097622228c9cf17203e) (ReplayFast.packedGroup 6 0x4b8c16482b3168d0c0683e9364848f011439a4081a0564902001c4ad048e4fac040869f00061fdc1448cef1b423cf4a8b9391012609dc2e18301099620a407f88cd04ba12341598ac0891b09745854301895a091c9f587f705124e442e1809304ee33bc001869f0102274c133848d095e03dc07f8887044e0cac48491731dee0b241598e6706022cda484c0f7051233bc113832b28c245cc77b83011ccd1fde001869f095a091c9f5808119ae3c546cc8f170cc60974a8b9391012609dc2e187f7099620a407f8b0b119b099c1b68887846e3bbc0ba925890534e442e385c3012609dca02826706da08dc008801b20fe324c55b47f7895a091c9f58f171e2a198c34f80030102274c133848d095e4b8a246d3910b86024c13b951728f619e405b8ac30e69000e34f84ad048e4fac040867b091a1ef400182891b423cf47988f032a2e4e44049827704ba1f6c2e18c690fee099c8d947f799de0cac777823703fa49ba001c69f091a1ef42568247286a19ec9f580811e2a3664001825d012609dc6348b2b0cfb099c585448d895a091ca1a867b010251eca02826706e60db406e8d2f00060a246d08f311e4e3c0c0748f2d091a264a001c247095a3c546cc8f171e1e3c2c07489c7000619f234fc4ad048e4fac01e869f01fa1fda34fc69f095a091c9f5867b286a20a404380fb001e100c3a487c1110e0a247988f271e060ffc796847917e9221e00784ad048e50d433d93eb1e1e3c0c1ff82ad13b62c4a414c4ad048e4fac01e87f7895a091c39a93ea8d3f12b412393eb007a1244a2f8734892351ec0439458848f491c12342ad9e1a11d4785424d8ba64fb2123d241012e091c1568107020612bc100863728b2099c256808124821854126801904f216ec9a18e46855b1244043800f095a51644e9913d055a1a7c1438df31bde3c0c3c9c4751be11a7e2568f0f1e1611d433ecf031e190ab615687f684eb3c541438df8848f12b4040893d050e1e4c13a8ec11bf2490430a8019003e09e434f824706da099c33e8b4e848f24f414384ad0f2609d47608df90d3e35fc12e861504f2490404d8019280a19748f6878123de19cc0e99147177a378c12384a11bda178c2e58c032a22279a250c0510bde097401785d31ad9091e2f784431bda00bc2e9824709b613e42508dd68d3f490400f80131d820f8425680810892111c8158ded1bde08e41b9836d0ba617b406e869f0cba1e048f78603241205044438de71bae22449638dfc8d3f421470142758f26020413a88cd1d2109d64148793127a0a1c2568df91be635fc12e80e904ea099ca0291ef12120ef486f4275a48200643c9808104ea501434f836d0b7608da414c79310520202466c37301ba477446686369053490430a801f04f240ac33e837301ba477431b4793a48e24e404084ad127a0a1c3c9882904ce51ec33986750cba08e46fc8d7f2482185404d8279228e25c46f789f31bda178c31c85cb0bf21ba24f9c5d3260a4ff44444971927234bc1b8908510d520a649c844904c2111c438924728f6197449c82391bf2378c6f68def0ba6015c98288810f0e41e48628ea90a720abca594793927251ec040879304ce09d692086150032007c04d827904ea19fc3a28fdb07311e4e923893910e20204130947b0cba08e449e8287095a37e46f98de31e0649046f8809713e637b42228def091e015c23a90a110521e4c75482b1055e25c24f9c5ef1be6174c90786030562222440d8843083214fc253493da48e12b478a80811bd6490430a80130032007c04d827913e6197449e8ce90ce6422433e836d209238da844c4ad0c2a09e4920801920562ef46cc8da701c6248a674d1ef095a020478791dd01ce1d4406e827507320dcc4ed937321be242467488ea927b27cc32e84ad1bd6185413c92410136025c78a8081127224f48248d9901c652da824c23908920984824493d927219742568f031e2a020478780e7127a42241338d2f27ba4cf2844c23904c21114824cec324063c2249ec4ad1e1e3c34785848f08ea25c4157893ca023174c98a929c93e712b478a808128f650141b98e030f2b1b5478c469f8c2a09e4920801f280a4a4433ec37306da03743ca44ad8cfa0204256869f06da27cc80882672722024c2e185c704ee08dc008801b05e22adc05c44bb89763b02808c2850502112404391a71d8302dc8f78eb693e7020433e869f06e603741b68283050a0a0471d92410c2a006400f82790f2a27cc71bc267169f4be411b49f38cfa020434f836d06e603741408285050638ec920801f0c2a09e43ca8f671c7212b4224808713e647bc2c790e51c6e302428b84c493e70a0414189f31c051e561f0877b24122bba34fc4ad0cfa0a14140820501022d3c76090491b96407c93c8f032a2e4e44049802d0baa4044265860b0b8609dc205940501b6080407b90891eb617bc028823f00e61e543ce88791116408c34f8604a11350ec119914b24b1412625d8e909d830a0c14282811c7638e46c29241012e3b040de94049d830a0414282831c76185413c9241003200b42ea82510cba19cc5de8e010bde01446b6c7cd0c060ac4a0a4bbd846617e437492f8969f2d3c07e8bbc969f0a0c14282811c76490481584bb895e445c31b44ad8cfa0a141408081169e0db425684bb04ce34bc9238dcb202a407c760900e8977)) (q (ReplayFast.packedGroup 6 0x932140cf15088e3c2c2f680352436248c36d82611df5093e0588239001e3c2c6f580350ba6459c72c84f9083e20543c587952325039e2e9829d0cce039c94e881d102a1f943c5883d094a093c98285ad05aa3c2c36883e9001e088413083511df5093e2398239001e207c1564213969a0e62058c285050202c41418e3b0126000c14e901f04a2093c9158f5b05d6032c155800501ba1864368821320f2220460842138eaa4dbc75487d11b96012c807803d04260092175c0b1050a0a041278f5b0006407c1418e3b053a091c80582eb1b960d7625082cb23a90bae142828101620a0c71d8003053a093c7ad834b05020a1480f85d504a20a0c71d90150cce1f3477f8dca849f0bac14282810162000c151901f04a20a0c71d809309d6093c805835d203e1754221900f23621e74811888b20bd0d7602294d10215093e151901f04a20f9c127835c882f010c3e7424f81fe024c20b80af049e1f3e8b9809120a9105e05c8043049d0d7627580db203e094480a80bb0cce105c6e5901f053a43549e9881d102a1f943c582d50b5a0d743688fef19120dda275c2a50546407c2ea825101260f9c01e805d1d1e03ec0878e4f024a3a7c80c80b9030a299c814909c85d70a1414080b1050638ec123900b00060a8c80f825107ce02dc0c0824f9d663a7a0c0c0932162067c0328e4e82bf05740f240b182be024c74380b10502000c14e82eb27ea093c443818122d24c6c39a804309d63d5c8048dc7201a3a649b787cf242513ae8468281049e19d432781db228e18544b884eb16420bc431c85cb0d961ba2275c6750c9e076c8a383e70b7613ac1cb875f05e21b348718450910f12bc256418181620bac0af828101264fd412781812012403432e84af0e6a010c74c92130f8a1e2c19cc6d50b590606140815f01260bac9fa824f016219d474380030c9e18541f383390c721ba437d872f0bf2172c34891470fd2060405c80430b1a2c84679433986720bac25780b0867302c42df80030502057c04982eb27ea093c33a864f07ce4c6c39a80431d0e13ac1cb875f06720bc2275cb2112e10bae0af8e87000602c43278615240e19fc8ee87470e8a1df41759169211a076c0ef83990c721cd42df803d04ce4c6c1a082f085d702c4001864f0cfe481c0af8e870c2a0f9c15186390bc60bac22a44e59fe20c7474a4321939a248a175c093007a017439a80b901f63a240f390532432452a11dc0931d0e18541f3803d00ba00940bc839905d6047c2e589ed044a3caa0afc2810506057c700823b000602c414e8e390baa0c842f7865d0c061f344408d8520f21f442238e2e86430a041418e3902be380411d80b10006185432e829d240e18e42f1920f1c59057e0588321095e0c8408380870642041c14082831c66000c05892071c7217541288615001e4934717930b110222243c3881b0c72207c2f18e3102be38b2190c281050638e412880030162193c1f384e50e0e1de431792071c7a221c1128e491c821a44347872f1c3e38d419084eb1c590c86224919f1afa0c846ee488785020a0c4438d8501621de40168281050638f412880030162193c32e83e7121238b42218e2f227e1b542f6816502c2479c7118ddd1c3e0cac561c11b24112426128869e910f02c4128865d05060a0400784491c5e38b42f6803b04991fde2f186388f5317b412644e585020a0c71c825100060a8c05886150f52139468586390bc61fdc5428e2c8f530944058865d0c2a0a0c14086390bc638f471688871b0a1a7e52986d523e22052272c281050638e412880030162193c33f8e330efa13946c280e911e22dac49444e585020a0c71982510006003c92688f0864313bc19040b180061a7c0658615016212eea7982aa8163000c34f80cb01b6185414083e712123a1c25d8239010e088c1368ac30c6e03fc31a917320e217342f180b11b8e403474c9213063a1f2410687a9001640fa058c23901620e540f2811f192502c68a187e91642060489d84db01621634272901a9587089404390711baa115225dc9091d0e000c34f80cb0c2a0a041f38ac301fa12ec31b80ff0c6a093c2dd8ad303b24fec48c914295a7024c00183e72296079405c839500862c8456982c915b92b0e04980cb0c2a264c08581fd049e2bcc31a80b90bc6010c80490051d32199c0a849f39d36405a127c251049e37224c9c0931d0e0a9406583e7007a03ec6e8817913da388408f93fb22864a52484c69f05060a040018e391212041c04389929213094430a8283050218dc31a87070bc638f44848e2c932709447198107001e49348d948299cc62c623fbc5bf1c7a20a470f469f8d3e024c74387f71d8218dc9fa8b8320e202dc98d87e904da324c1334971981244ea49ec49509611fde34f8093095a1fdc22a44e58a0613923fbceff0d3f185414182810fee1a7c14082831c72094431b87071c7a24264438d85119b1b5427b8f6914a5221e01d82830502111c71786d509ee404c8c9469f85020a0c30a80031c661a7c3fbd05b1c591a7e71c866704a20a7434f920f1c011a7e71c869f0fed20a618e90651bb91a7e1f4803b0cce094414e824d27b22a142f6881d102a38bc3f2878b05aa16b407486d11b0a003ca36869e8fef2e0c1108e390cce09449ec8a85102a1e2c2d686d128ea1a7e13094a51c4512b602280b4891b) (q (ReplayFast.packedGroup 6 0xc14080b70c6e44641338b828503032c30a84ba8477002402b80b100060f9c14080db019608ec022824f050a366478b8093017207f408584170886103478a8f0b0056271a142c057008a000c065800901620f9c1448da1012602e40fe810b082e110c2068f3d1e4e00ac12e8161227e3d02127c61520b508ee00182810196002402b80b107ce0a1411d8d991e2e13ac1278417081a058451c424f8502036c11d80b1050a3c5c78484eb00ae024c0048d990006032c05d810b03fa02e45f680430582093c20644eb8162198c78a423b850a000c14080cb01b6002402b80b107ce0a741448da1047613ac20b840d05123c8c0f88f3d0b2609741db82d50fc6206c9e545939e4607c4299cf3d04ba11c220bc0ff082d13ae11d800900060a0406580bb021607f4275423b81620a1414480091b42015c00182810196036c1f3853303fa02bc08587cf047514ce0588285051200246d0805701260a0406d80b9008608ee20682c51e4607c40b0823b27950a1600480b10c6e1c1c2998d991e123c541428f188a67015c001828101963a1c31b9117012641c405883e702f203fc2c980b916fa14cc021866512320bc2332ca2d0c1352fc5c9459381960f9c05781750fd2452c72690550c764862299c2810c6e445c1648a8f077a2e32275caa7076e2fb2140c057048e015c14082ad80861cd2140c28103e2015c05b8185001202c420682ad058612841448da108e23c8a250c1f11b323c24238c4f902c24f2c5f0881d001643d2156c281081a07c402b80b7030a00240588471051236847918f3d04ba13e40b082ad25f911c678b8f150cc62622206c0b11cce0a2472c428180ae0a040048ec1012602d402183afa0e218dc98d80b708a24afc2588ddf086a136455a906317f90bae5728988855b002c5f04181812606048e3428180ae091c0bc4275a8120372127c161102208ee88080008427302c5d8417988aa002602b8003007a00240bc91690e6905e677f80fd01f619ec073c64f012600f474783e71d0e27b40bc811f24a60e62004c0570696015c01e80030012024c109400980120a2402b803d0162000c1f3805d0476032c07d8087001e49340498993004a3cc47938125049e3cb423a943516260b045f9911717520efc629400980120d2c02b400981ce19ec02b8093007a000c00482138476032c07d807d16620aac01281790ea2084a11dceff00ad00260588f1500ae00f405880e71e2e024c02e802500060a8c787866507ce173c11d80db01f6021c092800f1e224934785840d0bda093c78682ad0c1a2394252883b0f0e424c0048878849f024c30f91390c1211c211dc0570162039c78b809300ba000c78786650f2222b411082611df644d42c940e78162015c0018f15007a0f9c12780e70c9e024c33f8e8f0e8a3bfc07d8087047627b42dd8e2127f5093e7878667053a276c761920f1e12178c30a824e81cf039c043899281cf3c3c01e8bc304c2039c89a907e81cf00f45e182611df60884333859280af039c0018057019602c49f58615095e18d431b85bb000a0aac13a82811bd60bac6bf8087088e453491886ff050f1b0c9d5428181624fac02b80e7095e185431a82750c6e1c1c2f182871e123c641408d99050b0974466428180ae039c25780b127d6185431a85cd0bc60a1c7848035083a20543c58f1904ea111c78586d52325039e058827500ae000c065810903fa041c4f5808701ce193c903867f22d235ec3a282811bd60a141a8d3e7076e0ee453a42858162015c083800f1bde37cc6f58003249a032c08481fd27ae27ac160825b1bd20dec195839922721e4c1d742818006039c327867f0e8a015c6bd91690cba041c043800f016209d406593d713d6036c9f58615050e3c3c1428f0b0bda174c808929d04b6205477d883d06f6129419582ad073244e2073c00300ae041c04380b104ea032c08481fd13d6039c6f58df30cce0a041db82c114e10a066f58a97077a2e4a073c003016209d49f58615050e0a140588057020e021c00782871e1617b478786670006032c4f594832021015e05893eb00ae0a1c6fc80e7050235fc175c25d050e18541758ded0bc6110c31a8def0cba17b41a886030ba237f21a8c053110222243c3879b070624846fa8ff31bad0bae12e828705d6197434f8dfc85d718dc38388cd1bf90a060588057050e37e407384471bde11246f685d31bfa13dc36a931f2325039e058800301ce4fac30a828108a9039e0588057050e4fac30a8003050237b488e80b100ae0a1c001800f047237e46f98667053a11146f680e7241e378a073c00f1bf237cc33382a5044209846f480e723ba544c50440e79bd21b94a5540578162039c76189db000637ac9f586151e2a0a7417583511e161f4402b93d50fa641e43cd881b110212849768d988943112478485d3006a33f4299841e86a3110c2238f0927fe3662175cf150bde3c3c3339011050b0a0478440e78162000c6f593eb0c2a3c540738d9904ba038c01482851e12178c14086350cba3c642e893a508863c2a142cd991e2a0a742e980e304ba083ca4591a3103a20543f2878b124608844ae82850cba18dc38388cd1e310a1616a8d010b59039e05893eb0c2a000c0738f0908920a062f1824f8c6a481c31c40e781623c5412780031bd6039c7878035088e3c2c2f682810596) (ReplayFast.packedGroup 6 0x361c151800122321aac027804d084a108c1f38003229e24640128ceb04e61b542e58893273e110c857404f830a361c00181f1048a11c42d282d5123100061338181096e0a8c6c3903b05d60dcc00183f700560f9c2d48001084a1a04026c5a5115a33aa000c18100560bac25b85a909b6099c1518d8720760894107837301ba48bc1a2946d04720f9c00181f1048a1154228802f0cc6107c24b881d102a1e743c589290b4a05844908a3b0002013c02686d30596180c50985e906521fcc401847d19ba290a494c3f706e61a040708013032224a436788490b8e50aa494d245086a147c29281e5071e0f540c191390b06157a25bc2eb06e6024c133822528da00ac25b84ad000603740498451078a06641fb83e7054606449d781e50b8e41ea48cc19510911aae3558cea921b1bf43f2c17f0ac916a62d481450b49198e0298a1525fa2054165910c896f00ac05b42eb80560baa16ac4550fa61142015c087005509166c6949c8057099c1118221044a09b41f38003005649f486680dd0126064416a945704890b5610080cb07ce0f1474493af0b8e1b3a122c267044600ac86683e7040249f406e800304da024c0c880bb07f20fa41108225030208e406e80930172009c1f38b7d241212ac0f880cb1c9e000c92280db053a179412283d5275e1c1c2e386cf0a32149422881e50a3e060c28990630a9624246c48e8b00aa107c97e8813103a002c42387e5096e0b5433188cd207124265d188e594020b262a18bae848b0f9c138838f0b9607942cf815c8057099c152826d068a099c1108225019606041f38003073600ac6c393e5020e125c12283d7079a0ddc3bb86fb04e21cac4148569084605142d28a8102c20b2486e8a5a915b1b540b08a3a8b4b16946eb828b1ccd0916065802b27ca099c110822504da06041f3800307ae0f341bb82710bca20a2015c8ad04da099c111822104720ddc0498045004a000c06583e7048a03fc8b99439024a079408f84430006011405c81b10da2036c288919b0b9a23946c48e5d1d16014c64b888111121e1c3cd929f00e600b4015851b1cc123965d082c9171909160228244915b099c111822104da000c65f809306ee032c1f3845508a203fc255845922ea1d7c744877707ad20ee00f936c8507167c3f141e986ee1b2c36380168303093c0c081e905061b923f1c3e705461f3c9b681e5082f007c0ae42838006021c13083730c6e1ca404282830a2e5024286811d1d490a0e20b80030c6e1ca4a0487e31eba0f240a241e9907606040438085000607a41328221115a252c46182830c6e1ca41e3911926da007c0a0851685071aac88c85a9028a395c1418dda918738ac1418f06910f221c36d86d912d23cfa456d43f28ca221e8e682831c4e1b5471541e981ba060400182611eba373c0f443a7874e0b2c50341e981ba060413080031eba0aac06780851d4a20ec03f8087287e105ca19888703d22ff485a8516910f000c0e188870a1a04f439483d6910f000c0a283c90c6d20ee0c08085010e1cd20c0c24f030120464bf89548f9b09bc3e641818302099c111822104da000c408845501ae115422883f707ce18543e781e50fa6057431b801f26a11aae355883b13360b2c62f483b90760b2c6308bb09077268c4a846ab8d4e1aac4dc82cb18d91f361f3827d0c761f32355c6ab0d4e2ee416589589023060417547e3a866000c28b8bfd0266418c8e1805509ee13c475a47d3886a12c23e8d14f034206540af40d781ae12c23e7c38f01364db23e6c38f03c906060c08003020e433430a82670446088413683e7095618d431b80050e3e1c943af87cd08a10606127800326a606022d4c90d059626442d48a308303060499943af8e3e1c943af418184ce088c110826d000600143e783e7054606041d784548f9f114465f83e70c6e1c943af941f0f9b11641bb47958df64be20f1d21903c9075e0eb81e302151e4e04b80d88f231e4436d86d9204104ee52a813a8deb18e437a85ca8f233fc436a8fec8ccb03cc50c86388a4b14942284593a21e4fa2175c2eb058e0b2c5f64533812631a413b44eba89a4a4a25dc5f9163d12860538a8e882f105c16494c2882f23d41658a28881b50f4a5b435d9a5e114211dc7770e5902c611a8e6500af38840f2400980363a3a001c23b0006015c8b4908d03aa47b40048d9104ce0c8202bc23b0012015c001817901610916049824482f301140498887048902c60bc80b0851348c4142c285058e0b0c57d8aff0a6e2bda142c94112520b044614281834e066c0f240b180ae08ec049867b095e02d4021840d016e061400480b1050a0a2414042859b323c5412e84a0850307c479185331b41091605a93f9017105e6004845100060a8c0bc8057000608ec3278093048a02d402180b7095245d42fd92f10cea47bc008931b07ce3a1c0ba8549228e3924142851712860a02142c175034e0794292852121a22712140d1b70a2e135c8318980848b08ec25781788477015c001823b0126091402280b504eb032c13a82aa848b015c11d8093001202c41408285016e02d40c28043081a0d746cc8ec3048a12821aec00304760a0400480b1053a0a247918da11d9e0d7479e42858502000c11d800901620a7406d8285051236647848ec300a209144b642859e46368476791d51e790a0611d800900ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261c16180030736029447485391221029610581ef0af234ec3f691e30d461bb4437886d0fe21ecc3ec8169053602a405288f712ba232c10a835f23c92566161894e920f2cb44838539134d250e161800112861b34026494386f209648a6823c8d3b18dc327878107ce1d7c00091dd095e125c310800307361a743608943129a2c2405b892312b226ec29c8a6c92b3029c4ca8d3b02560c7457e494d93aa2b6c29c8ad892872cb44f4853916491a7631b864f0f020f9c3af800125f2242c4a1869c91871aa4461836113c63bc44dd49438d9a279a34ec64f0f020f9c3af865d06f21b3c941851903aa1a74721906d11fa43cc6c48e8b2a0a3972485c9d5289e2b6a453c8a7165923d606781e491d723ac16589e486772b84001894b06f2230c7838fdd2752518a160c0030f9e00041e783d704de0e4431b92f90c9e0cec48582c1058625344be820b129a23d41af894306fa25ec3548f0692871df48aa8375125308f472182589217000400187cf07ae0f3c13783910c6e4be419d86370002242c4a1877d1251250e000890b0c9e0f9c3af89430d9a45544f3494380020dd437289288677193c1f380cb03fa45a40f29055046a388419d80af23761d7a4a0c64f07ce1df4731875e86530f9c327862f065253fa495c90b12532bc41638ef312812406007844a91fb44cc11a46cb92560b2c59443298ebe44cc015823483d30ccc3af4129a19e3aaa02acb91177e289a000c0010c9e0f9c00180550252481c3bc918b0c2a18bc38f872908921d7c73181e9078e53fc11280171ffe167c28687ea83d3000432783e702521de48c5862f0c2a07a4a7f8225002e1a3c001871f00aa1d7c731920708921ca4043850d0d9507a60948003079209bc1c480010ef2462c31786150c9e0f9c38f875f1cc6481c02a84490f9e021c04281e904063a3c13289ed022e0484194400980220022379c59f0d92172a141c57914fd04a6000864f025247743c0946d00aa0f9c0428283088e16ec2df86f3211a00740ea81df019e2a3436785292a1e22b6355888794621fde9978c248d571aac2a0853d146d1bce00081290f02000c141864f099616fc2dd8055010a185404394a923ba111ca3683e7272e4a0c37281d303fe0f5413783911d1e1d7c367852909861bcc4438c248de7221c355ca3b0a7e30ea2b6c5c704f904a602a80010c9e000c04281290cf6462c94984470e8e0f3c13783b325b5132611285ca82530154042807f0002193c1f380030c2a1f3c35583cf071209bc1c8812904ca0894110856d0c721b4c2df86f30cea1d7c37285130d9e148c26446f384ca0894000864f010a3a3c289844b1936130c84887e08adb04a402a80870dca1b2a094c0550002193c0428003079e09bc747838907ae1aac3e7808707360d14130908d03aa077c37981290cfe125c9fa81b50ad215b4a8787f7058e2f9c5f547f792de43744c3456d8ad2000c1cd858b099a1fdc16385318a6215b23fbc47121ba24044cb8535134111c623889728f9b10ec2fe46ab8c2a0154042807f07ce000c355826504420a8c1eb83cf03421f343e847e389362f8a355c055010a021c000864f00060d14130908d1eba3a941eb81df1d1a0e2408e81af25121aac379c7470efa26fa355c67f092e111c29485250ada0b1c4c0456d97f243f45fd452580060e6c29282c70a63278429f8535180114962b685350a622402238c9770a7e23d2164ca1f180a2fba141d3352315015613682670446088411280010c9e197411c83e700061bcc265878123ba0dcc1fb87cf1e7212bc1418ab9197e0e4492286ab266a1b4c35687e30026007c2e6912100aa1614a294055830a051c0da855520c628c429282c91b123a2c02a80e30d3e11c46f042c985922e8a292c99d12a2266c4af813712cd0a0e3e783e7054607943c0864f0ebe14941e382831c91149636985248de7099c110826d00021bcc1bb473388a2115425491748de7089432792932a261854254854922ea1bcc3fb84508de7193c1f3862f10511b4e2f193348d97195c16386f28d571c7c1c883d489930f9c1378391004a1d7c09484c309921b3a331c4af08a913e61f385f321c5116e2a2845b0b5913d64c78499132d12de39984b088f71bf4a9943a788b21142194c1290a2618ec3f542eb824a450216ac7270ebd09ce1c7819907a5060609281b10a21013e27c84fb09ea40b2015c6cb0d8e172a000c0010dca00040c0804f031e0baca36802b1295013e000826d010a00ac39a404da57223f2000c18100560baca36800307f20dcc06e800104c20f9c15580cf03223bfc0ef942d010a353402683c522321ab413e86ab0b86171c74686cf2a1e04a2026c18100560baca36800307f20dcc06e800104c20f9c15580cf03223bfc2d480851a9a40ec0ef942d009a013c1e386ad04fa04a42e185c72a1e1b3a027c5a906e6037413082ab010a353400181df285a08e41ea83890252543c139404d830200ac175946d00060dcc06e922f000209841f382ab019e064477f903b03be070c02783c704fa170c2e3804d0d9d013e175837301ba48bc00082610556033c0e18181005608e477f903b03be013c139c47b0596199c95c89a5074e23a44808a83120d013e81d804d8a52111c857866728dd0006133822505d60dcc06e922f00060fdca36802b030208e41f384b72076) (ReplayFast.packedGroup 6 0x96406e84cb067721ac437886c84b3153c12c862d0002000c3ab83f112720f1c13c42598a9e0964000875707e224e437684a90ce61e041f080032482185436988cb00320cea20bc019082d09662a780010eae0fc449c80dd23ba1e0443890e703fe125c3108259114f02dca7590df1186229a438d33500021d5c1f8893910e2000c1fb80dd0a9e1e041f085bd11cf1f3ca7188cb03ca0cd43af487187e20de235cc19911e64b9426743f184da153c438878107e218b431780030d7203741e3871f000244643948f3907ee099c316862f0f020f843af802b22660b0c72482371ffe006400d933114990fc613686d311cd0ac6831851313020ac41f88b6291cf21c41b692f90002099c46cd179046d232e1c8827890e300043ab840c90df150c438486da9660b1ca4847578a9e1d5c869485f8a862fba3abc54f279a000492342cb859619fa376c78123ba0b2e82388d885670acc4b582b116890ace16582b3126d199e49a86668a9f0004115854f05960acc49d454f93120ac45ac43fb96ee0b2c1598948858b0fec16286ec84570004115854f0ddb5334585454f80020acc1628ac084570004115927d0dda00045c482b30a9e27ba39ecac105662c2a376cb5b056630fa365d23705960acc476469da8ee2cf230cc6190d391ae61b986e28d3b2cf491b812f14f1199e4b182b11681186616582b3295d16a6340814121e612da1fdc3fb074d12de00f80d8891b3aec4f24479a0aa08ba1fdcb0b05662b345318ac915062b3a1d3cabd05662b7216ac1fd03690b0e8998eee85834b9c1784285a13e110213ac72105a905a696c81d502d1091607f80f703c908ae000848c82d3538c2e18eee81af18b43bc862f0e3e0016015875e8003000406b8169000a08ac46b80dd0996002412280dd099626dc044803d007e169413a911915c224c43548cea84eb09d4160891684eb23ac16182c51205091606e800f0006032c1008083055609d4122885f0dfd091611683e704de0e3c71087568457000c00080d7048a05a41e283a70456194c815827c8457000c000816901ae09140ff83c5050a00141d3822b0efe462c00780090112004c02092450896390c1534009803200221d3c003000205a406b8005048a07fc1e282852076032c03e825b0efe529c145940905550a2e25d86de84b70de40c7825b0db62c32142c3e7012606649d79027226e170c30c80cb050a0aaa0e7c1cf051611e2122c00101ae003c0b4800500060e9c122877f231650241fd83d52946390c915873d09620224020844a87f70f9c138826f072200243af80891cc601042f24245874e09140028169000208aa1d3c245000a035c0b4800107ce032c10081091d4612bc2d28329058a2a9c51c812f17410ca64ee8a69025e2b52190d0991841091685980d683f33c1c77583091cad035e0b4800503f2235c06e84cb02d207e446b800102d2035c86680052076361c12e8329136d07e600281690002035c86681f9092e08ac3bf918b000640ec6c3825d11d609141e2913902c2169419086cb088614fc4938e8d096d0c86228906d054f48ac2584245800200140b4877f231640ec12e88eb122e0a9c3838ae10b5204bca5185a519d61cac28588cd04890a9e000800502d21dfc8c5903b04ba24c4365891711d6000c1cd8161132a09ce053892284570374265894b06f2063a0fcc16901ae433400280010cf640ec6c390af04ba0c8206bc169000632fc13980d70efe10141b781f922a9035e11582a702d2001406e84cb01ae00041158169000a037426589b704e6000c155827504b20ca647585430d950a9e1158093095a115213ac3f722ed08ae1f380010126032c0b4820104e627dc06e82ab045608b414280b9008a09d2142c0af016109d60b480bb0956000c1008273019627dc06e82ab22ee504c3bd822d04560f541c490a729ed09ce0018cbf02d2001400083e704e648ac13a828503aa034c15384cb048e0ca43bf833b874e1d7a194c289016e24c44db8003078a2b849d786a90b8e0bbc19d43218cce03a449642898ef6458a142c27304ea024c473816884eb09d4139c003197e02840b4800500020f9c1cd82a3054a41b426582730512004402288fd07f20fec3bd8259050a24c422786cb11d6245c24b8995058304bc5704289a0fe3fdc142427380060f9c000816905460804142809328ae09ca142c3c503324ebc0f285c327f509ce000918e82d30004002816923161df413982850582003c144800521a605a2160c37b06aa063a142c285000229cc190428584e605a4002918b0ef2000c06593e507ad09ce0018169000a462c3bc827301261df433d800127ea0b0486980b7034a0a146c8892a850b05a4002918b0efa00041f382a303ca056c14242c1800205a4002918b0efa0dec86982591255085691886fe814b1ddc8aa400580020f9c0018615014a1c9438f8215078e4db400c801f065241c49999425000a1d7c7ae88fd15620a6e36686fe842b000400180a50e4a1c7c0b4862f0c2a0f9c327875f005625041be8929240e250400084af125505a6000943081532df486040a580060004160863725f2029432787cf07ce07fc1e2928326da3d74a1d88f4814b000416086370c9e477425784970c2a18e42df85cd0f02000c97c862107ce0f541c483910ebe1ae434e82c312864554360890712b2)) (q (ReplayFast.packedGroup 6 0xaba2b8c77d237253ea174cbff186630842b88aa484a7094c6cb42af8fe60abc33184af21a6178c1f2840d020e46e43de89d102f201148f088b906860d043c08201085a07941748e509173434c2069269204a25e433f4663855e198a3f9c40d0fe61e044b047f3881a0dec7fe82af0002197406d8daf1f163b542ea802d117223047c0906d1e8510662e9936308311f3636485fc858f055416346a78d921f321b4c58f1646162a1b2c31317460d943f986a725f50d961b4836513f921b632794548a9f38247c58f7f047a480c7a142afa1a60abc36990d310da03f49039246855f21b403e80fd055e03d407d854f0eba0794488815b2196112a488c54f0c9e1034a2a840d1ffa000432e83791221153e436807d01fa03d401e90d3081a000432e91dd0cfe1d343bc92f90a9e3ff48a6837b12233d0c7c58ed5118e3dfa483c23d13cd21b604190d310da19cc455864f081a51543aa890706820d0c4f58e51024e427c96d490790da10343a4896110da192c47a486da1a64ab420684af237222ac8ee867f0ef24be403e808311ea0d0443691bc91eb10348a6837b11db08f45c048eba86e3792474ced91f5a0c1c7b748e787c6079246ac0e1024a144a465d4e92539231e01d85ef0482093245cc5d5005a22e2461ce2106f523061258a2085970e2416588349173095c9d248b5887a0092453c3d71f3d21c630e827885c322d4170429f95e22c24581829f158121be1488ff490db032c2a747fb8002323c68e8291199d1fce56f89e906c22cca1cec39d076e0f0c1d58bd88fdf162428b422984521b823d7c7790e590ffe738831d1f41039e07383fe8f2f0ec41de83bf15351d5e00092228e7b000437fcf7d1c120a3476a46e18c5a18bc72080048d9700044638ed71c160a447cf469d8e3e184431c46678c5e096230cc6c102b916963bc862f0859153e0f383d6826f28f450d8137141914961078353046e255c1ab4523827a124672893e4881b434c2069247010e05e4331448d8072394a238c5df2139103604393cc87f72e8c4ff8543173d0fc66108cfb17c90cd619a837682cb1b341bb416382c605946c543a7813650aa1c0c38905de171c9d7436b83fe4a0a19dc51f0ebd0b2e0fe83d2858f130c29442c59c420dd2159cccb0b1d0ac67108378855f52543de429b8a26418c5184289809e3ad2048c0430121096673186de839f099402e826526921d641b541bf8d8215420c7c0ad1d11054630e88ca829f047c904401d8c760792001d4130ef618da000c00102a200740a78003280a24e4a0484ca8007053c00e81510002000c94983f12899000e0018259000212440c783c7029e0dcc13288372589063e0a78259000212441b98b1b02a21b2c00e8003037e1a741ea8003031e0e241a48ab10ccd06fe12c814f0002124458d81ce829f00740a8800101ba053ca0284cb1271053e06e801d037e053c115c7790cf1053e0df8259010a00740a88001000612443658e0322320f1c34e8361029e0db414441bf81ba00740df84cb045506fe12c8085003a054400084910d96380c0df869d06c20a2690a800320fe024c14d41cf82a202da0dfc259000212440a88e0307f6021400e800306da199c34e81370d520acc1e2907f19d500760008003003a05440e781bf1271073e001801d0e4a0964000807f039e0a241b988d70dc2099435f82368513073c00e8151000251ec12dc62f0c5a398c47141cf80060074000822b037f0f1c8ef41678ba613dc7ef414f84b201b4000800307361b2c701869d0c32199c0a782b305b21e5c3f987ef0f5e1fec0b381bf0701007612c800102a2020431b81cf0efa0b2c33982590892125c97c81510002000c042807f0dba08dc00e826507ae0f3c1a28e6507c62f443af86c100060f3c1f183d724821854a71801f0fa205740f281a908be145c292825b058e0abc49f425b969611c20e7c6370c42054412c8001039e125c33a92f904b608ac87381ff051246f411e88a68513073c12d825925f2111c000807f04ca528411b425b8c6e073c33a800304560f841fb825b0002000c06e83790c2a239a12dc637039e19d4115800307ee000412c844902a2021403f836d01ba0f8400187cf2482185413c94e3003e232c1e281e502821d7c0ae8523056108ae0a88001067508562f785ed1ea5073e0a880010c6e03748ee833a82a309640008003010e01f411590d30922096c1f0820122320f1c10a89f7045e0a2407e80f9039e3a8c24683a70b4a04bc45c8150851308041f08001058a0004950421584b2021c11590d304b600042488201001e085414442c5915620d212dc22b04b2021c041807d0002124412d89f7045e0b140e7873c858b0004206425b84b20004248822b010e000c2a78757092e1bfca098747058a40ec1e288c104b51bfe12c800f28961bfa3abc259000212442a789eb018e0374043800f0f8208ac03e90af265a073c8d9454f84b200042488083081b000c45d80ad05370f1413b422b853627e4115429b84b2021c00180dd081a1c943ab854f01ba000c2068259010e1c943ab871f07c21d7c100829b051121ae47980b88eaf0004a2c89d30cfd10362068757166a18da3abc259010e000446a440d81ba103431b854f895e4772206c259010e0df21f8c373081909661f8854f0efa0964376d4090cf10fc600087570a9e) (q (ReplayFast.packedGroup 6 0x23dc51c849f146d276e5d0894f093e2e7a263c917098d275622580092056017c3f985510d8611644e292408fe70fec96d8b81041610d477287f31dbd274e1be8ff91f0a3e2ca378b810bfe224a49ec447127900161f28004939b505c3f549c7838a2bbc55b858e938b2a5492649bf8b0e06ea4ddd1391575264601d899092af010402e8957011126ae62a89ab06c646ca4dac9b514a2296a4dac535136926e64c38c17093a30e24d2ce790a023f124cdd23b133648ec4ac897712ba45242da89a492c73f547408ee712c63d3a4dbc661134f506c77349a592b2257401c895912ee25744ca9113230e1a1c3148f78934739444f544ed9efe39bc2768f86869b0d349ca49a19842260424f8c22926724cc27b84f31f4d26766328c0709f63f4a4bec97d1f51266e7728fa91fae3ddc34390b6924b51e47c586d51f1d1d2e492874b124a3b1458840319c1a00c473949979c323b941468f9c932300d46f242d19616248c24f8b08856f0adc1688b588fe7224c47887f30bfe306424d8c38931f2a9c54e8499154925f67a382411db1225e44b8ed2905b16ec41649579156457c96d48c7802a45423f9c9890bfe262a166c44529410026073902b00120b343c084cb231620e23cac4db118d0b3600482cd0a9f1df437642e1864242646158535146d0b361be800905173fe490a40279cfe3b941828f768013153c33986750c42039c22484472056197492092ad0012022400a8027007e1e5436886e5131e0a2c1ba9209059a0e6c000923b05c226444ab42e1a4761fcc7eb8fa91eee39fc1708e188fe71fcc4ca8f471db2258c73947f38b6a17bc3f947958a9e039c815936d0ce64904004897d255a19d422394a1170208f447e8795229926562e99363083d264e5cd8b9f0a7227fa4c8ce5d1d1617b420c428b8efa0174145498f91ae1cda4bec3790a9e25ee22394a092f30dbc52b497799d641724b8c3b71e5119be24c866e926f07cc49b496d8002419a4b5c5f720f5053e0f0814e82d30a8c0b448978072225a033c58500cd1a5600093b08533000414c429580020a5214bc001052d0e3634a838c92d31dec8be49678aa614142de846f003e16fc26b4939810a01fc01243f380020fca157c20f055d06461f08190926f191454341c78772071a232c3c908c90b4e169947c919f12a4574454f81ce40ac9f980e72056153c8ee864f1071153e16e837d0a9d21b6436849b16a6306a436c8f70a86262a3f1c96f0fc62faa2a7d1b901ce40ac2a7804107d6022402d805d047a233a2a7c54f23ba21b411e83eb1701153e073865d126e193c4368939047a153c57889dd06b62b5249bc67b01ce40ac32e867f0ef21df497c844b00be3fe449b823525b6429c99d873c92c717bc85d483d863a20f473f40a38cfe028c96d4961862e0c6474b40d981b207924aeced91f560a4470649598002394c74082911bb113c601e931901110a26278828889c73084609849b1301013e02784e292af39cc76c83051edd0a2627b82889297144c28b858509b125267d68ed9063a39ca1a6d0c906990d661ac8a2717220d7c57d435992920d6c1ac89e2929328141b18ada867f388419f49438b22163c2ab8512826f04dc51d405580aa250c50283471421250e1a7835b16fd233e4f383a1076614ac21e88ce8b8317040f24941824607921a6ca1f069a283249bc9010a9d04860f281210b9124d66978266926318ec29541f583ea287a496c7790dd924ae2b48aa302f613142ba85771555167e31787791c9239042cf492989d61de4317862d0dc50d9e1b394e684531de4107835304511bce379875e924f1df454c491782562dd2084c3e50212079c43548f593ea0bb2465d11906ed231673193aa90ff193c62b438d871a0bba119d055046520f61208e6a8fc302b405780248f5f0e348ab476da3ba0f5a2fed04b1efa425c738457187ae47141e744af8aaa162a252c159031d10de1eb8f7c85af10dc16b44759ae64eac3a786bf1c921eba206c6f90ebd0d96022887e82fb0f940be4351805617f21a0c20f04620abe1a99132853f35e46cf8c8683af1da438991db24ad039e07384af13a20a7c86982af03ae1ef48f0862f0ef219fc216864d08aa485c229876d14550abe073829f055e47f4869840d000212bc9ee87bd0c2a491c9d78d7b22d24fe40bc8399089e43e41a0825306a10d0676b8f911efa0d947d040e7853e03f407d82af21a6491c0739168853f4f3414f84af27ae0abc8fe90d3081a481c2d293dd23be0e6417383410ae20d5439e434185ce0dd214fc4af21a6185431c85e30896434c97c82af095e46e49ee93d71156020c03e829f255a47f420682dd11ea0d046cf80cb03ce0e741cc826f1c990d062068340853f0abc00084af21a611d431787790c2a47f420691970cfe10b48ef864d291a391ca0182e715c6277414f8571118911d615780011dae382c01990d30c2a18e497c85cd0bc63e44705865d01b612bc8dc8f971156232c94e881d102a1e7c41e84a508e6207c7ca808d08ea02ac7c981850fc2283c2d18f9a904300d4410841a92230eac53e439f873e0edc54448b9815a02bc45c48c789aa418a45cc3e51c4200940f28123068517060bf85c08fe739ac7a391491ea11c6e4638ee887171c6c36f41e38716078a331c5170a2606742ab858e82bf44dc0af42af93f2) (ReplayFast.packedGroup 6 0x3fe437f435f8246047c47382ee85733fe4683404b801e1124025405b92563b54737831d1f1d012e02583790a26249486784c7174501662ab84d880970f940078009020203e42898125010601f40124009801e231c224804b07c2002401f916726e2439404481ff00b60164725914b032a065c89a84030e8e1dfc1bc8343040f431c28641c186f224945d18b1d06be0ada004c00f0892002415c804b118e0f8410381c10da21dfca049209133507061f082070efe0702103c379124a2e8c26385fd07120bb2004c2b900960f8400784470892231c004923b09aa1dfc36f81c10d7a1b045cc85170a26081c26c44d586f24b6c4928ba30252131a209c4c71bf50ae600784472462012c145c8d725b5012e025828b118e439401f808900b2016c8b389f88517012c14582b90dc910361c486ca8573003c224804b088e0a2c1ba92310da2278c91d832113d21b2a145c37d0515012e0259331001e11242238473081a1b940078449088e11cc15c840d86fa3fe47bf8f8b1f022644607841d25a20ad62f684131025012e0258621001e111c24b800909622aec5788b0b13ba2b54560855d0c8a0d6c44d404b8012012c11e818786fa243c1ba404b801e111c00484b115764a6c8de8b150b76170c94a8041918a4b6a007c00f1e7601040c3800902f90106480804113aa012c4f580c709aa0ad2171c5dd006a1abc8c293c8809724040258ff905a30d1437242b9944e0dd2025c00f1f0a003c7e08edf06fa0dd43688fa527b2206440a88910f1630447a5832b1ee63e942f08fc520860c1c95440419e76003e000800f088a012c02082d1057213543e0944d1ff10ae61688041030e0ae400489aa85a3003c025818700124dac0bec61320b501060078041088a012c004808900ba016411e8a110e965134249400f9202012c372800f2152112a007c2e3001e012ca53817d0895003e02586e5001e0b4406688ab0ce24b6a168c81f030d003e00482e3001e012c37289d2856f3b5473783051ed50ad69988186843f1dec20642078b0618da007c00f249a0ad20e0d4092412131a025c18700960ae4025820703820dbc00482e3138a0ada0e0c2e3040e50240e08445043d0706171902b030e0024225805f086a022401f81c085730f8445593d70402168440f42b785a20adc4c482b91275081e000820689ab03344f5446b8b7a11b2171c009059b255c4dc420780960de40be82cd089505f602f82072236367c0be420780121fca025c04b040e0df210fc493008246a2103c00913ba0b4445591b31612052429c8b06838313544d789ec80970004103804b030e0df410f8375088a1b0c0e0421f8c0e0104222902b118e4dc404490e50a1601643b1846b2812124a025c34506fa0dd4103804b088a1b0c0c381c1801250249d587c103820b8a025c445246201043618323030e0024044804b00ba0164368940927561b7c24981c10ec21dbc31889a7136e20f42e794731db63af450c855d07ea17b444088050f0e41e4878888323d6087a475ce751f720c6c7c94031806200e401a8dd8840f0dd41be897f1156020c225805f0d860f940c38009144e25f42fd90f91b3e032c0f388eb140e081a475c6d111d525f65e5834312fa027c012497d85ca4b82475c1f12476278c19588eb12fa106c40a878b14322e844db903a944f1b0c004855092ff112c02f8009011200fc4bf4a198c6226dc41e86010bde3af24f1c99b122e25624d1c20b1ca525fe1be83750d8615444f6495792fe262424d8c189257425c72983131d0523e618e8eda91db2e5c5d08499173d204618d8ee88edf52645d3881089ab26844ed87a509aa131a318c9e31dc90b2ea04827f814a0dd20c3c00111f222ac476921d0ede446c100877f0806061c1e38834830f23b4165844511f21dbc88d88d72536010490e820113d6031c3bf84030c6222ac03b800904fe20d44d183c52076061c50a88eb134e0a44086892b1bed1dbe165844511da255c31888f90ede002450c4a21a2aa23f250ccf3b13564854143837492af18c447c88ed059611143b782e39156002479d86cb135615c41e7921500b2031c065838906ea4cb41714631859623b400485e30c2a231431842cb9202112c00488f911da255c02f8a19144e28849d582ca94431dfc36f42cb859650243ed42cb944250244558a19068648747f082cb0d950ffe1ff8ed6944f017c47688f9001228642a84a2186ea0d3411e91b31f0928663aa87db08b1284e76e8f71060e3eea4abc44b11da23e4004906d1b3e032c45586c313ee243c4ab4a07823a43924abc6cb275615c2487c6c30aa123b600088ed142223b416689569207046c6c748ed91f24f5c90e80091206243c4768201226e05f2476c37d11d905f696d8b81047a0df41bc8201010605f2487cd9f0895240e88d909106fa3fe47c28f8b236632a42ff946e91f30004487471792061c5c47c45358a6a2ed24bcc77f0d8625e2159c2b30a25243e4ea844500820224004890f140e284a50ad27f1611284e79d903b05a2276c1058ee71db641a476e4a11859a2e041bc823c940f2754004824e907b090441e8f5093fb245c5cc49f98d964f140d0914a93eb39e418e8fc493ab2754004844b00be022401f89eda4761b2c79d895913b6268448b89e9a386144a4f2d15506e90d7e1af8a3093c739fc18e8fd693c3)))) (q (q (ReplayFast.packedGroup 6 0x2fc2358c5130a421ac215dcaff05762b3241ec64f1d49208626085128e2b2e8c88587148f7f2e8c29e854114091e5e54f80a7130108ce15782328edf288c713476ba0c228323b0c0a71c150a263f982f08383412c0e082891f411c568828ba28be317c422846b781ce02da358c5130a2e147c507468da276364a2f9c75f0be61b3a313cdbf1b260a446c04623a8022fb2304c8190daa267a2f8c4ab22e916c607090408ae71adc2d886b08acf000449244ff83e63d82278c3191fd510c6129843089db17bc6b344e589562daa218c6e51701071e000919d100e22841dc81c70b46499220bc57313510ff684f906d0a4e14a42fc93fa87770004314866a862f0bf476942b98196538a15bc4e51df50a261898ed683cf1fcc17941c1a0963df20cccb0f161505fe1cc826f23ed057e7b083f50ed631aa027c289009d053e18c8b70826b27cc7874133807e068c0cb915c824304d409989c2822b1e5c07dcb8d14fe0eec5d240b989ee138480340b1949e3bb2044c1a9033a079202cc51700b2144a03ec17f0acd002600081c1001202e490b844509e202c40cc80fb0efe100c03e83e103ce02244bc80f501fa039c368803d28720794a0486df029e1b04263815f022a258a05cc089016206644bc877f07c2002427880fb007a0484a6980b88243002427880fb016206643bf8403007a50e403e83e103ce02244bc80f503621444a6981208383002427880fd0162066407d877f080601f41f081e7011203d401e943903ca07043bf8979281248ec0a7823d898e2e620e0c44b0efe502436f81c1097a116208ac7f3024a1e144ba81150096189c3118ee51e9a3ed47e48f77040a435c2f8868d0f7d079e07a80fb10ed06660cc86e50161066605884f1001203d407d807d011200f41ba86c3117222ea05cc0b9082e21aa08ac9df0ede012a084c1a503320792044c0b1001200f402e808901f604243bf8405080632fc721410981621b94004803d00ba022407e80f501f604241ba40b1801202c4222844909e203ec07a811503ce0adc87381ed0e92124c0738001047a18dc8d98fc3161e1c5215bc83d06f1079e000811507c2002427880fb00fa079c8738747056e4a6c410805b124a2e8a15bc00901ea03ec01e8093004a1fcc19f41e7822a0f8400484f101ea03ec03e80b1089200f41bc81e706620c5a08ac001001213c407a80b1089211141be811501ce08f415b83551f163e147c08f4307fa0ae47c643fd8cc24c34a3888810a324dfa15cca25091e46ca15bd231120d04561be82b9001213c407a80fb00fa039c0588449007a0ff41aa929b229a3e2c76a89c51042024c2e185e70baa0094127827d21d204943f98f8d06fe3e0c7c38f6b056e04521fec00909e203d4058844900fa00f41be82b90c110c5e1f2886a816313c4441807d062e0de400490b307fa0f8407a80fb007a02b41e280b127890c5e278800901fa24047fc800909e2220c1bc8f8b1a0e03d407d807d01ce00f476a84ff1efa10c475183171cdd10c67bf803b1a0e061473287e103ca043c08b81250fe639bc2768f6d086113fe004803d117600247fc84f101fa220c1bc8f851efe3e2c68380f501f601f4073803d015a06c40d58f891cde13fca3786611f1a18dc77c80b100b61d82455c2f32a62455a408c8111ca5220e00483e5007a13c407e807d01ea18260f388ba862f0c5c5d18ed51efe2a142ff860890ef03843f08ea2907b13c403e800901fa00f407a83e503ce2df4278807d001200f41f280fb004a525c479482181ea03ec1f38e4e8fe7047c4a0476f936e45ba3b1c521089504261988108816302c42e1827c8e2b45bc38a4761847a44ec76a44f189e200223a5cfa522763b7a37fc0e1028d078e36186de811714e45b0404b936a2922004c0010011003e4aa88ef0a72254a004c04b0dca1d2c004801f00261bfc0a384db21ca012c815800f088e036c224808b25b64e7c1788925174606140f1474b801e111c918804b0dca4b6a37fc04b0b932494372805b1745012e004902b018e003c0808019088e012c3a5801f00264a9c8728e6503ca0cb491880db0892007c009814709b60614045899303c73d7c41088e88097012c1f080092056003c0808449003e48ec0f183790efe1b7c35e86c10b9221dc26c85130641078e00780090892012c1f0902b088e48c44fb86ff03c643ea37fc32d0825078e08088772206104a025c00f00120dd400c84492476111c918902b0202031c00981e30096145c190404b86fa0dd436193ab07ca250c02541e386ea0f94732804b83ca0cb426389928013012c01f800f0012040407c807d0dfe1d841a683e103c51d86007800901f20404025807d0dfe1d2c01f8d0703c51d2e1bc837507c21dfc2018ea329a6246237fc009001e01f4025803f020203e41f281e381c20092025c00f0892012a041d3c70b8e34b2025c74b0106012c368800f0012040407c807d088e50245fb86e50dfe0dd41f0877f08061d7c35e86c103c6278a37fd23b0dfd1d2e91d80830096003c004807d088e50245fb86e50dfe0dd41f0877f14423f8492046ffa4620c82357d1b7218d17f673a88f91f71178628985171936154c9ae4557a54e0922041c04b001e002407c8101010601f40e0c5130dca4a9c09280248097003c224800f088e012c91d87eb246204a40e044d586fa) (ReplayFast.packedGroup 6 0x15ae2f1919f12f113561b6946d05ee4dcc009924085e7048c129863705e643b4872801f023212168a1936c85e7093c129812305e60ddc22a84b1162a4b6a179c2f721da09b215bcee91f420a3470e42b588aa11442588485086a17ca13dc0b10a26145c24189030b062c5426c421f9b220e8209aca571ea1048e1fd812301620adc1bc832f065a0cac09a91090012252a091c3fb05e613541f08253016e20b4838863701620adc1b682f105de433c00a801f024625a48bf93330c2a09ec2e6858d17aa32cc40f8bcb043e11cc13086cf1afa146421a8001129218c43d288eb056a107a26ac0b1056e0db486793330bc6144a09ac4b102690e7e1cf891117090bce1fd825301620adc8268377056e02c419690710406135441d82f289ab0f941ca82e503ca025c49c8266866f15ac5cc42538c6e094c88c8009061f0df4218425384a618dc18787e91d0d0c3e98d907105e2491c39a80851331094e31b911904a60c2e5c184d484a7094c18783fb0c6e1fa446f905922320bdc1bb83430442477a129c30f20a218dc88c830b066e2e0c004837d0382094c4854337a0e2419408d92cf0c6e238419b8013007e0c9219bc6bb066e0fea35dcf03013e39345e54337866e12c449e8495133209b45958266866f1f5416689e3044e51ec6498ea4861f18dc88c830b0e0e41c49af81970346161c0e685890cb60c3c19b87e926d90cde838811b20ca4bd4725832593324902187cb8306fa3fe40e08f7f1f0e3e3c1928e08861718dc18588cb061d0c6e3df8908861f0c2c31b840114121cf2185c63706160c3c88c837c861f18dc0dd8589137e0c3c110922b000212c41669222861f41c4920801f09ae137a185c63708020adc53a82b717460994110830a861b0cdc132430b923a249215bc2b706160c3435d8e58861b0c3c1868e68856f0adc4b08f070636395a113c22714de0c3c1898f0e94f3112c22a805f22c9055e0ab8b6c94eb242c278c00904a5089e53784f11e01055e36c86db206901ae03f822702ae01aa188d0a71bf50c2e188830b06263a8219dc507067529ce3f982ec94e311241334a6d979a149a2e0c5c11b4d10ee21d85268a9b15344c24a679d3a3c4c18e901c94c70c746c94a61a0ae3ef21e8cbc107a104d6166813480c341b455d8060934b26947df4a5d871a22c41614a5b82c2360252bce6b063a3af252ac4c7098237ea528c443246113be7e38e7d09de3f4a527d0811c31293677283071eed29267ce86d51f41290e1d79294945b324c2e28cac92c706840ca91368ffb258c3fe8f250ba23c82514c4c713b5289e2e993208927034424949cf825e2ab44e74a2387c60bb24dbc2db091a107a32bcea514c226da25bc20321ca12dc340448f91523ba220ac0d1082a123a2aed48f0aba195a50cd3170829284627b869a940b021c0044a0384c200223c1c3f90f0527e64a4906511d1150628689eb09b110760cf841c893b14f42a0849c817302e427b84e106323c724f9c933284e48ea4f6c52b0fd527ae52e851693d300141bb455d8aba226a4f1cf971f8a0c6476f48f5932224da2b1c5631e7e4ca46d142a9a5d21ab415488f493ab463c6c849d387c20db47778266923f2b6c56b891f15be3fa42ba8aec938b443c777493586da24d24a5cd9113cd235646a894a93730f8410f858311bd0cee347833a936f438c15549b584ba09446cd4829a6562aea248c5c522064492181d10f09224fa2152c225054a20a217fcbd705fe3b4c1818ee8935f099c1b88d2e93573b647d482571b6526a619592e8934f43044cfd225022e0464122499b9a5e113a276cf9d1b623e442768f449333088413341b383b607540d949939b22277a1aec26706e20d724c4c455090e11424bfc26706f925f62c7893e892304f409f849092e7367c228495f9b3a250676f8fc104ae36e249fcee31f9e095c6dd47178cb6051c710811b0685170649f82ff0606170475f824b1de901866cf822f18ae018424a44dda0da25148ba449d8e2e290424e8a5a81ab13743af40d181a20352470c74911c1237e3a388de8f9b4b4c4e5443f887e1f3249fcda705fe250249bd3c90bba492a349c53f1405196e0098cf689bb0abc32d43278e3a1a4c193433b839a155419d84dc91f723ec4b9899912be24dc49f49799c821cba4bacb9116fe2cec5028937176d258e3fe85df0baa40c217fc2ff0632370c12b8fe689bb1a3c8a242bf857e13724abc643189515ae5ce856b173d254e3a3895292ab0dec26fd09f0fd5137626e902d09be40da2b0c1770ac1254e3a787550de5250e58a84b09283368c79f824b1da117066d183031b2914d617795310d59120e28990cf01610d7e1af82f0829f184c24185c0826b053c09a42138426012c0078535093e28120a7c14f1e660c6c72f43df97d62d5c4c383df182d24ee04485909257067c1314905834e066c267461d84620abc37d820f06a608c41178479055e006400d91fe872f09cc70b42f58c3a0e5c48282f4923306bc573490f873e2f3c547490780324db2250c90119f61282480c987014e2a9247cc06303ca025c012435586aa341a30dc0970c3523be08d9156894312844b7427384e629a23b5c76b13fd239e37d83cc8b6748648c4441d827a064c0318024849b10742d9824c91731ca428b488384d610c243bca3720e633ea435c3bf0762)) (q (ReplayFast.packedGroup 6 0x68e19b8197971e33ec5d7406b920605fa015c005085601ac228802b032e4eac36082e0832f4eac46f86c11ae6150413390f70f9e4692015c06b085600149d586c10d7e4a94228837100560a240a281a304ce26bc0cb917921c62122144c001247600ac215806b02a74eac36083208057000421587290ad201ac00292a51ae60dcc1b88707092e00ac11c834509b6162425880b704062624144815309423d7a0a9c4f9056e0e94466899680d7147c035802b068a054c1bb82a7162a12720a9c42b005600141b683e102461c7c39281528a3f01ac3f5419da09a131a035c19d0056048c1bb83e5085600ac00284b100d62c544de826706660eba153c02b28f600141bb8221054d0676015842b043e44644b4819d0a2d12be89792fc893b188424e446f8daa2932184cdd91c3a0c24703442b805618da1efc91508dd00ae002802b0efa534c159402b800a00ac142c62d0c5e1154339826708a21de454984510e6635dc379417f944648220b2ce7d1eea0c247e940d38556034c0bf402b800a00ac22a84510cea19cc0b28267056635dc1bb83230d9a427c4cc832b0ebe12bc14283278cb64902142c001113a131c29b427b94ce2e620b2c00508aa19cc33a8451005609ec13382b31aee05943af427b89b60014228842b08aa12a424b802b04720d1413382b3041e0a142868697097e0ddc4cc800104f639b416483b110ee0f7c2a1880f183647445ad427b9eca09ea142c00508a2099c03482b30ea61d3c26d8455095200ac11c8377209a0c8c84f815b1332141c5078905030a35f400084c7064e0a1213dc27b1f4d13e63468db2889f02dc021892a86770c9c76c8e731d723dba193d13b112e3ba213dd13b1dc500ae0028001089e19cc45684510f023ce49c9836d07c2197411c82b3103e0c9c015850d0a3e12fc079875f0e0a41ac61b8fcf1fa636ec34f8fa680571e041f0827b00561d3c19d432787c2155428b851320d6147c193875e889f1f54227433b880647bc0e887fe84f70f8401585072a5e100a129c67318063922002c33b0012094c002866327561b044ef80050cc64eac35f877703c651146c84253800a198c9d5877703c60dd43608bf704a61cbc28b89eb079643944ea8a1484a7001433193ab0d8235cc2c4858304a6231c8728aae84a7198c2c484f9000a1ddc0f184b1216a4eac35f94450d8235cc12989d51299094e13d906504a5199683892ce8cc718dc27cc0050efa13e400484a90ce600142a4877d25f211445fb873308820e5c32bc019248113e6316866689bb1a1449b448f843e145a1cbc4f905550cee004845482ff05fc7ae42b5a19619fa002c009000a1152142c78f1f59087e3948122800b00141be4153a0e20ad2015c1af06760f542c7881f108100160028153005644641e3819d99924db2015c02b0c6d054e002802b216a002428b84510fa61faa015c00506f200241fc83f707c212a4339845101ae4be40158153043e41ac0ca80630882056ca6b81e51d1a067210fd2f902a64ea400483d521e633240a2844113b2487c1cb8c3711d5054e0d7833b21e60a12015c00908a219cc254800506f20fe41fb939325f200ac0a9821e8743131c18d421f8012067624783a082a74be49c983f907ee0f84a068591264e41ac031815329ae1102015c3e10cc6018c22086cd0d62487c079875f20d61c12002c123001211448f681d323de19cc33a84a907c20de4002814521e60674316862f0dc226e401584dd128a1994248850c833b002405b92f908821b3406f8a0f186e23ac0ce400586f2002422891ed03a619cc33a821f0c5a18bc37080050bf6458494088bf1b221e54582421fa3de02dc004804906f2114433992f91216164410f865721f2123c3d2421f8012367c10f490b801211448f786b10e66252a2aac6b10a2e1554289478f9ce63dbc3c78ed8912f44ec44b8e52891f242c000820b091d242e29b88eb800224fa1cbd1b7033b30dc000839682a70f547ae819d035e50ec82a93890092022411a84bb1a9a1d7c193815281ab03cc06a48cb80560dda0ebc6a903ad20ee15782368be73e945138fc085671ccc1334227856616420abc157044e2e8a2aac58f0aaa17ca3fdcb8d21ba2e7a3f4d0cb23b91e9605887a48fab477432789348f5f196c5bc89308f4b247c5d14537973e2e642ba8ba48937126c29b8c1480eb1e6c00580748e8700044ae46e187ca1b8235dd1e1209d07760ee86ba8d934b0450c455d8e8a157221dc6c9087519561e291e8887f195421f43278c220c9a312c3c70c491cf695687fa82d3076c0b4473188121d0a370c7790dc11aee0e891308b4b0254398455d8ea21eba27ac5a50cf5075e1da81d6893b13d4628849d09a913d6a47855d0c861aec7fd8a450a7a290226acc4709aa13d21d2c3a51db11aee51f8c450a8631222e0c99b04cd16363218b5e8ad70aac7ae81db2285135624f8c5a856f000415b43a59f220a34706430b8e8e460a17fc3b1074a0efc5ec42f3827e04f401242738c2a391c8ef41d983b214a2129c0b70b8229a413983bd1c3d048e31b882d02460c2c3bd856b05e6094c8cc84d506f211542588b151bf600044f38d9106560bfa26ac6372a560c2e1798253016e0c2a179c3fb0246094c838863705e61dec26a906515de163441d90e48b1b18dc41681230ad6114422a90a90961) (q (ReplayFast.packedGroup 6 0x4602138c26701a610344d440d393f6099c24b8345083610ac06593e50ae20f341c8827116de0a942b485e5084600044bb8959098e13ec069442b88360dc4133800113f6131c1cd8497068a05440b4857116de15a43fd441b84ce00040ce8ba320761b544bb43ef8d824eaa1e8c517050218ec46a420797a6081a1d2cc0909890e5e25594f6872b28745db436581ce12ac19bc451105a1102178cb9f0a6e46ac5c642c78e921d4439642b3871229ca141d23b06ca2672121d4e3048620d2129cd7925021102007c00f1355093604684608423394429982e52541081e7cc8f9b1f224cdc7ca41b3a72214cc2e3835e813b0274236409b81360e542b681e683070e54539414f974a0a0c5cf41358ade25b207dcdc51f1a40041288f0481b317449c140b9a51244e413e87010abd02661f0910f219a11e2018c0d9000a02643bc8031268a1cb43958507035e00142a780b906ee080c8798f3907ca427c8c586790b5202144de40d9800a026431283e10ef223240189119199243cc9a2872d07ee06cc481923311de060c196864d0c9e036204cc005026a02e433d803101f64c4c481814f0a9e4a341bb832d07ae06540d781a103ca14341038939288e02648fd4207800a03ec09a854f017241341334135806203ec481814f000a153c103878126261574872813506f20cbc3af86490c9e50a2103c1af078a081a07dc0050cf600c40a781b3095208444f5850d000a153c1bb824d07ae04fc0ca81a112f64a341f2845101f6148447c424d800a06cc2a7837d268a00c40a784a90422143425f824d103e46b2126c50d140e0aca108c507035e207c1e841b3800a153c01884cb0366143496d84c10bca282a0d9c5070bca396a0a7c031055a001436541358f020db426583f7231622c432589d281731cdc1be4031800a19ec002854f0a2e053c2c480b70ef2232438385690a2604d424b865d09b60d141bb837d07ca08e494680010cf21bdc05c80310c9620842e584a10b9a386c706824d1c31053e2898517026a136c0a7858f0366413c002854f09520ddc1be83e5251a02e40ad9447133224120d9c517029e163c002854f0a2604d425484db06ee0df494680b902b648c4a23843d0422325468591c3036508461bb83e50b1e08443c9808884230df411c800107f60b240ce83b1149213b205cc239064612a432e80fb088e09846fd80010171053e002814e83af2c5c93a84d8826b00143c0854f25b6208409a41bfa9ae0de20a7c54f0a2612fc96d41358bca1a82015c9650056251a07dc45122061ccc24894f880570844497400f936a3732002c04b001e06fc000804b001e0014015808504c208e409180fb13e60d4409a8447086a13540a740fb800a00ac0258001001e098426d80fb089610d4166814f84723f047a58fc50bde1b542f940fb8056012c091800f088e42d491882c70a2e0ddc75b90e48097001411c802b04c203ec00081d7001e46e404287af220e46e432e88e32476053c4a4804b1112206c4db415d8c961a9a0a7c7fd0a320cdc10e815d029e10d436a925108b5053e10e82531f46053c7a341d7800a00ac130800f000203ec22584350472197426d833705e2188416e8377279e487c27a835110da1f8c88a8c33146e30f437781d686a32e8c10e86d502b90bc6002802b010a003c07d91b9067608e4130865d0002136c19b844b086a0db41b98351222a0bc41fd435189ea4464872882085e34e4c4fc82f108de3f5c38d8f508677007c2618930866f3f047a58fa51dbe17bc607931505b503ee007802b088e152407d8a5e84a7303c89d8edb029e3af210ecee522763ea20aecfad22763ba20a7d381260903ee000800f0056111c33a8673000a152404280fb063604d609484c70cb62de47d84129a46204a207dc0050056003c9188261058e01ac1fd84c721ca41ac7ae400f85c2003c002802b00fe098411c80fb25b60dc41b98d730eee4eaca51844b09ea1d5422c839700d651ec26d8135098e09cc394850d0a82070c50384671bbd04d64ed874a81f7003c002802b00fe4b6c225863701db1df415a40b98ffa252409a804b1102222483c881b043a0b6c76d404b826a508c318400f8056001407d8bf70472098403f8085001e0dc41b9814f088e35cc12987770da201b431080b9073642d40ae804b057e2de4027404b8ffa125c1a28bfd13f214c402583ef26ae1904406880b0f4622543358605111212c440d922b083603b447d415d800224cc9ce8a008173125c31083450e5e15a4258922b28f60574298804b07620fbc67d8bd71f42191486780b916c505764ba869301a5053e2238d7304a61ddc9d587550eb201ac19b90b50a1a145c4f58541140e05746ef81a1029e12c219bc56b04e503ee3f5802b01f6003c2238123091e087c2868a07079212c44dd91de81f7003c0158447000a0984339832101f60dda190c62f0c5a0d4437040fb8ce619d41b6806b15de3d72007c637001e0b82069c001032d003e25486730cea001496d837306e200ac042807f04c208e495287fd17ee01ac00783d70c2a03ec06982ff8002131a07dc7d11d1a538a069c18509b6000419d400f8ffa034c0078483096e39941cc82ff00022f5a007c0d309b6000400780fb067612dc73283991eb903ee0c280a7016e03ec70542a79b16298c6e0402b80561152144c4c70675) (ReplayFast.packedGroup 6 0x168486680470026004406d8835265a36440f880010e8610340a2837909b6094c2578e6d03650cde1f0803f069d08ce01f83e1069e0cdc073813f06f218dc0a28013007e010c86683e1221e08044fd85a1008e005407391170ef60f1c38f90b5115608cc6bc83430d8e4cc48d28540866f039c023803f00860f84887820113f61684008877f29a60cda09fc03f027e0d5e1f0834fa4fa034a09fc043027e00fc10083e1069e1dfc83581e8869f43341bc834f078a535c3f5434fa232039c31b86ca80af04f409f820107c2394408181dd015a015a199cefd10de38920fac1f521562faa0fac1fb03e90c965f58a3706b62e7a161c34f06b62dea159ca05237d0a6e3af832f0d590a0e339859e832306446de42439eee36b412b8ed2847b10fc2cf421d9ca639fc12b8d8a84230ccc11841e993f6040c065883483cb032476541bda45619640f4419182c239fa06ac0d50422041a06ac0bb01a603540738283032207f48d08371105a08720c8c0d30176332406a80e703220a0c1b8907120ca039c31b910f0909064607380bb01a603541b8814d032220b40fe8242832302ec06a80d301ce08f431b872529a643cc1b2414d8356269a06ac0d3032203549fc814c8323035422a80d5020e02ec023938681ab034c06a8191037a07f40f241bd837a064406a80d30176181c5fb823b0536142c8cf931d0cb612ac235429b83fa443c0dc427b835e088e5fb8b6e837b035406981bd03fa06440f2d1a106b906f606a80bb03fa06448d08047037a466c0a385bd29c6453a0dec0470a45064606a81fd0176010c07b827a81ab02ec06a89a70d95035605d80d3028a43cc93e83d7079a1ddc37d94d30e56142c9d586bf072d034e10881070422039c069882d01aa08041b6822281ab034c073863704220ddc0c881bd03fa2664073910f13f6099c0dc85a106661c8c38e80d4837b02ec66480d3064a0dda0c8c37701a6039c31b871f0e4a266414d826681a722b406982110d95034e10889fb221e02ec0698fe305864f92069c26704220e6c24b80bb04720d1466481e50e0e49140c881bd06da0cac00080d311d225dc0b3c167207506f61bb81690379064666482672186142c573819105660dda0f2c267042227ec88783d704020db40b481e48587031c17942b394a24b6a152c75f06660d5a121d1a10439084615282110176010c054809103fa02b44e893f902161aec9138242854b02ec141c04301ee03fc4d3827b83ba03843f0905504cd084618f80ba81a71fec2b48b6f07f502ee06980bb020d067636a8c4e8177034c13d80bb015e07f411c80e704ce1ef44e893f9021644642d08e51021e08446338589029a0004133819d063508460c281b1079226a400084c711da3f144d28e7908e23b7a05dc27b01a6099c9fc82830176034c13d81fd02164fe43de80af042102ee069827b27f202ec0a6c9af08a502ee13d80d327f202ec0a6836d0b810536073827b04ce034c0fe89d127f20a9205dc27b015e099c06981fd02161ef482a93f913a2039c31b82b306da0fe405d83c506ae05348918e0523350ace07382a586ee0ccc3c1815081771ef410080bb13a50a0e697845284f7034c141845482a3054410d875e81a7034c91f82b28447433410e40d3844602c4159837117460a9406980e704ce26641998001058618dc073871d0e4609ea161d2f70a2e2392159c26704460a9406980e70c6e445c1bb84ab0aa21b049b442a581a608f6073824e8447034c0738267047a18dc392871f04460a6e199827b89560352111c0d301ce099c11e8657044508f611e910f01964f9486680d301ce185482d90b5092e0d1431b84ab0a2e207c8d282e900024bdc1f8423d81a6039c30a905b1332032c85a80ff20e20d7c28b822780024bdc11e4223906608dc2fc8a42843b2714133409b865a026a0d1cd7902b6026e04d81e48307305c8f58b568303310c3148c3e81a708e413380d3040249cc1b68181126a01a406591a1043a445c20187450886088c34b8a730fe60d7c0c185b30fc24afc11381a30a260a6c83191cb139e000473b4223888602c40d1421d8302034c100893523420db493982390886068c1c082fe8347000491d83508303034c1b6820104ce06040b481028303114406982010302100c3a380f706da49cc1338045043a068c058421d81260ecc6fd418181a60db410082670472036c1fc818104461ff452e82ff0439088e022943918c60b0a0c0c18108a10876000821c8303099c11180f701a608049398283031e1f840c087ea84e314443f5421da47606ce10e84f9242244ec6948fa2830306045be414d8b761794a408eee81a7034c1a2814d04e20dc45fb823b01fe03dc1338497095606cc034844322ea063c08a86b1181216441d2827a8367099c07380db08a2011415281b3044639940d18c67073202c42b4839508ae00047738fd51b7e34a47db41b3836605d496242a588a20a0e02288ba84e30534133823906ee413405880011bf61efc52883508347060c539812920aa16ca0a6c0d301fe03dc13384ab034601a42fd84430882063c1eb814d01a6099c11c837716e60004122819d05060d420d1c4ab01a603fc07b8267092e0d1422880452872091482a8b7306ee2fdc04988bb103e0acc01281b1024a46b42888001098e26740d140d38d96034c13880cb27ca))))) (q (q (q (ReplayFast.packedGroup 6 0x18b43bc837b0ce6192c327864d00020d940d581a507921ae40ef839d14e60cb4186439d85ba282c52a8e5a86f7039c1bd82ad01ce1fbc05b437b81ce02dc022837b04c60e742c4862f0c5a167c4a9843b075e1424575439d8c5a18bc020437b81ce02dc5128ddf0c5a18bc2c4931b0ef2074c0cf81a506ca17148b084d90a210d56362847a8577000439e8691098d02d602180b484d715e420b4249a2ea0cf207cc02500c618ec7f280f883c306b4003407b9a0609ac01581e10eb20f9c1f0807b241a14ac95288fe80f73484124807b142109260508c8b1a424c3c682826b035a01ec34d803b07c60f841248d09259a1f1c448891b0e0e0e72135c0a100f64c3c34d8249191600046908d051a2e13f4183913a849308e42ab407b80f60f941f08009254a0dec218407ba54a4a8c568807b049207843ac87eb088a14b2124c1e10eb2142429592da80f70d4c107826a80570f84015807b06a6083c132402ba54e09243a680e706a60f943ac83e707c21b7c695802b05760d5220dd21700090ffe0008df71c2e0a447e841b3819606ca1fac5e3000611521cfc0a5140a039c1cf872507ea178c212817d2a2a50e483891a5063e072c043851107c20f2c1d780d516fa285c26c43f981aa09b21fac0a5073e0c7c28b43b3863e016a1cfc1cb222e02941cf8a05074b01e41be439f97ee21a2052c1cb073e083c1a9871d0e460abc2c48a0501aa0e94a0480a5144208c492c90cd010d0e96394911706f90e7e1cf9519073e2814218439f8e4628141cf8201010d0e7e3918729140a100c0434397872e29ac5324397825e12021cac64309323cba108c74f0e8e0abc108438b8d0a4e821c0c9530a4d0d961af872f0c710d7e30886f4867700047bd42cb87fe47e440842c5858e08aa144c4df06ed09a619d88b4842f1d1c59341d7a75e075a0f2d2f70511075e1d381b4839b254459c8bad17621f745c3419ba892107a0c3c265001105c6896872a8203129482c4049847213c2001c5e30006001402440f98a5a14a43a3874f0aca270205dc447068501f61cf8790809301f431b8049017605141ae40bb8bc61b94001807d043e145c4f5804921ca0d0a03cc0d525b2099a001ca0500f2000c03e86370e4642d488b808780f603541c5837c80f301241a1810101f20024132820f06a63a8c1ae400380fa01e4001807904020f8402485e30b76021c5fb940924fa1dfc3af80090d8207941cb408780f2178c03e804907c20804043836d001216ec00084ab08a218dc0f2844112d2535c84f90c7219a269c28b83a0810f0de404380d480f3072c03c807b87ca4b5203cca05039601f406a8186809301f431b817103360d940eb81fd0bc601ec0dd8079036a1c7c0b980491e36073405d82cb06f90736218917904d101ee0b881d706be05c40cd836503ae07f40dc8725255a073403d81e306fa034e04380d280f70ddc1ba93ab0d82035403d80f9109107360eb81cb940a0d0a0b8c19b06ca075c03e863701fa02bc056834302e202440e588df275607343a687530e5d073607e80d5118609120b8c1d701fa0d0c03e8637015e066c1b285e30b7e145c03c80bb039a05dca1c817111be135c9d58954839b02b405782c50489066e0eb807d0bc616ec31b8589039a02840d6819b01fa02bc0568217048a0d0c31d80d52876264a0e6c1d70b7a0ae403e86370b0e075c2c48381157e16fc0e6839503fa197c08143958eb2078495289ec87030d7c0eb436580fa3ada1afd10f02e705cc00441d78bc600141a181d70dca01f409183c9096216f422389bb04f1075e31b807d80960d7c2f1807d028a1b940eb81af000224944998c2483af1b941b28567174501f6025834306be18bc33a867301ce178c2df85bb00fa0024132836b041e01741a982f30952111c1c081a1035e0f3c2868395044248c422f81d6872b09bc11b43518686002411c84db0dca0d421c0c4db0686002411c86e506ca0d46000835080fb012c372862f00fa2e5408a879117460d9600081c080fb012c1a1835f007e18bc2f183d5028243cc6648a0713d60da42548703266201f21afc04b06bb00042e4434f87aa0dac1e7404b81ce178c025434384da10c2018c0e700610cde8aa8618859f06b42d8413b87ce1de43af86e91c820894a7f41118d0e044409d429f86e624a2129c2cf06c60fd2119c0090861015e8e08009020d0076129813f04020024201877f00ae007406380c901963944913811d0465007610083e1020602b40c9801c80af080412984030efe04fc14f8e510366015c3f5429f8402094c201877f027a1faa129c1dd0356094c14f813d0fd60024100836f0132364214fc009040206ac081813f1ca1094e00482010356040c06480c7219a27ec09f8e51244e047414f41dd827e080400481dd020627ec86680c70192489c129811d142a0a7e14f875a84a700241008e510205077618f81dc84670a7c1bc41dd840207740d9813f04020f840ee80e1028e015c34041dd827e080406380c901963944913811d08061dfc1bc829f13cd06ce004810a82a306b44d34105940a04120a6c0f703ba091202bc009027e08041f08057027a0de4728877f02060534201413f827e08043bf8403008600fc1f0910f13f616848668011036611640a841b3807e011c228413f866e08cc09f8043040200fc1f0910f13f6) (ReplayFast.packedGroup 6 0x127603d94c0892301ec37f43f980f60fe211ec07b04790b3e03d82ce891f01ec4b1448580f6186a0a6c07b0299040603d8100850701ec141429b80f60a6a04dc07b0135068e03d81a2837b01ec0de41e980f607a2152c07b0549120e03d8a7281af01ec06b435180f60d42240c07b12750a0603d828085eb01ec17a41e780f6079a099c07b0265022603d8088831f01ec0c742eb80f60baa084c07b021111ee03d859e875f01ec1d7447980f61bca13ac07b04e9091603d824488ef01ec47e447180f611e2237c07b20a9018e03d806288d701ec356446180f6133a079c07b01e5117e03d855a88b701ec41a444f80f623ca21fc07b0d1d105603d8e4a81c301ec070440b80f61d7a0b6ca0522cd04d60b6813487cf037c25f945087b721a409143299b3e49a43e042ff80023b941478fd4843701ec1f341d9999209f20a5c3cb01a61dec00092590152076410d802715aa052c1b7807b15aa0a54a5188fc843701ec1e58b7d078e0fdc3bd82ed22ae0cb410d41d9879602a45be925901a6000417f81d9145a509414a85c720e20ca420a42ff80f61dec56a8ba1052a17fc5d1836f197e23f20ecc3cb01520bfa0a5c0a901a600040ec814b004d07660698009000206444ff414b86f20cac14a40d380f60dcc069837306da052c5e48a0d0a862f1a0a5d11907b627fc47b8373147200044e180b7014e0ef42058a37093e1e8470985690ade28d496d84bf0fa607640a5440b800205140908dd887b70dcc00083db13162e8c88c8aa9016e029c0978dd9028a2e8c55483bd1316029c61f80011876224c3d08e130a7215a461a84b1185e10d425f951b0a1d0f6e1ed837307f50f6e1b685430002446405b8aa512020ef40978dd91c160f1c5ed923305b2381a1a3c121028a08fa19fc9ff068e2832161c2c3109504de09b89fe85cb150c5524131915201f2090c185026228c409089fe826304bc0988b9885730054172833e84c701ec1314295847200246c8423f800239c2106d19b005618e20d9c7292a5505a67e085ed1f5d014615c85c30196000406480f501ee031c0ea81db014210fc0288edf1dce3b94330820d07b608fc0d98bdf02d108fe07a80e70cf9083606380cb019210fc00080cd01ce0e6c227829504ce1f5c5659045162501460008073040a031c06580f5019210fc15c860b1e0609dc07b8d13019a039c06d805118ea36fc6de8db91b6e0a3c330840b1b620e242278dad04ce36945658b130bde508c8f584771102222444287df10f2210c447868b0d12129c3158767117901ce2ed85d51fa9014600080f501ee083411f807300a2113c7a7407381ee0004106823f00e63f0a11fc0cb018e09dc00080f501ee036c147845b1f2e0e242278f4b1ec608fa22dc661018e032c064843f01ce19f4227c07b0572170c0ea845a841b01ec06380cb01ea032421f82b90b8609dc00080f703aa3f541478f9d07120834028845b1e9910fe11c932d1b2108367bb80db041a0c1c7eb407380f600b415c85c3000203d407b81d501b6095c039820d0f321e74447888b087e113c6088f4f08b70fe40d9444f8daa3f6221fc257005a0ae430580cb019203d406380db0cc223042d6862b00f6000435483f9265a3d421a9c64f282109060ff837480eb0c7403a407b8002348468c8ccf00f632d418e85df006e0d4c12088af0f8e04e44488d15258e4adc682407b80f61cf221ed0e50cb606bc286442b85fa4aa212fc6d704be325a072ce1b01ca3f0a074c0510daa549c84a83d081c7038c0748e4487a3092c83b41a7834e02542a992bb00d635242e383d0883b05846d844178c1a1cc208fc0e705da22c429a811f0b4110567298e81051e2564a208e708107259c282919b002600540414075806e484c3d380750f910f9e4cf904087330114284919b0b7650ec1cc43e58b12161c4ad43e38dca33e21c5c0931f6104e63e388910f9200dc18e868502720e2a1f0c50b0289020609d8080836706cc8ca439da6262b0a0a8c07b02a1094e0f98252873301ec22742f58e8a0bd21c0c4a90afd0dee39a813b81ce04ea0afd19d02bd0d9649a826c86ab00f420a435180861072186c9af04d9063e0fe818e85534bac15442f98b8a0d5217ac75105e90ade9a290bc850b011c284918c81ab03541ba413b940a0fd4999412581ba172208cc003266502ce2f1932480fb0004741406ba576154c2e38d4909ae02cc0924069807a52b2020c2f9067500ae073802b000a01043948b950b121c74142862d0c5e1de437180690a264394876811905ee0e6403e8ba280d3010401580e7000a141c1ae404181ce00ac002862f0c5a1de4286806904da0994339807f041e0d44114806b06a60bdc292868f099100ae0158ff30276110c538862d0c5e083c1a98381008104ee015935f0c5a18bc7f992050c9e396ca1488e080d318b431788c50ef210b426092da805700ac186862f0c5a1de4034842d240e0dec9e78d2e80d30d94317862d0056254c221867302520ebc09d827280570c341b2862f005618b43bc806906f619cc00088c5056e172c15782250df621c215bc68f0d221444263872917460adc36a899686f723148eb845304c21722034c77900d2110c15a430d84ce18b431788c50ef21124222842d273e4b6a015c02b06190d963ae877906a6083c538867e861b039c05b85890c5e)) (q (ReplayFast.packedGroup 6 0xf4099800d069a165c2ca8c9d1a963514386806910c61d042be4069869a00346a5803d1a8a086469f8133193a069c0348c5903561282034c34d0f0e12440068d4b007a351410c8d3f0072166c2ca84571a7a11fc28b8c448073069c01e8133001a0d3401c8c9d1a96351463c8095043201a469f4095807200f42314039869a13dc22e81a7007a00341a680eb1ae231fc01c8cc319ce00ec2078d5d012a31640d58193033e001c69a84150e1e0c6409e8bb2807300f4248834d0072111c6a984d51add03ae006834d01d633c401d837a81d70d342ee80ea88bb0d342ee803d026600346558ca509fa03ae07588670cd1069e22e84a3034e1242251c133140a31ba22ec03d08ba1342250c4a319b5118e626834c88bb118c22e41518bba0542231c34d09ee00bc1a68a5309a6206443380eb1add1176017800d069a35c427e837b89a635d20d3c0fd000231da0cdc34d0bba04cc0068cab194a05460cd80ea825712ac622403d89a200f41bd849102a204ac017803918e104ae1a684f709a64f2440c885708ba31c41a684f70072134c640403d89220dec01e812b035a12840a0412b82560d3427b8491088e32ec42a8cc482570d3427b849106f603f401e800d025600e43d584d31aea35a42078d5f034e1b221bdc13306f63272217c5030b3216542a38a52881f32bc415842086f704cc6468133069a00ec27b84d3194d04ce099800d1aca0a44671417d8b3616640be882506f613e46aa437b8b32165436a8d610a8a347c6a8417d8b3216543c68857096a151436a8d68826705f4006834d0266352c22184491aae35d46418d610ba21b543c38881192e095c678413382fa0d342cd85990266103c6a384491aaa3204029842f104a208c3c68857105e498c6af845d06f6136c27084f31a6235a44b38d6e86f712d41bd8d6888bb16642ca8cc51a863212207c4431a8d04ce0be813308861342099c34d02fa04cc1488cde82671b542eb859b0b3216546b085ed104a208c3c38857105e22042a292630c0a136c27d84e109e608e42078449140a32e46a2813322a5103e228840f04ae31f43038c70881f3384673808319c905f61a684f702fa0dee2cc85952a76103c615419d89ee0d320bec34d006a1eac0be8d68801b0dec273834d001a13a41bd819d08ba184c23180030c69118e2cd85950952305a22ec34d001a13a42ee845d09b1067665180351ac605f627b84d2801b06741bd8ca30bc60d340be8d5b011a003423186d51ac5118e2cd85970b3216542a2885110a6424c44f84630b5e16dc8759334801b136c27d9367001905f60ce85e30c2605f4059877904b2184c2f1817d23ae344a0cec5e306f60d342cd8595088613bc276861302fa000433a84a91a3609640ce44ef8886178c2cd85970b3216542778c9f1aaa023436a85050a8a21444299093113e118c2db93350e0e0362282c4db09f64d9c65d44ef8892166c2cc84ef1ac213e62178053190113be3c3888109de13c60008d1a89df17b42e885e30daa180432e933289db16642ca8d5f1a9e1b546b0882510ae151426d84fb26ce32f2274cd41069a351c36a859509d200143728c3a89d3166c2ca80e7095618dc42283ef189d139e0008c9089a716642ca84d289b3000468744d5a79242e46b044d38c124f22268c0011a1913161cf921689230004689437b869a000468980010276024c256834b06f6343463b8cd11a36010c65b8503063a1ad222bc59b0b324aca1a6c0011a4507ee1708c0d115907ce1a28ff9069a1b0c9a441b788ae2e820a9c4d309a105260ba83c5036d037606e867e81170004766401d89222c146108a05003a12ac27389f10a8627445b381490115007600e81fb03e6054c26a880d10e613148f18c2683e7054c00e81fb09b213a426281f289d32da45ae83b90c520e5226cca05019a12ac27393f714ed13563b9825307e6292a0f9c4d903e61354273c4e52131135627383b912ae1352273c39518251366073948889ab039c00083b914960d8ca44889a899f082c2d3430f8a7230720a9c153003a124450283e9061d1326028810a83f7039c61141f383f607cc52344c581ce36a225bca3106b62e62248ca0500f21b9445641a3940a01e208fc121153d007600e809b940a0fe200ec09b17ca2b14024811f003a051208fc09b158a0a5408f804906f20cac5b380e716ca17fc7458b38823f026c5f2927d158a1dfc59c8201034600041058405080641ac59f811f16860b6476941a397ca49f404d8b39146229dc0978145158a00044d1409b97ca080451880cb0262026c0d18201019649f400481030efe100c65f8405072f100c9ef943906af11bc23b41a38402032c93e800902061dfc2018cbf080a04c40738011015e11dc598800102760f1c0d18d91072d068e6c58e8121de0662098c491007e010c081409b97ca28c409880cb0402281425b835706f21314000809b0346245c5808baa898b0cac00089fc896f24240a5c00100b504c6065820101ce2814081813103da052c88b44af800218a48ad445f8d82196488484351576055422f8438894f494462e407b89de01ec73d84e700f9129600388e70e550c166938eb100f907e60fc84a500fa0c1419d44a5860e3a1203dc4ef09d214047e6406b80f601aa06ac07b01a9069e03d81a6894301ec4cf411f80f6047a07cc07b01f1) (q (ReplayFast.packedGroup 6 0xfc88c87250e3e01ac3aa829b0002131c1bb86cd1bf501ae0588051075e01aca03800480d703cc05883af0c7a014488c80010c420e6c04a806a81e702c41e48111223203cc317862d11960ebc32791de81e702c41e4822b0c9e1eb2058c0b102220144091808f007e06ec391871d02224464317862d01e619fc27a920706ee09cc17387ac81e719cc4f4408f807e014488c812b01fe0f240d8813d011e054486380f302c60c145fe4163895a1452079c0ff07920544863813d01e606c4573812b022200fc0288707030a058c25c81730962431c0ef84870a5e1faa0b9d0c700f6268402b4163811e12b20a8c13d011e0144256803f000203fc0d880f301ea08e40c28132827b03fc088803f223204241bb815b065a0004209413383e2079207fc0f30163001ca4d8111007e44641bb831b01620f9426f40f38256044402880ff01e61c9409140ff82220144095821e81e7014409580ff11be03cc82d800481ff044402891190e3e069407f840b000a12b419a844e81ff04ac96580fe825703d4028812b0056106a098c12b01ea00ac90b805126361de488c88df11c245b42d2902f0dd2418c000820682571de416287b50cf104460888051000a04449d586bf1ae6375208ec6fb29c9044607a83710eee00fc1a28051223250249d5892d042e2b9c36083c90ad206c42c4846b000225644bb84c709f6084c0cb410b88de099a01fc10b013a1b2c02880f5021604440958261007e047404e9119035e0ddc9d68717045604f409884450892124c1668f3a826306bc9d6803f023a1c5c09e8ea5091e0bcc1e4843d238644e413c8d791bbe171c9a7412ba756047648c82168223042c08890ad021609ec088c10b022202743654111a23203d41e481a104ce0ddca5e833108b5042e02880050bc603d49b3802b266503fe028800481eb08cc88c8375050e0df2075c3c9090a0a8c9b680890e5503862fc89070469015e76f8e7914c23f12028c0eb01c2014402b80f7015a02bc88c8007021203d407e8e2101a903d602b805101fa03d421840f9806e044207ac05700a203f41fc40eb81d60e7c02b40eb81c2014402b80f703fa039c098846501d6485c83881e7044d03ae07081fd08ca015c07585bd275d03ae0288057015a02bc07b80e1000e04240fe81311c421194241919b044d038688c805100ae03f40d88589015e02b407b82810c76388409d80d5042e4a1c3f5405780ae0f240fe8a0503d1015e0fe80eb00ae014488c84490b264d7c1a1821727560e9202bc05701c206bc09d86ca81d741440dc817327c9038650293e520a20f240fe81e880af015c16a8a05221d015e0288497223215a42c48001140a48ec518816307e101460288056813b06ac0f04051813a0384262805081c3027407a8454813b07f4502810a812b0f24838809507920b3491491de812b3d8c76f92cf13e901ae4ed894f17420b4c5c6406781ce02cc00280950dca112c033806b086a40ac4638a790bc21faa035c09501ce184c033902b08d9019e04a80e7013a01ac8ee881f0166112c00286e52726122c21a80e110fa24e403389eb07a6080c175928881c3119c2a087ea80cf21f449c80670fd50276059809d035e039c002835c813b16449c980b308960274309858506d2272c21a83de813b01ac3b6409581661152035c64d103d0066309862f0e5219fc326864b141611a430b809d0f9a540c17c952d00320ad4089403d807a039c034c0050dc900f607382dd2636413c05b86730efa112402285e302f221d4372835f0dbe078c152826704820cdc131403986560d02016c5d3083d003601c8133005a1244646800d089231ba006c133005a329c12b8133005a00e42488ca7069a003465585d708861b5464f8c97211e115a016c039092200341a6859b008a00f404a84db0892466c22185cd18e633646a180690daa13ec6638cc1196232ec0358205005a095ca0785ed00a632f43528416812b00e404a803d09220d3442a80e101d6110c65d40eb80721244221834d0526216c3e5873b10aa337a070c34d012a215464c84910072112463d4095807a124401c8cc50886355404a8449190102562cc859502c2307c22b403d807a136c04a403d892200f407f80f701c200e4022919b04360b3c25585bd015a064c422846d01f10256278803d092200e41a6859b0b2a0a4c4288787108e12d404a8509025500f601c8491089200f41a68c9900d312cc270817c807b124401c844900d21e1c221803d10ca320201ec039092201a43c380950a1201148cd85bf228a2944221800d069a115c6ab8d55023a16642ca8d6119be1b5401e87c910b21514279920d1aa5025624880390892166463e8d69253e110c6a84069801a01a46b58ce5051e4ea4699406991021f0c248803908920114006834d0a1204748cd84430b9a16fc8a28a5100d2025401e8d751aae1b5412b8c96812b124401c80450a12466c2e68443069a33b466f86d504be0f4464b8cd5199a08e41cc4069990231ec42a84f3241a31fa01ec28f271e34dc83292df1a4900e61a6803d007231340ce80398072069c01e8069005e066c04a80eb007a01a401c802f0336069c04a8043001a35c420794ad1ab903ae1a685dd083e2064433800d0b2e16540a8857b0e224ea469c4095807a01a401c802f069a10bc006834d198605446634069834e) (ReplayFast.packedGroup 6 0x15e7d29043005b00b436a937a80471b9401187290396048a011c0230c5a1c74372862f0e46065402b867308920abc23d843100561faa0cac0e70329008e31686e50c5e039c3918023032b475c33f8f85124a193488a4023832a1a0c073803f016e1c8c3838673087e008c0008f7f1f1e382449282e2832b039c01f80b71c92179c000865d1f163dfc7c78e09124a13dc01a899482fb045421b41799dce0c1c7bc408f811e11420b9c777119105c61488edc807323c4216829523724f7402480390d31058e3868c30821302b4710810882b7310424f8c3c82a309fc1be414988920d0a020c313008100860108544827b1df48c581338c2a1df4372804b04b104ae202801113ad03860ff8148813b0004737409991320e0a030c25b1259004611c80091b2204cc04e8239001200043bf804907ee04f403080990ea221fc23b835711da0044a1c90cd06a6250204cc2390efe027402483f700c204f40998009000203848c588ed128212c404c8cbf019604ac20540e197ee03841c7835680c304f48368061137504f609e803f0c3904ce11c8009086208e404e80010efe0fdc0a883c502b604cc263415b871a22c41ab4151813a0fdc000877f0552131c11c809d07ee1dfc0008151032a2fdc1ab415185520f5426390f309764eaa099d0f31992491423b409d8efe100c1009183013a02dc365409d84720a5404e877f01c3038436f409d84720a5404e8231045e170c9f0409d84720a543bf8403040207448c18009000209bc09982350036430c0bf81c5228602744be413384720a543bf84030402460c00480010d7e17d415790d105ea1bec04e89c7127d027611c8009139202740388db11b260a345dd40618266018209ec23108e20e4c1a041338c3e0e9c1c88356826308e4493918b04620a52095c74f042212ec0088396824b429c22085f704910476168834506d6426a088d0e108aa114c21182d681ff2c5496e40f98e0e197431b862901ca00041e188a681eb00ac21440f3986e4be448640eb81ce47744b740e593860b945548aa501ca03ac4e18539154214fc54f80ff01f21b041a28001275603cc67d80f481ff1b0421193ab0c6e179207cc497084e263a07aca8f0efe534a079c569186e0f9c25f843b0df903ae3728aa881cb2aa43be8aa5138614e4a698aa08177046c99f40758ba2095c03a40378daa00dc18e921323ce1f1c2da8891109d023e35b8443017612a422380e501ce413c002808f14561ccc265897e811f039c82780eb06fa52f41bb808f02b603cc950817520a6069423040f3aa2e19e2075c78115ea41ac1b281be807b00f42a740e581ca12a422c88e281cb039c82740e39c921caa058c0e301c90276489826b135a15bc4d940958002189a047d04d12fd018e03184588113394c740828f047d003600687ba80f7003443d406b8002480202bc18711050146028848d1db1014601d80371ce500fe028803f00ae06b40d78589064e1b2a01fc03f06b9014602b803f01ea01ac03d80510ef224a4132826d00ba0224292812501ad022609881ba80a301ac01f805100ae4464a3d85c880f701ac02b803f00a2446400393ad011e0f24115947b00b6022403d90c7062101ee01f806b00a2015c88c93ad000e08aca3d805b07920e6c2ce807b0a220732044c05701ea001c1e4803f01124ba4132408980d600fc028805722324eb4115947b00b6023c383818514123e247c78ed51cde3dac2ef850101f101ae035809d007e023c88c909b242901ae028806b01121bec1e483da8113015c8ef406b80ae00fc07a806b0ef219e4015867f12520994136822900ba111c11b883b0b8a17e437c89cc80d71de404a87ad00af015c01f80f500d61d543a493ad0c9e194c47080950112540411081d70cca0cf2044c06b007e000432c864f00a24464a268a0906a60b347c2406b80ae022403582b700ae00fc044806b0ef2025407a892900563d74112847b0fd5025637d93a28113015c01f80f52442088457388df07923d72035c057007e0224035808f8eee05c2035c08900d600fc88c8a09011e06ac90a408fa2322824044806b0792023c17682ef003e15b2047c03f00ae03d411c8051030a000409982472429022603583c901ea44641d78f5d044a022450490710d9e046401f805116d60b340008f84811300fc372406b807e015c028800711be4a1c09140578112481c04493b7212201ac2c4858700a21c1c0c282cd00023e5c76f8757051e33fc98d8fc300ae41c426b40898b12161c02880890ef21ddc2588829086a1faa044c05100d60d4c2c4803f01121c7404789290c5e18b423c87ea811f1b94091408980a203d403583530b12161c01f82170e5a0474910934508d612c49438829086a0bdc38a406b807e03d488c81b10e52099437282211412485201fc05101620f240798089007e48a41668094807f022403580b1011e044401f80f5223203ac9d680ff03aa209c15540ff836a209ca1640eb811203cc058808f022200fc02885870b121c9c39081a906a612c413a81bd245620a4075843512d60aec38a409580d6023c79d408980a203cc058806b0792023c0448f3b14f60b32044c0b1022244641bb805101e651ec1e4803f012a131c863832f065a14ac1388275011212242584095822244641bb803f063637ec2c48a510a2d01ae05883c90222)))) (q (q (ReplayFast.packedGroup 6 0x1ce43aa93ad0ca229b4041844c810303940a280808097004c02589dd0116021c47b8017147628e400080d30802039405b80a7146e19bc7048a2f01fe1daa045c0d303d9021e01f80e511ee005c51d804b13ba004c00080d3016e029c36d8e0880970124025836f0021012e4ff820b002628e451d85ff00023b9200bc04b002e286c559804b140a1ddc04386e48097004c47b8017143600fc0728a39146e1ddc025839b078e1e842b480e30271012e00989e1002e286c01f80e50df628dc8568869002a00142b4808b0366287a00bc03f146e03940f7816b002628e43b88001002e28c42bb804b215a0e6c4ff8121223e1ee43d9849713c231544038a05019a46bc86d8a1e8097039400b83ab00960d1c072404b802a28c400087291941005e51b80e506fe528c00b83ab014a21a402583cc814b004c51c8569014a1e8447b404b802a1ca445c89eb02821b9409f8068802f528c51b80e5002628e48568b6f073615a400b8a1f11ae1e8447b927d01ad005e1bf83e90799004e009801700960f2c07280e711ee029c05b83c713fe00046f2820b13ba0a7c51d8de51ebe3874757831d1c12428c6ec404b93fe004c8f780e5077a004c8f780e701ca23dc00080b70ec1005e00b8a3d13fe004c3c080e700022e548f78a3700d2039492d83c11f3616442c7804b13ba03ac51d88d7026103ae3688379243e4b6a025c013002e47bc51e89ff01ca0f040008a3724b63e6c2c780e7172a01a4764836d15ea3d9c09b4017946e28f44ff801301ce23dc000801703fe039405b80a70f62387451786a91eaa28ea00bc04b147a004c3c080e711ee000400b80e5014e1ec479c8a2e81c701a4372404b85c21524456401780260f1450d839b147a27fc07380170ad21614a068a3502de012c8b884b306d2005405189770d5228ec939836f01af00444ee404b8de227fc430885d100222cc1c289b101ae28ea00bc013078a27fc075804b01ce4ea400b834e8097431c919909f0515005e51e89ff00022be483980e307ba25dc025801681d7000428890c7098d038e4ff80130d5228ec93989dd080a004206bc01324e627fc16c812a80d3005400240138026426c0f986dd0329004e51b8a1f0002467440688730eea039c47b81f700264b6c456806901ae16ac24b886d119e10d400a844a81af15a4839921f097e4a2409b4069802622b496d8a37143e00040348cfb0ad2035c32593ad0506003206bc01325b622b43bc86790ef2039c00a847b005618bc316800502ba11e4218816d117d01a63bc80e7092e21b43268f3520de2c545b580f5045e08f2009ca37143e00043be940900264eac6b994a308ea1afc071839b1c9215a48d584970851004e51b8a1f000246742a4909928121df4009856924b641cc1ee86e517ee21d401891ad08464562009c77d101a21cc50f8a370eea039c47b81f70b56125c33b801300d1028e0e58343088a00540a4867b0002061c051805d001a0b3498d83548147072c00a81490cf6000400686e526d62784449836113b50206090809c80c3146c0b1403980020bc200ac0130892110c08c86730072005421886d306f20c8437080d7065608b413940158072004c08c86750ce611242f1800104ce1b4c015822926ce466c00a817f074100e600981190bc6018499a40138312178c009845302264cd4903802b0101004e07588ad0026062422280a301b603ac000800d032e1b4c2f1877909ea481c01584c10071065e06d911522ea126c14a82671611028e075864d014506260758013000218dc01f80e501b618dc01f80b7001a224c0538a4e81d70b741274019947228bc50f8395146d004e12780e7000200342f18621129e004c4c68639077e261c30780eb15220fcc4c588071142065a009c0190472481c009401981ce253c00c898d1246178c31c820b0c1e039c0008ee90d522a444c5401981ce248c2f18001007e039405b894f04160ef476b869d00321ca476e8ee303120a14770855f0a99065e35485a30e31004e2f1924102764ccc30a8013041a248a00bd2f9002d065642582c3067d01067ac8041062e3ba20bdcde51dba3b645a8912882d305a471f80331e3d05a601d8cd2827312941eb40198c2618e431a87250031048e00082ff1f39046e6148a8b0986124a03ac0010019015e0bd8b2e801b3f1403a80571f821b54004800d1cf23b7c18e8ba30bbe13ec11c837124261f1c09c88911f7a4aa486c40759b72003473c8edf1f8201ae0b084fb00e9015e0068e791f0a1b6418a8b8a801b3f0400686d51f89003602b806b26be3efc310819502463b7c7e085d51a223f140cd92170a123ef40068685023641d43598db9088a05a208dc19b032e3dcc08d90bf13c5066e02b806b032e3dcc7e2935f1f7e18840ca81231dbe3f042ea8d11001a3b7c709803300ae01ac7e2811b0bc6011c0ca8fc1102e22bc7c289e30c2a2d2405d83891d4a20f40ec803f0c6500363e387c511221e2c84385ad0c0a1c2c384800c832f015c0ca81231dbe3f047e285d5060e4aa4452889f0f961e2c83a8c971b7211147d7406b80d63cec18f8f9680af048c7d28edf05b620743e5803b1f82015c7c288171f89015e76f8fc1032a015c7a58a0308a9015e7d2803b0bde015c7e24195847200244af4123a0863f1427984e11f7e3ef49af920d1e7500362f485eb0019) (q (ReplayFast.packedGroup 6 0x1b940d18a150dca068c02280e707de0662022c01300020114221813b140a011c96d82e117ee158c76d8d9302c2394c284850b1dc201847714047808a2814009800104720a541fe8607232101160238a0504ae04ec04a84430472011c12b8251009228142b18295017a36dc3068db50bda10242ed8045012602447108065287618ec90c80250b86090c736810f04fa1a1c1bf820881232814122943901220a3c05f40bd8956207a023c443140a00040098191008e030c45692db0a1202f2061c001140a004c0c884431f6a158c09d8bf700ee0b84284850b1f9223ac030cb6f00c101de0238077087205640aa81df13f614240c781428183004c09780e4817f08fc20e8012817b14a41c589fa813b03f46e9408b82c20272038c95902c20252037c4b1024101a60898b0a802f12ac00b4051a36e46b41e6400f80a21ff41918563052a003c195841f0486204c3f382df0439007648786fb022900560378c23002a0074456806903f501be00a801d0cba268200ac8ad002a281403c86e4803b005400e80711846030c0728c21014a309c037808b0026038c3fb82e90eee0b8437c86c12812102a037c0711846030c0728c21014a309c00e80150002260405b8797018201bc5f280d31c1101be6128c2103de1dc400a823911b623748da83b712e210442a1880d039202f405f806f0f121edc0c5812d1731030607280a5184e1dc43bb80c517ca510c3fa80c118262d5422f9098818b005400083731c11030e0618be500e2308c00e80150472236c46e8001184246744058895115a1b4401f8c27038e1a541dd85d10c7e19042dc86a31731030e45681ff24e60052038c01d002a03140618c2100262c6c03840c397ca039c4c080150002003401f84a9184e308460987690772030c078806d115a04f45aa864723b20a82062c0e71302007400080e5016e1e5c0f580c517ca510c1f6880d0f4603bc0618c1309520032062c015000230840098e0906e601c62a18c24803b12dc5f2801d184a235c5e280f5173100760098361173100560098009002a221c5828001003a2f941b18daf00e20dd406280e7027604d2062cc210eea004c1b18001130201a40789099162a304a034c06913420e04271401d8012005400e8c2700e300fc000811e803b2c14443801d0efe04dc0fd88d700d204c200ac887160a004c0388981002a2f9400ec9f7002100565828295160a004c038898101ce308c07c880521e2007414e8887184201b4000820f1b3e031460984ab13a201dc1874005802a001209bc70713022c140008009002601c431b8135a91236fa08fc11f028a362a095c5430025025e04b809f0929023e047845482430b3403a40c9985a260c24f8c2a818f07f40ed80c701920bcc0da40058276001208bc9bb04ed044680186e51619042e32282bc820b0c049b0407d8d8244ac9e040198032039203dc1f900f60c4c03e40fda60609741288da0816b024c05a8111020a064c0cf8043015a091407e811702160092088c1050326010c04982ad048a38841588111022700441ba411183ba0dd2082c1ab033e06b408291f503260444049841482230414229809306a10416082804316f2051c3c282e0820b010c5bc82890fd606ac021830b1d4d0286050826c8117039c045410186e220da043c1d3010d03fe00f82b881f31dcc12940f58692004a075c6e502ad038e00083f081c3174c9a340d78002060a066c3e902bd028609e81ce810f077c08040838086053203ec2fd062a395203dc07d06760bec0fc4019814e253a00bc0cd140a10d439c8671089a4f447144013802628e400b8a3d010603e400b8a3d0106287c00c807b0106287c51b8017147a004c51c8001235e47248d5880711ee2f743ec81fd019a021c0508629053101ee0418a1f07b228dc0098a39002e28f43b280010ad241cc2ba8a3101ae11cc3218499103e46b42b091b70dd612fc50d8a33074646bc406880510061fe403d83870a3a072423e40d7802e28f40098a390c52035c0098a2f01c2278447b8017147a28dc0418a1f14721d9446888d3000246bc169880710161cfc320863f0fb2228444a87130cd61b542e8829713fe1a8c10585b881c328dc00b8a3d0aea28c483981770ad22814255811081af005c51e80830032287a043c4970209020e51b8017147a004c51c808711ee473c072862901c2286c1d686f122d615a483989ff01ae27bc0ff8637000244e48d687450106490c4ee40e181ae27bc51b8017147a004c51c808711ee473c072826f01c615a42ba80e10caa28c482782f281c728dc00b8a3d002628e404388f7075227fa06bca37002e28f40098a39010e23dc314866c810f005c51e8013147218a431b8a370002080406b927d010e029407289ff077e3e7c1e28a1b026e40f4a3689ee81af005c51e8013147218a431b800113ba490c4ff40a5878607bc2bc8629095e1cfc3f64087946e004c24b82b317b9020e00b946d24e641ac09b404b8992041a00cc3b513fd005e00b80131472012c50f8773146e07d400c88f713c200fc07283b7236a25c405387a1101a072409a856925b622b43db8a35031612fc8194019946e005c51d80131472012c50f8773007e03941db91b5101a21cc29e8a3125b6020c62a80191d2618847638a34810728140418d5907ea5452041ca05019a12ac6ac84e5086a) (ReplayFast.packedGroup 6 0x222046c07700ba0032031c0e5014e018a034c0030232000c0468001000a00344928068811b0014372408b8efa000c376408780062bd202bc6af00ad021601f806681070004040c07500ce06c405a851700ce06c405a899d0029003e007941c80ff003c064407d801e4fca03dc00f12850066007801880f3003c4804077801e0b32026c00f009901d6007824680df003c39a4069801e224a033c00f016d018e007898a80bf003c4a7405d801e12c2025c00f131900d600789848037003c0374017801e28a4006400f801e07f4025400f8396281403c81cb00ba0df402f8a0500ba000400d8017015200d40078115017d003e0e58005001e1ddc16381510fb612f437c85590b49017e00781cb00ba0dd4000801b002e0f341eb86fb0eee496401a81bd06520a5201ac01b015200d4073898f18aa133c476404b83960014502800f009501760078a050402072c002804a802f039c01a91b3002e285202cc4350235015604f80b92655013e00184ea808b000c946403986de0dcc0344035801e01d2017c009023a000c32e807f005e1b443be83810dce4d2489683eb007a474c36e8459089220ec17083330ede136c10a8418805f047401284470892197400088ad09b600247bf8f8b1f0208e42f680e08057000c81d4025800619ea00ec6370007007400180e7000a04cc2b39114803b000c24b801c804738247bf80350089000e00184a90006007600e864d158e19fc3bc80b30895000e03a8025005e000c0028233030e028499a8673000a06cc0118229141100960178009103e0004017800504ca0d2c042805d0472000c224801d0cba00e401280f3005624cc00a4039807e4cd2012c169004900be0028059086100967e78fb30f523e9a00ec01d000a00bc97c803922ea00942204039803a12a483780ed25b500be01787791e6e00bc3bc801d000a45d433f8447110500be00e80050c9a432c8ba802580be220a00ec435000a303400e80e700aa03ac0179114803b007402a800500b2111401287790dca1ca401580dd01ce3ce4006893300710096012800504c9009697c805500ce0164042844500be00148dc80250fd21104945883f11b2034407f83ce804b001402c8055237202140128269009e09bc1a7404f886a4be4222805f000a013a012c435000a016402a92f92726019c042844500be0094027c8d916920492012d3dd00c61d8c03b802503861334093858b00f6013c5cc4077803e033c26b84810fc9018e98e82bf002901560028055088e10c202cc00504d90156002950c808f1ea48f98f48808b3e047c587a91efd00e62b384a6805f00142b3401d800a08ca00dca05020e003e0078a0501ce006c000802f003a07d401c83a5019a20343db8045173e0ec402a80470ad22e7c00980e5010204bc0c685831865015601c801d008a30ec0738001005e003c0fa80cd100a43c440487f1027628141d2801300364eb400380470a7630ac8c090a7178e49b410784ab1fc2035a022c001003a00bc01c84970026006c0228cfb0a864b6c45685690a1a12fc01f8c348073007401780010036003c09d84970eee015401c8cfa80ab006c3bb800f0276015401cc5690071015600d803f003a0004017801301ce30e427f880d0f6e2e7c1d8801b02760114072812f031a30cc0b981452476005200ec02f0002006c007813b092e00fc02c8777094a15a400e91ab00aa04041ac401d8736007411d4059911a00ba01cc03f094900be0078beb002600bc01c82870035011e01f801a8073003c164402f801e217c0078a0501aa1b9200dc001001e006c0178039064a003c0738047068a125c00981f5171a21ac84d86230a7e497c5f38be500fa2fa2023c00f17e100e600d801306b62e9400d800f064a004c1dc801b06b60d9c0178345092e46ac29c800f092e20c401c807d173500be007801b064a00bc00d8497001e04548d5801306b6053a017c00f00360c9400780e717da03940078497014a2fc200dc01b001e21ac007813b008a281406d80471f1a3dfc6d7817d005e17640c281fd00ee02440818e09103a032c3cf80ab1e0602347c14047801e016403183cf02ea011c12280ad015e03dc0078045140a042431d83750be2099a023c00f03ea281424b80e713f64f9424e80cb008e032c00980830ad2031c29f8014808f2fac61c810d008d020e00781f5092e039c86e862317da022c8ad4063802604ec50280e71f3e043429f80bf002a02d418140598026006c007813b07ae0394097823f01521b2a024c0b50151006e007849700262e7c024814f1eca14dc2a18569174614e400d8b9a80931fec5c683b91749006e00786c101be12fc0439289079d003e0248a0504da003c00d8b808093003c00d8a0500f22e02007ca050472000403182950092006c1bc83310106016426d8045001d018e14a8239008a2814866897280b322b400dd4a724fa08042028a05008a1144836829503ba12ac3bf86df142e1af422c8063003601644ef4091a8fe22dc6c1408b8c8a2d1a03bc013140a36bc7be81ab0115018612580e8808f042c2c68eac808b28141fc8061008a110c09d8a05008e281404e83790221018609d804500c2110c502809d00ee0242030c13b008a0182048c00100cb3b9c7ec8fd5006e3a02030ca15140a0272023d231013a279a022c045008e026c5c04047808a))) (q (ReplayFast.packedGroup 6 0x1d0c89d831312ed002600680070e8625dc0048743012a294c40c889109ee000481d8451119a036411c829504ae1a1c87c8ed2801325dc004823902cd003600080070e862644005862912ee13dc21088150f1600340048239067240ea006c001000e002c31480010e8602544bb84f7002a264481d86d5132a16d4007924e800f001c000800b000a004c03890ff12ee0ffc00b84f3001e007a003c0a30002002c0048445140608e481d8449001a001c0088f03053a006c1488edb00323af200dce0f1bfe00666d5930c802300040b88e10800f000400680070522383c6ff91112619001e0068de51db6296475e4005800e00141fd40078156001401f8019000200fc0338e1d0036136c000803f00ce387400380050e0e293c0088e190ae6376445183e11036101c706401b828a005427d8dd8800f000401f8067000a006470483e31c390016002803f0181001601f80070296001400d808512b1006e01f8007800e0512001c0030035007e0019488802f000c0db40118022379470e8e1914060a5401b401194b6004a007c003001e000400f800700d2002c086834509b6005c006805d08e607c401087431322107c40c8867004a00440958180804b000c03489770d96002c31183d726aa33ec0c28f5f0e1a1604148854b265605ea008c00306de0dcc0088198802f000c00080690016043424b804b0b46000c0348001001618a40108977002e1aa40c040218106012416540178006000403486cb07fe00e41eb9355035e005a00fc003000200840038069001604342118425003e125c02c807f0a72004a00fc003003e003c0008081004211cc00380690016136c006844320ba49ac36a81812812025c08b840d098e3d7c285850905222be402a8ed31dc20414509401f801e000403480290595003e0018001000e01a400586e5124a0602003c001000e00fc033870709b6003c05587770a0e142c36880690016078ca04839d1ebe23a44c882911db23ba426e8ee0801f00fc033800f000e01a40158707003e25dc034800b007e019c36a926a803f019c26d8063186a387470a8e170d0a142c47a8e0c800f00040018069007e019c00384c700b6007c3938721004a003403b840d24521eb414d401f807e019c00f8510804b000c02e8473004a131c01f8067000e00ac38384db0e4e009c22484430c62029415388290bfa1b5467a80630f0e21d46b981e3109a0b0414a4027807e019c0158513001e534c881400f805600fc00780271c3a385c61a86d51c31009e03180271fa61b547e7401f805600fc00f830902ca009e07280790ade029c01a401fa20604a421a8020801f000c015803f0a0e003c88190cf025210d403d801e801f009418480270daa018a003c069000e003c365402b800200ac2c1802f005a181c8bd80b8805f07040028006805b1be42c1802d0aca01443e7877b119100b60159107007e02a42c1854b0e0e136c9a0809f11d23d7c0208af901724f6c00284bf103205cc4338581014e0132015c583098e0b2c9a08056804b016c77482cb000a002c14880831c39008e20e823e8043000c046401f80ee0032005c01f1b7e00947d5800b088a3eda005c01f1b7e00947d58fd51fb21b5401185ed0056136c28585091fa23f2c342800b0b461124006400b8a3600842a2800b285e2142015cfd900563f44279801480573f542f68fd90daa3b9c011802b1f1a0c4c12a803319fe386a015c023284e00a602486ca804b3f64773803b003e36fc27b80251e9e002411c8fd50bde00b2012c4f71dce007c6df8a031f1a03ec97d401f80da0d0c7ea8fd90daa008c00f8ee700e601b404e86071f9602647db84431fb2008c01486cb1faa386c0588061004a3d3a00fcfd91dce3eac9ec88150f1600a4036809d0d962a147ea802302f2028400f402980da008c0248342804b02ec0bc805e80473f6477380231b7e3a040358fd48047002411c8064803f02ec7a740038052008c04880030e921e0401540038026026c02280910816192400f8003004a1b2ca14883900e2196c28484231cb5007e045801f1702007c2288023052a367c043837c804700a4011402b803e0df43be89e506f900960128029803e0022012c03d003e008c1be80670046020c8f740238862007e012801f0046024c49c401f803e009403e8022804b009403a8022804b023c011c025010e008c09e94bc804b00ac11c80030cba008c000802f004a36fc70d8029008e3edc77385d5260a220444487870f360e0c9778fcb0c0e01c2012c02f0002009401580310bda420c01585ed008e0a4476d404788860092018c02b0b9e3c0c01780010046009411c865d0c06110c44088890f0e1e6c01882390b9e180c444879b1102424c3c382911dba3b6c6c9824d00a610cc1c1854b124214647708e530a12054a018cd811c1e0e0c0298e151242181c6ec402f804600bc228830d006222b2017c26d004700942248025005608e432e808b088e0004023802f004602b42f680af009e3832057c6ab01c102b6707804f8db6018a023c02b0472000c32e82610e862644023402384721974011402b809e00ac04180030245013e1368013005e019c000804f015a01e470c40ad80ce000470c854300c502ae0348222814b36046f28e191c3a01ac6ec40a18daa0f4204dc0032315024600193448097056c02540898002) (q (ReplayFast.packedGroup 2 0x1f4003800300de010c04480010016004c0118161051e364a003c0010006001c1d9800b000a005a003c0830007001400e86cb000200346f280070e86002c00791291032224400492150bb225dc36c842b1da64d040bd84730005003e003800f0e85003600480070e860034007c4f712ed00361198239242a) (ReplayFast.packedGroup 0 0x1400e80030126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35551 : (runProg 6 (evenMask 217) (s35551,get4 s35551 0) p35551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h85 h86 h88 h90 h100 h102 h108 h112 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have good : Claims4 f s35551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7685 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R Z4972 u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1655,(R Z5739 u112 112),Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6921,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z179,Z3793,Z179,Z179⟩,⟨(R u22 Z1087 22),(R (R Z5111 u90 90) u112 112),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2006,(R Z6019 u116 116),Z2006,Z2006⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7093 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z397,(R (R Z4747 u76 76) u112 112),Z397,Z397⟩,⟨Z1294,Z5267,Z1294,Z1294⟩,⟨Z2155,(R Z6283 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z7231 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4869 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1468 u21 21),(R Z5518 u90 90),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2373 u38 38),(R Z6717 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3299 127),(R Z7503 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7731 u116 116) u122 122),(R u65 Z30 65)⟩,⟨Z948,(R Z5004 u76 76),Z948,Z948⟩,⟨(R Z1737 u38 38),(R (R (R Z5798 u38 38) u102 102) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6969,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨Z1154,(R (R Z5159 u38 38) u102 102),Z1154,Z1154⟩,⟨(R (R Z2051 u36 36) u38 38),Z6071,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2971,(R Z7127 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,Z5300,Z1311,Z1311⟩,⟨Z2230,(R (R Z6398 u88 88) u122 122),Z2230,Z2230⟩,⟨Z3213,(R (R Z7254 u82 82) u116 116),Z3213,Z3213⟩⟩,⟨⟨Z709,(R Z4890 u112 112),Z709,Z709⟩,⟨Z1503,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6762 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R (R Z7521 u88 88) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R (R Z5032 u76 76) u112 112),Z974,Z974⟩,⟨Z1817,(R (R Z5815 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z6999,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1193 22),(R (R Z5213 u38 38) u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2112,Z6147,Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R Z7176 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4807,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,Z5440,Z1392,Z1392⟩,⟨(R u44 Z2258 44),Z6543,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3244 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4910 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1519,Z5605,Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R (R Z6805 u88 88) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R Z7549 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R Z5054 u76 76),Z1004,Z1004⟩,⟨(R Z1896 u38 38),Z5851,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R Z7047 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z360,(R (R (R Z4608 u38 38) u102 102) u112 112),Z360,Z360⟩,⟨Z1260,Z5236,Z1260,Z1260⟩,⟨(R u44 Z2139 44),(R Z6203 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7209 u82 82) u88 88),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4834 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1410,Z5488,Z1410,Z1410⟩,⟨Z2343,(R Z6627 u122 122),Z2343,Z2343⟩,⟨Z3264,(R Z7380 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z4931 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5705,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6900 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,(R Z7596 u122 122),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7694 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4977 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5748 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6947 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3799,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1091 22),(R (R Z5129 u38 38) u102 102),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2013,Z6031,Z2013,Z2013⟩,⟨(R u49 Z2927 49),Z7097,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4751,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1298,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1298,Z1298⟩,⟨Z2171,(R Z6358 u88 88),Z2171,Z2171⟩,⟨Z3183,(R Z7238 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z689,(R (R Z4873 u38 38) u102 102),Z689,Z689⟩,⟨(R u85 Z1478 85),(R (R Z5528 u90 90) u112 112),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2393,(R Z6731 u82 82),Z2393,Z2393⟩,⟨Z3319,(R Z7508 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7755,(R u1 Z36 1)⟩,⟨Z952,(R Z5009 u76 76),Z952,Z952⟩,⟨(R Z1763 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u22 Z2768 22),Z6980,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z264 22),Z3858,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1174,(R (R Z5163 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u100 Z2062 100),Z6094,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2978,(R Z7144 u122 122),Z2978,Z2978⟩⟩,⟨⟨Z455,Z4778,Z455,Z455⟩,⟨Z1366,(R Z5307 u112 112),Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z6447 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3223,(R (R Z7264 u82 82) u122 122),Z3223,Z3223⟩⟩,⟨⟨Z713,(R Z4894 u112 112),Z713,Z713⟩,⟨Z1507,(R Z5563 u90 90),Z1507,Z1507⟩,⟨(R u44 Z2472 44),(R Z6776 u116 116),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3418,(R (R Z7528 u88 88) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z979,(R Z5039 u76 76),Z979,Z979⟩,⟨(R u100 Z1857 100),Z5821,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2834 127),(R Z7033 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1197 22),(R Z5218 u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2119,(R Z6167 u122 122),Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R Z7181 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4812,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1397,Z5456,Z1397,Z1397⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6562,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3250 127),(R Z7311 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,(R (R Z5623 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6836 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7554 u88 88) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5064 u38 38) u102 102),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R Z1918 u102 102),Z5860,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2881,(R (R Z7052 u82 82) u122 122),Z2881,Z2881⟩⟩,⟨⟨Z372,(R Z4733 u76 76),Z372,Z372⟩,⟨Z1277,Z5247,Z1277,Z1277⟩,⟨Z2143,(R (R Z6221 u82 82) u116 116),Z2143,Z2143⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4845 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1414,Z5493,Z1414,Z1414⟩,⟨Z2348,(R Z6663 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R (R Z7396 u116 116) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4936 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1606,(R (R Z5720 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R Z6905 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,(R Z7632 u122 122),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7710,(R u65 Z19 65)⟩,⟨Z922,(R (R Z4987 u76 76) u112 112),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6951 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1095 22),Z5140,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2027,(R Z6047 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2953 113),Z7105,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5288 u112 112),Z1302,Z1302⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6373 u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3196,(R Z7242 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z697,(R Z4879 u112 112),Z697,Z697⟩,⟨(R u85 Z1482 85),(R (R Z5538 u90 90) u112 112),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6748 u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3327,(R Z7512 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7767 u116 116) u122 122),(R u1 Z40 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1788 u36 36),(R (R Z5806 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u102 102),Z6984,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1185 22),Z5176,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6103 u82 82),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2988,Z7159,Z2988,Z2988⟩⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨Z1375,Z5311,Z1375,Z1375⟩,⟨(R u44 Z2243 44),Z6495,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3227,(R Z7276 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z717,(R Z4899 u112 112),Z717,Z717⟩,⟨(R u22 Z1511 22),(R Z5569 u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2511 49),(R Z6795 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R Z7533 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,(R Z5044 u76 76),Z983,Z983⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5835,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z7037 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1201,(R Z5222 u90 90),Z1201,Z1201⟩,⟨Z2130,(R (R Z6179 u82 82) u88 88),Z2130,Z2130⟩,⟨Z3071,(R (R Z7187 u82 82) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R Z4819 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R (R Z7319 u88 88) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4920 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),Z5655,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6880 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3501,(R Z7562 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3761,Z158,Z158⟩,⟨(R u85 Z1064 85),Z5070,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1923,Z5959,Z1923,Z1923⟩,⟨Z2885,(R Z7084 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z378,(R Z4738 u76 76),Z378,Z378⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5259 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2147 44),(R Z6227 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),(R Z7218 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4851,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1429,(R Z5503 u112 112),Z1429,Z1429⟩,⟨Z2355,Z6695,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7493 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4959 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1629,(R (R Z5724 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z6909 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7642 u122 122),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7721,(R u65 Z24 65)⟩,⟨Z935,(R Z4991 u76 76),Z935,Z935⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5793 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 (R u85 Z2739 85) 113),(R (R Z6956 u88 88) u116 116),(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 (R Z1100 u21 21) 22),Z5146,(R u22 (R Z1100 u21 21) 22),(R u22 (R Z1100 u21 21) 22)⟩,⟨Z2038,Z6059,Z2038,Z2038⟩,⟨(R Z2961 u122 122),Z7118,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4766,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R Z5294 u112 112),Z1306,Z1306⟩,⟨Z2189,(R (R Z6390 u88 88) u116 116),Z2189,Z2189⟩,⟨Z3202,(R (R Z7247 u82 82) u122 122),Z3202,Z3202⟩⟩,⟨⟨Z705,Z4886,Z705,Z705⟩,⟨Z1496,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,(R Z7516 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7842 u122 122),(R u1 Z44 1)⟩,⟨Z970,(R (R (R Z5026 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨(R u100 Z1798 100),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6989 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3876,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1189,Z5191,Z1189,Z1189⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨Z3018,(R (R Z7171 u116 116) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z483,Z4802,Z483,Z483⟩,⟨Z1382,(R Z5424 u90 90),Z1382,Z1382⟩,⟨(R u44 Z2249 44),Z6527,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3234 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z721,Z4903,Z721,Z721⟩,⟨(R u22 Z1515 22),(R Z5585 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),(R Z6799 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7538 u88 88) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z987,(R Z5050 u76 76),Z987,Z987⟩,⟨Z1886,Z5844,Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z7042 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z4248,Z349,Z349⟩,⟨Z1236,(R Z5229 u90 90),Z1236,Z1236⟩,⟨Z2135,(R Z6191 u82 82),Z2135,Z2135⟩,⟨(R u44 Z3087 44),(R (R Z7205 u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4825 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1405,(R (R Z5478 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2329,(R Z6599 u122 122),Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R Z7350 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4925 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6887 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R (R Z7566 u88 88) u122 122),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3765,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u85 (R Z1071 u81 81) 85) u86 86),Z5099,(R (R u85 (R Z1071 u81 81) 85) u86 86),(R (R u85 (R Z1071 u81 81) 85) u86 86)⟩,⟨Z1981,Z5991,Z1981,Z1981⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7088 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z386,(R Z4743 u76 76),Z386,Z386⟩,⟨Z1290,Z5263,Z1290,Z1290⟩,⟨(R u44 Z2151 44),Z6246,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3153 127),(R (R Z7226 u82 82) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4856,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5510 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2364,(R (R Z6707 u116 116) u122 122),Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7499 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4964 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1645,Z5732,Z1645,Z1645⟩,⟨(R u113 Z2635 113),(R (R Z6914 u82 82) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7670 u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7687 u122 122),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4973 u76 76) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1656 u88 88),Z5740,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6929 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z180 100),Z3794,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1088 22),(R Z5112 u90 90),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2007,Z6023,Z2007,Z2007⟩,⟨Z2912,(R (R Z7094 u88 88) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),(R Z4748 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1295,(R (R Z5277 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2156,(R Z6290 u122 122),Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R (R Z4870 u38 38) u102 102),Z669,Z669⟩,⟨(R Z1469 u21 21),(R Z5519 u90 90),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,Z6719,Z2380,Z2380⟩,⟨(R Z3316 u112 112),(R Z7504 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7732 u122 122),(R u65 Z32 65)⟩,⟨Z949,(R Z5005 u76 76),Z949,Z949⟩,⟨(R u100 Z1752 100),(R (R Z5799 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u22 Z2757 22),Z6971,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z250 22),Z3848,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u85 Z1167 85),(R (R Z5160 u38 38) u102 102),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6075,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2972,Z7131,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4775 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2231,(R (R Z6399 u88 88) u122 122),Z2231,Z2231⟩,⟨Z3217,(R Z7255 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z710,Z4891,Z710,Z710⟩,⟨Z1504,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1504,Z1504⟩,⟨(R u44 Z2465 44),(R (R Z6763 u82 82) u122 122),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3397,(R Z7522 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z975,(R Z5033 u76 76),Z975,Z975⟩,⟨(R u100 Z1845 100),(R (R Z5816 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),Z7007,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1194 22),Z5214,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2113,Z6155,Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7177 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4809 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R u44 Z2261 44),Z6547,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3247 63),(R Z7308 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1520 22),Z5606,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),(R Z6817 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7550 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5058,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1897,(R Z5857 u112 112),Z1897,Z1897⟩,⟨Z2872,(R Z7049 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z365,(R (R Z4616 u38 38) u102 102),Z365,Z365⟩,⟨Z1261,(R (R Z5238 u38 38) u102 102),Z1261,Z1261⟩,⟨(R u44 Z2140 44),(R Z6207 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7211 u82 82) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4835,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1411,(R Z5490 u112 112),Z1411,Z1411⟩,⟨Z2344,(R Z6643 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3265 63),Z7381,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4933 u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5717 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6901 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3550,(R Z7604 u122 122),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,Z7695,(R u1 Z9 1)⟩,⟨(R u22 Z875 22),(R Z4980 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5749 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6948 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u22 Z1092 22),(R Z5134 u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2016,(R Z6034 u82 82),Z2016,Z2016⟩,⟨(R u49 Z2930 49),Z7098,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z404 u88 88),Z4753,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1299,(R (R Z5282 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2180,(R Z6362 u88 88),Z2180,Z2180⟩,⟨Z3189,(R Z7239 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z692,(R (R Z4874 u38 38) u102 102),Z692,Z692⟩,⟨Z1479,(R Z5529 u90 90),Z1479,Z1479⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6734 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3320,(R (R Z7509 u88 88) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7758 u122 122),(R u1 Z37 1)⟩,⟨Z960,(R Z5010 u76 76),Z960,Z960⟩,⟨Z1765,(R (R (R Z5803 u38 38) u102 102) u112 112),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R Z6981 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5164 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2063 100),Z6095,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2981,(R Z7155 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z459,(R Z4780 u112 112),Z459,Z459⟩,⟨Z1369,(R Z5308 u112 112),Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6482 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3224 u122 122),(R (R Z7269 u82 82) u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z714,Z4896,Z714,Z714⟩,⟨(R u22 Z1508 22),(R Z5566 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2478,Z6777,Z2478,Z2478⟩,⟨Z3420,(R Z7529 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,⟨Z980,(R Z5041 u76 76),Z980,Z980⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5822,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z7034 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4015 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1198 22),Z5219,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2121,(R Z6170 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7184 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4813 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1398,Z5457,Z1398,Z1398⟩,⟨Z2295,Z6563,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7313 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4917 u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1542,Z5635,Z1542,Z1542⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6837,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3496,(R Z7555 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R (R Z1021 u88 88) u116 116),Z5066,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1919 u102 102),(R Z5869 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2882,(R Z7054 u88 88),Z2882,Z2882⟩⟩,⟨⟨Z374,(R Z4734 u76 76),Z374,Z374⟩,⟨Z1280,(R Z5254 u112 112),Z1280,Z1280⟩,⟨Z2144,(R (R Z6222 u82 82) u116 116),Z2144,Z2144⟩,⟨Z3124,(R Z7215 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4846,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1415,(R Z5495 u112 112),Z1415,Z1415⟩,⟨Z2349,Z6667,Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R Z7489 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4952 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1617,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2596 49),(R Z6906 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3563,Z7636,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7715 u116 116),(R u65 Z20 65)⟩,⟨Z925,(R Z4988 u76 76),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5789 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6952 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3826,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u22 Z1096 22),Z5141,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2028,Z6050,Z2028,Z2028⟩,⟨(R u113 Z2955 113),(R Z7106 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,Z5289,Z1303,Z1303⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6375 u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3199,(R Z7244 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z702,Z4880,Z702,Z702⟩,⟨Z1483,(R Z5539 u90 90),Z1483,Z1483⟩,⟨Z2401,(R (R Z6750 u82 82) u88 88),Z2401,Z2401⟩,⟨Z3328,(R Z7513 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7830 u116 116),(R u1 Z41 1)⟩,⟨(R Z966 u81 81),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1789 u36 36),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u86 86),Z6985,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3873,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1186 22),(R Z5179 u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨Z2989,(R Z7162 u122 122),Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4799 u90 90),Z475,Z475⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R u44 Z2245 44),Z6511,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3228 u122 122),(R (R Z7277 u82 82) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z718,(R Z4900 u112 112),Z718,Z718⟩,⟨Z1512,(R Z5571 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2514 49),(R Z6796 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7535 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R Z5045 u76 76),Z984,Z984⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5836,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R (R Z7039 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1202,(R Z5224 u90 90),Z1202,Z1202⟩,⟨Z2131,(R Z6186 u82 82),Z2131,Z2131⟩,⟨(R u44 Z3079 44),(R (R Z7202 u82 82) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4820 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨Z2326,Z6587,Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z7334,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4922 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1550 u86 86),Z5656,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6881 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R (R Z7563 u88 88) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3762,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u85 Z1065 85),Z5071,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1977,(R Z5963 u82 82),Z1977,Z1977⟩,⟨Z2888,(R Z7085 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z379,(R Z4739 u76 76),Z379,Z379⟩,⟨(R (R Z1286 u81 81) u90 90),Z5260,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2148 44),(R (R Z6231 u82 82) u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3140 63),(R Z7220 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4852,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1438,(R Z5504 u112 112),Z1438,Z1438⟩,⟨Z2358,(R Z6699 u122 122),Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7494 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4960 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1630,Z5729,Z1630,Z1630⟩,⟨(R u113 Z2632 113),(R Z6910 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7646,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7722 u122 122),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4993 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5794 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6957 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3832,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u22 (R Z1101 u21 21) 22),Z5147,(R u22 (R Z1101 u21 21) 22),(R u22 (R Z1101 u21 21) 22)⟩,⟨Z2039,Z6062,Z2039,Z2039⟩,⟨Z2966,Z7121,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),Z4767,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5295,Z1307,Z1307⟩,⟨(R u44 Z2191 44),(R (R Z6391 u88 88) u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3203,(R Z7250 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z706,Z4887,Z706,Z706⟩,⟨Z1500,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z7518 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R (R Z7852 u116 116) u122 122),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z5027 u38 38) u76 76) u102 102),Z971,Z971⟩,⟨(R u100 Z1799 100),(R (R (R Z5812 u38 38) u102 102) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6990,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3878,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1190,Z5192,Z1190,Z1190⟩,⟨Z2108,Z6135,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z7172 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,(R (R Z4804 u38 38) u102 102),Z484,Z484⟩,⟨Z1387,(R (R Z5427 u90 90) u112 112),Z1387,Z1387⟩,⟨(R u44 Z2252 44),(R Z6531 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3235 63),(R Z7288 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z722,(R Z4904 u76 76),Z722,Z722⟩,⟨Z1516,(R (R Z5599 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z6802 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R (R Z7545 u88 88) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,(R (R Z5051 u76 76) u112 112),Z988,Z988⟩,⟨(R Z1892 u38 38),(R Z5847 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z7043 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z353,(R (R Z4593 u38 38) u102 102),Z353,Z353⟩,⟨Z1248,(R (R Z5231 u90 90) u112 112),Z1248,Z1248⟩,⟨Z2136,(R Z6195 u82 82),Z2136,Z2136⟩,⟨(R u44 Z3091 44),(R (R Z7206 u82 82) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4827,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1406,(R (R Z5479 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2338,Z6603,Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z7351,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4926 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6889,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z7567,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3767,Z173,Z173⟩,⟨(R (R u85 (R Z1072 u81 81) 85) u86 86),(R Z5103 u90 90),(R (R u85 (R Z1072 u81 81) 85) u86 86),(R (R u85 (R Z1072 u81 81) 85) u86 86)⟩,⟨Z1998,Z5995,Z1998,Z1998⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7089 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z390,(R Z4744 u76 76),Z390,Z390⟩,⟨Z1291,(R Z5264 u112 112),Z1291,Z1291⟩,⟨(R u44 Z2152 44),Z6268,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3154 127),(R Z7227 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4857,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1445 u76 76),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2369 u38 38),(R Z6711 u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3294 127),(R (R Z7500 u88 88) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4966 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1648,(R Z5734 u112 112),Z1648,Z1648⟩,⟨(R u113 Z2636 113),(R Z6915 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z7671,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7690,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1657 u88 88),Z5741,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),Z6930,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3795,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1089 22),(R Z5114 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2009,(R Z6027 u122 122),Z2009,Z2009⟩,⟨(R u49 Z2920 49),Z7095,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z401,(R Z4749 u76 76),Z401,Z401⟩,⟨Z1296,(R (R Z5278 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2167,(R Z6350 u88 88),Z2167,Z2167⟩,⟨Z3175,(R Z7236 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z671,(R (R Z4871 u38 38) u102 102),Z671,Z671⟩,⟨Z1470,(R Z5521 u90 90),Z1470,Z1470⟩,⟨Z2381,Z6720,Z2381,Z2381⟩,⟨Z3317,(R Z7505 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3647,(R Z7751 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z950,(R Z5006 u76 76),Z950,Z950⟩,⟨(R u100 Z1753 100),(R (R Z5800 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u22 Z2762 22),Z6972,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u22 Z255 22),Z3849,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u85 Z1168 85),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6087,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2975,Z7133,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z450 65),Z4776,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z5302,Z1363,Z1363⟩,⟨Z2235,Z6407,Z2235,Z2235⟩,⟨Z3218,(R (R Z7256 u82 82) u122 122),Z3218,Z3218⟩⟩,⟨⟨Z711,Z4892,Z711,Z711⟩,⟨(R u22 Z1505 22),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u44 Z2467 44),(R Z6765 u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3399,(R Z7524 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5034 u76 76),Z976,Z976⟩,⟨(R u100 Z1848 100),(R Z5819 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2815 63),Z7020,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1195 22),Z5215,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2115,(R Z6159 u116 116),Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R Z7178 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4810,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,Z5451,Z1394,Z1394⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6555,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z7309 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4914 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1529,(R (R Z5618 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6826 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R (R Z7551 u88 88) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5059 u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1911,(R Z5858 u112 112),Z1911,Z1911⟩,⟨Z2875,(R (R Z7050 u82 82) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z366,Z4637,Z366,Z366⟩,⟨Z1273,Z5244,Z1273,Z1273⟩,⟨Z2141,(R Z6211 u82 82),Z2141,Z2141⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4836,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1412,Z5491,Z1412,Z1412⟩,⟨Z2345,Z6647,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7392 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4934 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5718 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R Z6903 u82 82) u88 88),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3551,(R Z7617 u122 122),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7696 u122 122),(R u1 Z12 1)⟩,⟨Z888,(R (R (R Z4982 u38 38) u76 76) u102 102),Z888,Z888⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5750,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6949 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1093 22),Z5137,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2024,(R Z6035 u82 82),Z2024,Z2024⟩,⟨(R u49 Z2932 49),Z7100,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4754 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1300,(R (R Z5283 u38 38) u102 102),Z1300,Z1300⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6363 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3194,(R Z7240 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z694,(R (R Z4875 u38 38) u102 102),Z694,Z694⟩,⟨Z1480,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1480,Z1480⟩,⟨(R (R Z2396 u102 102) u112 112),Z6735,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3324,(R Z7510 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7765 u122 122),(R u1 Z38 1)⟩,⟨Z961,(R Z5011 u76 76),Z961,Z961⟩,⟨(R Z1786 u36 36),(R (R Z5804 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,Z6982,Z2781,Z2781⟩⟩,⟨⟨Z275,Z3861,Z275,Z275⟩,⟨(R u22 Z1183 22),(R Z5174 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2066,(R Z6098 u122 122),Z2066,Z2066⟩,⟨Z2984,Z7156,Z2984,Z2984⟩⟩,⟨⟨Z465,Z4781,Z465,Z465⟩,⟨Z1370,(R Z5309 u112 112),Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R Z6483 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3225 u122 122),(R Z7270 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z715,Z4897,Z715,Z715⟩,⟨(R u22 Z1509 22),(R Z5567 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2509 49),(R Z6793 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z7530 u88 88) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z981,(R Z5042 u76 76),Z981,Z981⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5824 u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z2840 127),(R (R Z7035 u116 116) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1199,Z5220,Z1199,Z1199⟩,⟨Z2122,(R Z6171 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4815 u90 90),Z512,Z512⟩,⟨Z1399,Z5458,Z1399,Z1399⟩,⟨Z2300,(R Z6567 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4918 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5650,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,(R Z6845 u116 116),Z2541,Z2541⟩,⟨Z3498,(R (R Z7556 u88 88) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5067,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1920 u102 102),Z5872,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2883,(R Z7082 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z376,(R Z4736 u76 76),Z376,Z376⟩,⟨(R (R Z1282 u81 81) u90 90),Z5255,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2145,(R (R Z6223 u82 82) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3126 63),(R Z7216 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4847,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1425,Z5496,Z1425,Z1425⟩,⟨Z2351,(R Z6671 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R Z7490 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4955 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1627,(R (R Z5722 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u49 Z2597 49),(R Z6907 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,(R Z7640 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7716,(R u65 Z21 65)⟩,⟨Z926,(R Z4989 u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u85 Z2733 85) 113),(R Z6953 u88 88),(R u113 (R u85 Z2733 85) 113),(R u113 (R u85 Z2733 85) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 (R Z1097 u21 21) 22),(R Z5144 u112 112),(R u22 (R Z1097 u21 21) 22),(R u22 (R Z1097 u21 21) 22)⟩,⟨Z2029,Z6051,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7107,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4764 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,Z5290,Z1304,Z1304⟩,⟨(R Z2187 u122 122),(R Z6378 u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3200,(R (R Z7245 u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z703,Z4881,Z703,Z703⟩,⟨(R u85 Z1490 85),(R Z5540 u90 90),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6751 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z7514 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7831 u116 116) u122 122),(R u1 Z42 1)⟩,⟨(R Z967 u81 81),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z1796 100),(R (R Z5809 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6986,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3874,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,Z5185,Z1187,Z1187⟩,⟨Z2104,(R Z6114 u88 88),Z2104,Z2104⟩,⟨Z2990,(R Z7169 u122 122),Z2990,Z2990⟩⟩,⟨⟨Z478,Z4800,Z478,Z478⟩,⟨Z1377,(R Z5418 u90 90),Z1377,Z1377⟩,⟨(R u44 Z2246 44),Z6519,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3229 u122 122),(R Z7279 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z719,Z4901,Z719,Z719⟩,⟨Z1513,(R (R Z5573 u90 90) u112 112),Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R Z6797 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,(R (R Z7536 u88 88) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3727,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,(R (R Z5047 u76 76) u112 112),Z985,Z985⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5839 u112 112),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7040 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1207,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1207,Z1207⟩,⟨Z2133,(R Z6187 u82 82),Z2133,Z2133⟩,⟨(R u44 Z3085 44),(R (R Z7203 u82 82) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4822 u90 90) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R (R Z5474 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2327,(R Z6591 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R Z7340 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4923 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5659 u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R (R Z6882 u116 116) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7564 u88 88) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3763,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1069 85),Z5072,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1978,(R Z5973 u88 88),Z1978,Z1978⟩,⟨Z2899,(R Z7086 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z380,(R Z4740 u76 76),Z380,Z380⟩,⟨(R Z1287 u81 81),Z5261,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2149 44),(R Z6238 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4853,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5506,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2360,(R Z6703 u116 116),Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R Z7497 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4962 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1631,Z5730,Z1631,Z1631⟩,⟨(R u113 Z2633 113),(R Z6911 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z7650,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7729 u122 122),(R u65 Z27 65)⟩,⟨Z941,(R Z4996 u76 76),Z941,Z941⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5796 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R (R Z6958 u88 88) u122 122),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5157 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2040,Z6063,Z2040,Z2040⟩,⟨Z2968,Z7124,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1308,Z5296,Z1308,Z1308⟩,⟨(R u44 Z2197 44),(R Z6394 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3211,(R Z7251 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z707,Z4888,Z707,Z707⟩,⟨Z1501,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6757 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R (R Z7519 u88 88) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R (R (R Z5028 u38 38) u76 76) u102 102),Z972,Z972⟩,⟨(R u100 Z1800 100),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,(R Z6991 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1191,(R Z5208 u90 90),Z1191,Z1191⟩,⟨Z2109,Z6139,Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z492,Z4805,Z492,Z492⟩,⟨Z1389,(R Z5428 u90 90),Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z6535,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3237 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,(R (R Z4907 u76 76) u90 90),Z723,Z723⟩,⟨(R u22 Z1517 22),Z5600,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2526 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R Z7546 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z5052 u76 76) u112 112),Z989,Z989⟩,⟨(R Z1893 u38 38),(R Z5848 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R Z7044 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z356,(R (R Z4595 u38 38) u102 102),Z356,Z356⟩,⟨Z1256,(R Z5232 u90 90),Z1256,Z1256⟩,⟨(R u44 Z2137 44),(R Z6196 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3093,(R (R Z7207 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4829 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,Z5481,Z1407,Z1407⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z7359 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5694 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6890,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R Z7577 u122 122),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3773,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u86 86),(R Z5104 u90 90),(R (R u85 (R Z1074 u81 81) 85) u86 86),(R (R u85 (R Z1074 u81 81) 85) u86 86)⟩,⟨Z2002,Z6007,Z2002,Z2002⟩,⟨(R Z2909 u88 88),(R Z7091 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z392,(R Z4745 u76 76),Z392,Z392⟩,⟨Z1292,Z5265,Z1292,Z1292⟩,⟨Z2153,Z6270,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z7228 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4858,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5514 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2371,Z6713,Z2371,Z2371⟩,⟨(R u127 Z3295 127),(R Z7501 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4968 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5735,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2645 u116 116),(R (R Z6916 u82 82) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R Z7672 u122 122),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7691,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4976 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5747 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6946 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3797,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1090 22),Z5127,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2010,Z6030,Z2010,Z2010⟩,⟨(R u49 Z2921 49),Z7096,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4750 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1297,(R (R Z5279 u38 38) u102 102),Z1297,Z1297⟩,⟨Z2169,(R Z6354 u88 88),Z2169,Z2169⟩,⟨Z3177,(R (R Z7237 u82 82) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z676,(R (R (R Z4872 u38 38) u102 102) u112 112),Z676,Z676⟩,⟨(R Z1471 u21 21),(R Z5525 u90 90),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2384,Z6729,Z2384,Z2384⟩,⟨Z3318,(R Z7506 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7752,Z35⟩,⟨Z951,(R (R Z5008 u76 76) u112 112),Z951,Z951⟩,⟨(R u100 Z1754 100),(R (R Z5801 u38 38) u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u22 Z2766 22),(R Z6979 u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3854,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u85 Z1171 85),(R (R Z5162 u38 38) u102 102),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6091 u116 116),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2977,(R Z7136 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z4777,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5304,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R Z6439 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,(R Z7263 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z712,Z4893,Z712,Z712⟩,⟨Z1506,(R (R Z5562 u90 90) u112 112),Z1506,Z1506⟩,⟨(R u44 Z2471 44),Z6768,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3417,(R Z7527 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R (R Z5038 u76 76) u112 112),Z977,Z977⟩,⟨(R u100 Z1851 100),Z5820,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2826 63),Z7032,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1196 22),Z5216,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2116,Z6163,Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R Z7180 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4811,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1395,(R (R Z5455 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6559 u116 116),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R Z7310 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4915 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1530,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R Z7553 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5062,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1912,(R Z5859 u112 112),Z1912,Z1912⟩,⟨Z2878,(R Z7051 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z369,Z4724,Z369,Z369⟩,⟨Z1274,Z5245,Z1274,Z1274⟩,⟨Z2142,(R Z6219 u82 82),Z2142,Z2142⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7213 u82 82) u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z586,Z4842,Z586,Z586⟩,⟨Z1413,Z5492,Z1413,Z1413⟩,⟨Z2347,Z6659,Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7395 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,(R Z4935 u76 76),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5719 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6904 u82 82),Z2594,Z2594⟩,⟨Z3553,(R (R Z7631 u116 116) u122 122),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7703,(R u1 Z18 1)⟩,⟨Z917,(R Z4985 u76 76),Z917,Z917⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5751,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6950 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1094 22),(R (R Z5139 u38 38) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2025,(R Z6046 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R Z7104 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4761,Z406,Z406⟩,⟨Z1301,(R (R Z5284 u38 38) u102 102),Z1301,Z1301⟩,⟨(R Z2184 u108 108),(R Z6371 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3195,(R Z7241 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z695,Z4876,Z695,Z695⟩,⟨(R u85 Z1481 85),(R Z5535 u90 90),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6747 u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3325,(R (R Z7511 u88 88) u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7766 u116 116),(R u1 Z39 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1787 u36 36),(R (R Z5805 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2790,Z6983,Z2790,Z2790⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨(R u22 Z1184 22),Z5175,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u100 Z2075 100),(R Z6099 u122 122),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2986,(R Z7157 u122 122),Z2986,Z2986⟩⟩,⟨⟨Z471,Z4782,Z471,Z471⟩,⟨Z1371,Z5310,Z1371,Z1371⟩,⟨Z2241,(R Z6490 u122 122),Z2241,Z2241⟩,⟨(R Z3226 u122 122),(R (R Z7275 u82 82) u116 116),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z716,(R Z4898 u112 112),Z716,Z716⟩,⟨Z1510,(R (R Z5568 u90 90) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R Z6794 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R Z7532 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,(R (R Z5043 u76 76) u112 112),Z982,Z982⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5833 u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u127 Z2841 127),(R Z7036 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4056 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨Z2125,(R (R Z6178 u82 82) u88 88),Z2125,Z2125⟩,⟨Z3068,(R Z7186 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R Z5460 u112 112),Z1400,Z1400⟩,⟨Z2305,Z6571,Z2305,Z2305⟩,⟨(R u127 Z3253 127),(R Z7318 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4919 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5654 u38 38) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6866 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R (R Z7561 u88 88) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z153,Z3760,Z153,Z153⟩,⟨(R u85 Z1063 85),(R Z5069 u112 112),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R Z1922 u102 102),Z5955,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2884,(R Z7083 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z377,(R (R Z4737 u76 76) u90 90),Z377,Z377⟩,⟨(R (R Z1283 u81 81) u90 90),Z5256,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2146,(R Z6226 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R Z7217 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4850 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨Z2352,(R Z6691 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3271 63),(R Z7491 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1628,(R (R Z5723 u38 38) u102 102),Z1628,Z1628⟩,⟨(R u49 Z2598 49),(R Z6908 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3574,Z7641,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7717 u122 122),(R u65 Z23 65)⟩,⟨Z934,(R Z4990 u76 76),Z934,Z934⟩,⟨Z1712,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z6955 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3830,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u22 (R Z1098 u21 21) 22),Z5145,(R u22 (R Z1098 u21 21) 22),(R u22 (R Z1098 u21 21) 22)⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7117 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,Z5292,Z1305,Z1305⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6386 u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3201,(R Z7246 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z704,(R Z4885 u112 112),Z704,Z704⟩,⟨(R u85 Z1491 85),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7515 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R Z7839 u122 122),(R u1 Z43 1)⟩,⟨(R Z969 u81 81),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u100 Z1797 100),(R (R Z5810 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6988,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3875,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1188,Z5190,Z1188,Z1188⟩,⟨Z2105,(R Z6115 u88 88),Z2105,Z2105⟩,⟨Z2991,(R Z7170 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z481,Z4801,Z481,Z481⟩,⟨Z1381,(R Z5420 u90 90),Z1381,Z1381⟩,⟨(R u44 Z2248 44),(R Z6523 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3232 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z720,Z4902,Z720,Z720⟩,⟨(R u22 Z1514 22),(R (R Z5581 u90 90) u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2518 49),(R Z6798 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7537 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R Z5048 u76 76),Z986,Z986⟩,⟨Z1871,Z5840,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7041 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,(R Z5228 u90 90),Z1235,Z1235⟩,⟨Z2134,(R Z6190 u82 82),Z2134,Z2134⟩,⟨Z3086,(R (R Z7204 u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4823 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1404,Z1404⟩,⟨Z2328,Z6595,Z2328,Z2328⟩,⟨(R u127 Z3258 127),Z7343,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4924 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5661,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),(R Z6884 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3764,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R u85 (R Z1070 u81 81) 85) u86 86),Z5095,(R (R u85 (R Z1070 u81 81) 85) u86 86),(R (R u85 (R Z1070 u81 81) 85) u86 86)⟩,⟨Z1980,(R Z5975 u88 88),Z1980,Z1980⟩,⟨(R Z2906 u116 116),(R Z7087 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z383,(R (R (R Z4742 u38 38) u76 76) u102 102),Z383,Z383⟩,⟨Z1289,Z5262,Z1289,Z1289⟩,⟨(R u44 Z2150 44),Z6242,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3152 127),(R Z7225 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4855 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5507,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2361,(R (R Z6706 u116 116) u122 122),Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4963 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,Z5731,Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R Z6913 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3586,(R Z7651 u122 122),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7730 u116 116),(R u65 Z28 65)⟩,⟨Z943,(R (R (R Z5003 u38 38) u76 76) u102 102),Z943,Z943⟩,⟨(R Z1736 u36 36),(R (R Z5797 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 (R u85 Z2745 85) 113),Z6960,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3843,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1153 u21 21),(R (R Z5158 u38 38) u102 102),(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨Z2050,Z6067,Z2050,Z2050⟩,⟨Z2969,Z7126,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z446 65),(R Z4770 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,(R Z5299 u112 112),Z1310,Z1310⟩,⟨Z2229,(R Z6395 u88 88),Z2229,Z2229⟩,⟨Z3212,(R Z7253 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z708,Z4889,Z708,Z708⟩,⟨(R u22 Z1502 22),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6761 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R Z7520 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5029 u76 76),Z973,Z973⟩,⟨Z1808,(R (R Z5814 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u63 Z2808 63),Z6997,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1192,Z5211,Z1192,Z1192⟩,⟨Z2110,Z6143,Z2110,Z2110⟩,⟨(R u127 Z3049 127),(R Z7175 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨Z1390,Z5436,Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6539,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3238 63),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4908 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1518 22),(R Z5604 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2527 113),(R Z6804 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7548 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R (R Z5053 u76 76) u112 112),Z990,Z990⟩,⟨(R Z1894 u38 38),Z5850,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,(R Z7046 u82 82),Z2860,Z2860⟩⟩,⟨⟨Z359,(R (R Z4600 u38 38) u102 102),Z359,Z359⟩,⟨Z1259,(R Z5234 u90 90),Z1259,Z1259⟩,⟨(R u44 Z2138 44),(R Z6199 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7208 u82 82) u88 88),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z579,Z4831,Z579,Z579⟩,⟨Z1408,(R Z5484 u112 112),Z1408,Z1408⟩,⟨Z2342,(R Z6619 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z7374 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4930 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5704 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6899,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3543,(R Z7587 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3774,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2004,Z6015,Z2004,Z2004⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7092 u88 88) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z394,(R Z4746 u76 76),Z394,Z394⟩,⟨Z1293,Z5266,Z1293,Z1293⟩,⟨Z2154,(R Z6282 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R Z7229 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4868 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5517 u90 90) u112 112),Z1447,Z1447⟩,⟨(R Z2372 u38 38),(R Z6714 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3297 127),(R Z7502 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),Z5736,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,(R Z6918 u88 88),Z2665,Z2665⟩,⟨Z3595,(R Z7677 u122 122),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35551 ok35551)
