import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 936842186350706730) (lf 90117)) (node (lf 8486322024707362447522) (lf 1116998268757737488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712325) (lf 9298140914424935563348) (lf 1712325) (lf 1712325)) (node (lf 1925291) (lf 7231862342004387381256) (lf 1925291) (lf 1925291))) (node (node (lf 11476770955) (lf 3506559) (lf 909830483788480572) (lf 11476770955)) (node (lf 11611234445) (lf 981870488190664732) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 1004392886789505044) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843716) (lf 1135014320159031342) (lf 8117504252211544850506) (lf 1243039678521843716)) (node (lf 66524816023593) (lf 864785693971841068) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 882810541734133802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980353213) (lf 846758097833099284) (lf 16980353213) (lf 16980353213))) (node (node (lf 778273) (lf 138549404860528) (lf 778273) (lf 778273)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 942181) (lf 114362027737158) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 936838887815708708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3490139) (lf 97862441025586) (lf 1204363)) (node (lf 57727112224777) (lf 119854284357648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978771065200842) (lf 1117012562409291866) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7449960527) (lf 936823494652919816) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049483) (lf 117660831105040) (lf 1044938474623008828) (lf 95118293049483)) (node (lf 3154485289) (lf 119858042454056) (lf 3154485289) (lf 3154485289)) (node (lf 121510330785989) (lf 122605479329812) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305946681) (lf 846753700457709580) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 100066497790006) (lf 1044950569250914386) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1008900882047959084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861204) (lf 936853737799548978) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023647) (lf 882786895523250196) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 864783491727163408) (lf 1826959) (lf 1826959)) (node (lf 5839052807) (lf 138555109113976) (lf 5839052807) (lf 5839052807)) (node (lf 1990891) (lf 111056580591679) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 936838887815823396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 990899676335603768) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 774704905331245084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 74773166751752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 74772696842248) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 107212853608476) (lf 8117504248913009967172) (lf 13892706443)) (node (lf 4362412049) (lf 8043735271623384268840) (lf 4362412049) (lf 4362412049)) (node (lf 1761367) (lf 90164651614244) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 909804096448970764) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 981897981551394894) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187757) (lf 7822284274044454305838) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218653) (lf 1004410481660166204) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 7748569341049868779540) (lf 8657838145) (lf 8657838145))) (node (node (lf 352291) (lf 94565516541968) (lf 352291) (lf 352291)) (node (lf 7047159877) (lf 963875880890449984) (lf 7047159877) (lf 7047159877)) (node (lf 1876133) (lf 1099000918584492112) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 8560280132286187012132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 1044949469739221048) (lf 10134560903)) (node (lf 1417261) (lf 837755300114546716) (lf 1417261) (lf 1417261)) (node (lf 133605092925651) (lf 1004410478438940684) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 7674512144379207122956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570453523) (lf 94568939651116) (lf 945870276460675142) (lf 5570453523)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1099000915631702052) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619388) (lf 7674584206371291693076) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736280076) (lf 1008923977362178134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 12214730806) (lf 516151) (lf 516151)) (node (lf 53332555800657) (lf 936856487451033668) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490055) (lf 7674593222366639472676) (lf 3490055) (lf 3490055))) (node (node (lf 8412490009117514285188) (lf 14630469648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698537163) (lf 8265105228598277226574) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915945) (lf 1098999268176199772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 936839987864404006) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3227987) (lf 9002947950159027896362) (lf 155655)) (node (lf 1384489) (lf 1008919572671741968) (lf 1384489) (lf 1384489)) (node (lf 1810629) (lf 1117009263874408532) (lf 1810629) (lf 1810629)) (node (lf 15772246187) (lf 8117306057544056471560) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 92369915805712) (lf 1044938474622861372) (lf 11476885643)) (node (lf 12684992653) (lf 1134992876326748188) (lf 12684992653) (lf 12684992653)) (node (lf 46734814781461) (lf 1004400583371014164) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 9002776796880513089548) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 13826023502) (lf 1044946171204403274) (lf 10537312389)) (node (lf 1405189058732695592) (lf 927836088755142700) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956382669815962) (lf 1004413778987139114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 945837291111645204) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 10469212176) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 14227996756) (lf 1663171) (lf 1663171)) (node (lf 876579) (lf 12818513990) (lf 876579) (lf 876579)) (node (lf 3359007) (lf 1044925280483213348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 8560226096787239862322) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1117015860944044048) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770998050958) (lf 122607492390962) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 846751501434454024) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 10939662352) (lf 909834881834991684) (lf 10537246853)) (node (lf 4362461225) (lf 819747498674798632) (lf 4362461225) (lf 4362461225)) (node (lf 117112149942421) (lf 1099000914557960212) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 8560136003903971360780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 87970997764232) (lf 981891933633462330) (lf 9003056058540317540434) (lf 87970997764232)) (node (lf 1548349) (lf 1135001672419770412) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1004423675128807474) (lf 15101305051) (lf 15101305051)) (node (lf 1827007) (lf 8117450179329202356244) (lf 1827007) (lf 1827007))) (node (node (lf 6509830173) (lf 1008898681950502928) (lf 6509830173) (lf 6509830173)) (node (lf 5973270597) (lf 864793390553235514) (lf 5973270597) (lf 5973270597)) (node (lf 7852597349) (lf 1044946177043005514) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 1098968476817080356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 114354578571320) (lf 11074117765)) (node (lf 96218878664843) (lf 783712104586002460) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 1004384090159480844) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7674755336560062316552) (lf 16443662515) (lf 16443662515))) (node (node (lf 927837190347636870) (lf 13087604776) (lf 8117513256112264724548) (lf 927837190347636870)) (node (lf 1466419) (lf 8265105207707556298792) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1004413778584485924) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980598971) (lf 8560226075896518934540) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 113262784806990) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 9150449847353957941294) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 1004417078730031164) (lf 16980353181) (lf 16980353181)) (node (lf 17249018081) (lf 9002947938064399990804) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 864786790262095888) (lf 1400995) (lf 1400995)) (node (lf 5973352457) (lf 9298140903429819285568) (lf 5973352457) (lf 5973352457)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1044926379994841126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 747680011046158471) (lf 3187075) (lf 1098993765584617528) (lf 747680011046158471)) (node (lf 33538124898341) (lf 9298023790048298139676) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 936853735249412108) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 738667308461096972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 11678277678) (lf 1098992666072973382) (lf 14161191059)) (node (lf 65424767508519) (lf 119858310889516) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967257) (lf 122606687027238) (lf 8120967257) (lf 8120967257)) (node (lf 14020102025498824769596) (lf 7231871355800711905300) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 138550948364346) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 107758045659199) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195149) (lf 6936741473815424745508) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 16912449552) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108541542568) (lf 630578718380752904) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457353) (lf 9002956955159259398182) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 882803388063350834) (lf 1106053)) (node (lf 3825541159) (lf 1008922871206674448) (lf 3825541159) (lf 3825541159)) (node (lf 990906280788394124) (lf 981902374027870294) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2072805) (lf 747672310840082440) (lf 2072805) (lf 2072805))) (node (node (lf 1155085) (lf 1597456) (lf 7748569363040101335100) (lf 1155085)) (node (lf 7449468967) (lf 774711502401011752) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 105013293137940) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 882782497342423052) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 15033983072) (lf 9002956978249003581520) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 9150539918246993887276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 122606955724842) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 846758098504220692) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 981870486713761808) (lf 1269911) (lf 1269911)) (node (lf 5704818693) (lf 138552827412566) (lf 5704818693) (lf 5704818693)) (node (lf 1925349) (lf 122610311200838) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 7674692301558441803812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 936852081955274808) (lf 4630585349)) (node (lf 92919873962120) (lf 92369446043676) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436465169) (lf 882810539452432392) (lf 5436465169) (lf 5436465169)) (node (lf 1076488969238724782) (lf 8560136001704948105224) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140973575) (lf 878296495806578716) (lf 1044942872669372484) (lf 1140973575)) (node (lf 7583834159) (lf 7822284270745919422504) (lf 7583834159) (lf 7583834159)) (node (lf 134705007206549) (lf 860285396368900132) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284712) (lf 882782498684698636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10738647176) (lf 1135014320964337722) (lf 10738647176) (lf 10738647176)) (node (lf 68723570860077) (lf 113261375242286) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 14965850168) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 936830091722801172) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 783720896249823248) (lf 1319069) (lf 1319069)) (node (lf 7047094343) (lf 7822347334334842257472) (lf 7047094343) (lf 7047094343)) (node (lf 7852564517) (lf 1004418179583852624) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 936838888352776228) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3441009) (lf 127550328717368) (lf 1105927)) (node (lf 102816082649227) (lf 113260167282716) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 860280996711710732) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 8560226073697495678984) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957261) (lf 963877533915988008) (lf 1044942872669519940) (lf 5435957261)) (node (lf 133603213631667) (lf 1116985074618597416) (lf 133603213631667) (lf 133603213631667)) (node (lf 122060220809366) (lf 945860936114782244) (lf 122060220809366) (lf 122060220809366)) (node (lf 16846250171) (lf 990868890010189836) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 981901280086278228) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905906333) (lf 954858786031042606) (lf 139100905906333) (lf 139100905906333)) (node (lf 778331) (lf 1044940129527726140) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 990873288056700948) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923201055662114) (lf 95665028186128) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12101532535098593280008) (lf 1135012667536048192) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 6912794663) (lf 122610311200856) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7748515307749944885286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 1044956066809086008) (lf 11342520453)) (node (lf 3020201997) (lf 7896161312436369653788) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 105012756414476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 7674584201973245181964) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 120952453791814) (lf 14161436819)) (node (lf 855784546461073558) (lf 138550008840236) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 67626206978131) (lf 105014501097510) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598973) (lf 9002758786880050085908) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730829) (lf 119859854573658) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362543137) (lf 119859653066816) (lf 4362543137) (lf 4362543137)) (node (lf 141302345375905) (lf 990899682979577924) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 9002776810074652622884) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 1116992771199516688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712331) (lf 1117005965339525198) (lf 1712331) (lf 1712331)) (node (lf 1925227) (lf 8117197971152999383048) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 7231970447087142141994) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 7748515314347014651954) (lf 1597573)) (node (lf 2751766537) (lf 981902372551442448) (lf 2751766537) (lf 2751766537)) (node (lf 44535523139599) (lf 9298167937122211463254) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554170441900) (lf 7231925392399170682888) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 9887652990688889487364) (lf 107215269134352) (lf 9002947960054632546364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 100066832859176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 1004417076045676564) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393785) (lf 76971719983116) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237127) (lf 864791194952532022) (lf 8560280156475442823248) (lf 1237127)) (node (lf 103916399583387) (lf 9150548925446248644652) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 882810542271004722) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 846758099712180244) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 774711497837576208) (lf 1237135) (lf 1237135)) (node (lf 5839118407) (lf 136354475212896) (lf 5839118407) (lf 5839118407)) (node (lf 1925351) (lf 134155384815686) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 7674728330355460833316) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 107756837699640) (lf 2483200005)) (node (lf 127554691563656) (lf 94568469331996) (lf 127554691563656) (lf 127554691563656)) (node (lf 7584096337) (lf 122604673875976) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 882780299661443080) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 954870333855924252) (lf 909834882774548548) (lf 3154239495)) (node (lf 7583670313) (lf 9298023796645367906344) (lf 7583670313) (lf 7583670313)) (node (lf 1098999269653364884) (lf 860290893927120932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200461544) (lf 76971720097804) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 6107144219) (lf 105564055928896) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 138550143057966) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 12818513976) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 1098959680724058132) (lf 8658034785) (lf 8658034785))) (node (node (lf 1843361) (lf 927836086473162768) (lf 1843361) (lf 1843361)) (node (lf 7047012361) (lf 8265096213702441074752) (lf 7047012361) (lf 7047012361)) (node (lf 15638241477) (lf 990906280049344592) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 945846087607533604) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 990902974870536248) (lf 4764917767)) (node (lf 8633913991695816810658) (lf 123155772080156) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 122604942196748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 8560280116893024223240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 13087637548) (lf 936859778536783942) (lf 3422724115)) (node (lf 1089973376620322978) (lf 8264925065921484406828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973401685) (lf 990896932388569124) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084829) (lf 6567779561946705330196) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 116561319690324) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429847708) (lf 1135002771931398190) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827035) (lf 107758515437636) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 12482723856) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175256455500754599946) (lf 954876378217087054) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911015) (lf 134148203995224) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 91265371258918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033271307) (lf 3383707) (lf 882808886963765308) (lf 5033271307)) (node (lf 95119232770189) (lf 9150539909450900865052) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076883) (lf 1044957718492545036) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 6936723446222775697420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046450943836164) (lf 963877534318641198) (lf 1098999263142838342) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 122606687289382) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050813) (lf 7231925398996240449556) (lf 17249050813) (lf 17249050813))) (node (node (lf 8117414157133615939724) (lf 1117015865977405536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 138551351017536) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005126304) (lf 1044957722250641476) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227925) (lf 7674647265562168016932) (lf 3227925) (lf 3227925))) (node (node (lf 100616656707719) (lf 963875879145439248) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810635) (lf 9298122900026426048596) (lf 1810635) (lf 1810635)) (node (lf 13355992209000575352874) (lf 9002677715489687502856) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3359055) (lf 882798990151155754) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 93464394514474) (lf 155653)) (node (lf 8486285992611741450374) (lf 1135012667535654928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810641) (lf 1008922872280514644) (lf 1810641) (lf 1810641)) (node (lf 16040943819) (lf 738665110377365512) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 1597475) (lf 936852081955356732) (lf 13624254603)) (node (lf 103915460010125) (lf 9298140883638609985564) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327672045651) (lf 860278798225293332) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 13087719478) (lf 9002947967751213940810) (lf 10537312403)) (node (lf 1405158271937331240) (lf 9150449846254446313516) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8191345281055680184474) (lf 1004410480452206634) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 882786895388934164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 138551552344176) (lf 188431) (lf 188431)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 876647) (lf 122609505796166) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 945846087204667428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539291) (lf 1098976173398474802) (lf 1597579)) (node (lf 3825541129) (lf 1117012562409111568) (lf 3825541129) (lf 3825541129)) (node (lf 999913480378728590) (lf 1135026961187209306) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7449927759) (lf 74772696727560) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246859) (lf 119859854393360) (lf 1098981670956761148) (lf 10537246859)) (node (lf 4362461229) (lf 123156577386536) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206611) (lf 1004423673115541524) (lf 134705007206611) (lf 134705007206611)) (node (lf 66527500640313) (lf 7674692288364302270476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 927848738104918074) (lf 1098993765584666706) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 9150593961442522431532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 1004418177570586674) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023615) (lf 7674728321559367811092) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 927833887449874448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 864791191529979958) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 111063492919370) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 945846087204782116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3260771) (lf 1044942872669356088) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 9297933718055750565916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206735) (lf 1004423672310235144) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 990866690986786824) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 7583834153) (lf 8265096200508301541416) (lf 7583834153) (lf 7583834153)) (node (lf 48934106587207) (lf 105014366879780) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 7748569336651822268428) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 1008919577168183374) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 7896071250339426730030) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980353237) (lf 122608163536956) (lf 16980353237) (lf 16980353237)) (node (lf 17249050873) (lf 936830092259754004) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 1116987273641295888) (lf 417827) (lf 417827)) (node (lf 5973254153) (lf 9150548936441364922432) (lf 5973254153) (lf 5973254153)) (node (lf 16443547845) (lf 115461539430482) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 91264163184678) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1098992666072973368) (lf 11208302727)) (node (lf 3020251173) (lf 7822284264148849655836) (lf 3020251173) (lf 3020251173)) (node (lf 133605361361107) (lf 105012756267020) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 666609716570521612) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10134659219) (lf 107213927350316) (lf 114355115524166) (lf 10134659219)) (node (lf 31339772796967) (lf 102266124582956) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 860280998456541222) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658288700) (lf 738671708655091732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 117658683834454) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 138550679928886) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537232) (lf 1004417079266902084) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211529) (lf 747687704002871332) (lf 3211529) (lf 3211529))) (node (node (lf 1026913085091496068) (lf 15033171984) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772278987) (lf 963883577471844430) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 1099000919389798492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 8117504232420335550502) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 990885382684606506) (lf 155659)) (node (lf 2751782949) (lf 113257214492688) (lf 2751782949) (lf 2751782949)) (node (lf 14832672909) (lf 1135023662652325972) (lf 14832672909) (lf 14832672909)) (node (lf 2072811) (lf 8560027915313891016712) (lf 2072811) (lf 2072811))) (node (node (lf 13624369291) (lf 107213926793232) (lf 7674755365147364638780) (lf 13624369291)) (node (lf 846771849111306380) (lf 6420241649148895789096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 1004406080929234964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 7231925394598193938444) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 14228676692) (lf 1098989367538155594) (lf 14295474325)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 936853737262678058) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 81369766494228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 837755296490422288) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 138552693194836) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 6376063046) (lf 942115) (lf 942115)) (node (lf 3408159) (lf 1098968476816965668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3293533) (lf 945853784188928050) (lf 1089541)) (node (lf 128104447402149) (lf 1135030259721961488) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 14965850175) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7674692286165279014920) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 13087146000) (lf 936856480001867844) (lf 11610988677)) (node (lf 3154452497) (lf 7084387486198430908456) (lf 3154452497) (lf 3154452497)) (node (lf 134704470319253) (lf 860278799299035172) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 882782497476739084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970997764232) (lf 1008913531397734458) (lf 1044956066809086040) (lf 87970997764232)) (node (lf 35738222026797) (lf 100067235512366) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 1044957721042681906) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 8560172037099036901396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 92366493253648) (lf 4362346513) (lf 4362346513)) (node (lf 7047012421) (lf 8043735281518988918842) (lf 7047012421) (lf 7047012421)) (node (lf 7047258181) (lf 1044957722653294666) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 7674755351953225105444) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 115454224416824) (lf 11074183301)) (node (lf 129204361732267) (lf 100066027552796) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834460741651) (lf 860277698176778252) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 7748569334452799012872) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 864783498371137576) (lf 8560235113882099269700) (lf 1140973581)) (node (lf 11289920815357227327522) (lf 9150548923247225389096) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038939215151126) (lf 936853736860024868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 9002947933666353479692) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 14698111115) (lf 14698111115)) (node (lf 106115557073053) (lf 9298023799943902789678) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298167940976811344028) (lf 1004418178241675324) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018049) (lf 945837291514511380) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 954858784151683088) (lf 1466531) (lf 1466531)) (node (lf 7047094281) (lf 1008911877164236864) (lf 7047094281) (lf 7047094281)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 7674692302657953431590) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3219847) (lf 120952453791800) (lf 1122313)) (node (lf 24741897609229) (lf 8043708243428550230044) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361344659) (lf 1004417075508805644) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 6936714439023520940044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 13087653934) (lf 115454627168326) (lf 12013723795)) (node (lf 65424767508503) (lf 123156845821996) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900407449987498068) (lf 860290894061338662) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599029) (lf 7674593213570546450452) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386137229) (lf 1008926174237950042) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 113262583201856) (lf 1564847) (lf 1564847)) (node (lf 106390194929471083827036192) (lf 107764958036036) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3244301) (lf 765702101304426532) (lf 3244301) (lf 3244301))) (node (node (lf 88858040197222780681601030) (lf 864791188308672528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1008919573745631310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 6936606350433440595976) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490121) (lf 990883183661350950) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 7674692309255023198258) (lf 1138821)) (node (lf 2751782921) (lf 116555749425168) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 16980418733) (lf 8560036922513145774088) (lf 16980418733) (lf 16980418733))) (node (node (lf 24740957921293) (lf 107214597963792) (lf 936852082492309564) (lf 24740957921293)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 122605479182356) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 76970512023564) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1335408) (lf 990906273405534288) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8043744281021662281772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1044940128319766570) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 7453331363877431509012) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 1008892084880637968) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 123159932829786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 127556167467078) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 846766895805202468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 103359999082552) (lf 1409392645)) (node (lf 127554691580068) (lf 7084306414808068325404) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192783) (lf 1004410478170505224) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211025) (lf 882780298453483528) (lf 7584211025) (lf 7584211025))) (node (node (lf 3154255887) (lf 13087506460) (lf 1098986069003124804) (lf 3154255887)) (node (lf 7583686673) (lf 7896071247040891846696) (lf 7583686673) (lf 7583686673)) (node (lf 134704470204565) (lf 1004400584444756004) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477940) (lf 909804095509413900) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10738630792) (lf 927847087293972544) (lf 10738630792) (lf 10738630792)) (node (lf 68723570860061) (lf 116559910174766) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853149) (lf 122609103093816) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 945837291111759892) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329821) (lf 11543085072) (lf 12953329821) (lf 12953329821)) (node (lf 5436399625) (lf 927847083871420480) (lf 5436399625) (lf 5436399625)) (node (lf 6778560549) (lf 114355115524159) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 8117504231320823922724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 134148203790392) (lf 2617319431)) (node (lf 129204361715851) (lf 116558702215196) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 1004396184787566604) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 9002947931467330224136) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957257) (lf 92369916395560) (lf 1098986069003272260) (lf 5435957257)) (node (lf 133602945163411) (lf 1134999473396514856) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 1004418176631062564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 1044912086343942156) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 1008922871206674467) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787617948) (lf 963865985285799982) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 778327) (lf 1044957721713770556) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 1044916484390453268) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 1116988373152940048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 7896161339924160348238) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 127550328922200) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 882796792335859750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368171745412) (lf 3506557) (lf 882808885755805756) (lf 92368171745412)) (node (lf 4094009357) (lf 8043735265026314502172) (lf 4094009357) (lf 4094009357)) (node (lf 8929206032956583854226) (lf 122604942458892) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 738667310608580620) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 127550328864838) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626206978123) (lf 122606687141926) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050869) (lf 6936741465019331723284) (lf 17249050869) (lf 17249050869))) (node (node (lf 6936696433977169445004) (lf 1135026965952036954) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8657575993) (lf 123158187999296) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 1004423676336767044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211535) (lf 801730897383931940) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 864793387331960848) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415693) (lf 1135020364117442638) (lf 14027415693) (lf 14027415693)) (node (lf 7449960523) (lf 6936642379230459625480) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 846770193132126250) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 882803389405626418) (lf 1138823)) (node (lf 7046766629) (lf 1008923970718318608) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 1008926170815397978) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 801715505160667144) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 113260637044752) (lf 945859281747066940) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 102265856147496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 945860935041040404) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122617) (lf 1044912086343680012) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1499287) (lf 927848737836482614) (lf 9003002014245277368400) (lf 1499287)) (node (lf 102816351084699) (lf 8265123224305089069100) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1004410480989077554) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 8117414150532183326740) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 783718697226534928) (lf 1564823) (lf 1564823)) (node (lf 6912860231) (lf 138553498501216) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 936859785985917002) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7748515306650433257508) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 936856480001851448) (lf 4630683653)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 909832137216704520) (lf 6510223377) (lf 6510223377)) (node (lf 8255348851) (lf 8560172030501967134728) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 963877533110681628) (lf 9002920942854914785348) (lf 5301723143)) (node (lf 4362444817) (lf 7822347321140702724136) (lf 4362444817) (lf 4362444817)) (node (lf 1098995421161226388) (lf 1004406082002976804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 990868890010042380) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 107215269527616) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 6863008546213539004462) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890928797) (lf 14965997624) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 7674755343157132083220) (lf 8658034753) (lf 8658034753))) (node (node (lf 15101075617) (lf 954857684640038928) (lf 15101075617) (lf 15101075617)) (node (lf 5973352517) (lf 954868681635692608) (lf 5973352517) (lf 5973352517)) (node (lf 15638241445) (lf 1004423677142073424) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 990882084149723172) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 945870276460675128) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 10469900316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 860290892316508172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 9003056017858387312648) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570207763) (lf 954870334929666092) (lf 945866977925742662) (lf 5570207763)) (node (lf 1089971177395601554) (lf 783720900679024684) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882133) (lf 1004423674189283364) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889558109) (lf 738671706507608084) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569877) (lf 1117009268907638868) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898615964) (lf 105565330604086) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1827031) (lf 122608700407876) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 12885426192) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328513094792527882) (lf 9150539936938691559502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781927) (lf 134155384815704) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 7674755353052736733222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 8117450201319434911804) (lf 5033517067)) (node (lf 11611234469) (lf 9298113862040845713436) (lf 11611234469) (lf 11611234469)) (node (lf 48933972369477) (lf 1098983321835044876) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982748884) (lf 7674593209172499939340) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1243039678521843730) (lf 1008913530592428078) (lf 1099005860212703302) (lf 1243039678521843730)) (node (lf 35737953558569) (lf 7896071249239915102252) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 990896932522786854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549853) (lf 801722102230433812) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414155484147122316) (lf 1135030264486920288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922720) (lf 117661569302606) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564843680) (lf 1098986074036666436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277077) (lf 801730899531415588) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 981890277923356688) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832722061) (lf 8265123246295321624660) (lf 14832722061) (lf 14832722061)) (node (lf 1958123) (lf 6125057697579801018376) (lf 1958123) (lf 1958123)) (node (lf 3408207) (lf 7674728333653995716650) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 8117504234619358806058) (lf 286725)) (node (lf 8486322021408760414342) (lf 954876376337989648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832771213) (lf 9150593983432754987092) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 7674584199774221926408) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 123158389325859) (lf 945859281344315452) (lf 11476787339)) (node (lf 12684992677) (lf 1008892085954936860) (lf 12684992677) (lf 12684992677)) (node (lf 51132995624981) (lf 860280997248581652) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 7674611223571009454092) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408787) (lf 13087752250) (lf 945866978328461386) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 9298023798844391161900) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956933029675162) (lf 105014769532970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 81368558534676) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 1135043458626453624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 119860995244116) (lf 680003) (lf 680003)) (node (lf 942183) (lf 115461539381318) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 90165859516452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3178845) (lf 936846584934170674) (lf 1335443)) (node (lf 7046897705) (lf 1135026961187029008) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 1117015860944175200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1044909887320424456) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988683) (lf 123156241842192) (lf 9003002003250161090620) (lf 11610988683)) (node (lf 3154485265) (lf 11275206696) (lf 3154485265) (lf 3154485265)) (node (lf 121510330785941) (lf 1044957719029415956) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943320) (lf 846753701665669132) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10134659209) (lf 954870335869190202) (lf 8560280157574954451026) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 9298167914032467279916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788973043740) (lf 105015306551346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958111) (lf 7748515297854340235284) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 954855485616750608) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 954863184077553718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 122609103208522) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 90165859631140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 1098986069003108408) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 95667980976156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15034097870) (lf 1044940126038065160) (lf 15034097870) (lf 15034097870)) (node (lf 16846332147) (lf 1044909887320539144) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 783718705078321192) (lf 9002947964452679057476) (lf 13892706439)) (node (lf 7583637521) (lf 954855487496159272) (lf 7583637521) (lf 7583637521)) (node (lf 65426915254355) (lf 122606552924196) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599019) (lf 936825694213242892) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 1008919579315667022) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 8265006131814288850990) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832803997) (lf 1004413780195098684) (lf 14832803997) (lf 14832803997)) (node (lf 17249050849) (lf 8117504222524730900500) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351843) (lf 1135001672419213328) (lf 1351843) (lf 1351843)) (node (lf 7046995977) (lf 8265123235300205346880) (lf 7046995977) (lf 7046995977)) (node (lf 16443547813) (lf 122609640079442) (lf 16443547813) (lf 16443547813)) (node (lf 3277113) (lf 936839987327336486) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 115454627168312) (lf 11208351879)) (node (lf 4094009387) (lf 8043645193033766928412) (lf 4094009387) (lf 4094009387)) (node (lf 120410819158163) (lf 122604942311436) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 9002677717688710758412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 1116987276527599660) (lf 990906273405468742) (lf 10403094675)) (node (lf 31339772796951) (lf 105564659515436) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769429) (lf 860285396503117862) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020102025499227422780) (lf 9002749779680795328532) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186389) (lf 117660831318102) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 106389051217826615441096736) (lf 945863686705791044) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284114751620) (lf 917520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093924) (lf 1099005867393450088) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162439) (lf 8560226090190170095654) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3293523) (lf 1044928579018358826) (lf 286739)) (node (lf 31338833174565) (lf 1117005965339246608) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613965) (lf 9298276022413756923988) (lf 1613965) (lf 1613965)) (node (lf 16980467885) (lf 747672308692598792) (lf 16980467885) (lf 16980467885))) (node (node (lf 13624500363) (lf 107214061027344) (lf 7748542341442337062972) (lf 13624500363)) (node (lf 1433647) (lf 94569274638376) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 882810540257738772) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 801717704183922700) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408773) (lf 14362894422) (lf 945870276863344720) (lf 14295408773)) (node (lf 33539064487979) (lf 8265096202707324796972) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1004418177033715754) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 1098959680723943444) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 864776894657298448) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 14965997638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 7231970443788607258660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3342685) (lf 990889780731117618) (lf 872488965)) (node (lf 128104447402121) (lf 136347495825424) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 860264503768612872) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 846751502642413576) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 136352529055760) (lf 107758045675588) (lf 11611119757)) (node (lf 7583686697) (lf 837761897184313384) (lf 7583686697) (lf 7583686697)) (node (lf 134705007206597) (lf 1004393987374891044) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283625) (lf 7674728317161321299980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10738647188) (lf 102265521045562) (lf 1098999263142838360) (lf 10738647188)) (node (lf 35738222026781) (lf 102266258800686) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853205) (lf 107764957872184) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 9002893894868871446548) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 1116985074618007568) (lf 6509830161) (lf 6509830161)) (node (lf 4765294601) (lf 8043744288718243676218) (lf 4765294601) (lf 4765294601)) (node (lf 7047258149) (lf 945870276460675135) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 909817290588504100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 5906153528) (lf 13221666949)) (node (lf 102815948431499) (lf 102265050841116) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033483997203) (lf 1004392886252634124) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 936823495189987336) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 927848736896958504) (lf 9002956971651933814852) (lf 1140957193)) (node (lf 11289920813158002606098) (lf 1008898683024703528) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215052822) (lf 936838888822538276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 945832893468000268) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 963886881576763476) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472877) (lf 927837188266770478) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826911) (lf 105015977639996) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 8117513229723985657876) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 963865983540641808) (lf 1351717) (lf 1351717)) (node (lf 7047159817) (lf 9298167925027583557696) (lf 7047159817) (lf 7047159817)) (node (lf 7449927751) (lf 1099000918718709842) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 846767995316830246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 127550328864824) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 8265069172313467502620) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056162730178) (lf 945860934504169484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 7231862344203410636812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 878301994572759086) (lf 1044950569250865222) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 11543642156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 7748380189865518874644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 1008926176385433690) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 107758515585092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260685) (lf 7674611236765148987428) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120685952419553314) (lf 954863182198259728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027415749) (lf 9150593980134220103758) (lf 14027415749) (lf 14027415749)) (node (lf 136355080093864) (lf 7674476113383164837896) (lf 136355080093864) (lf 136355080093864)) (node (lf 3162443) (lf 936842186350592042) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 882803388197666866) (lf 1204357)) (node (lf 7046766631) (lf 1117009263874179088) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 9298140915524447191126) (lf 44535523139655) (lf 44535523139655)) (node (lf 1876141) (lf 6936741458422261956616) (lf 1876141) (lf 1876141))) (node (node (lf 80999653353768227677749252) (lf 107214866432016) (lf 8117504244514963456060) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 7084333443002902364200) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 1004413777510744084) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 909804095509299212) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 1597552) (lf 1044949469739286608) (lf 5838921751)) (node (lf 103916399648939) (lf 8265105209906579554348) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 122607492333618) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 7674692292762348781588) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 85769423388688) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 138553095848026) (lf 14295801989) (lf 14295801989)) (node (lf 1876163) (lf 127558314950726) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 8560136017098110894116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 1044938474622779448) (lf 2483134469)) (node (lf 1044928033423917192) (lf 7822176177757792567324) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 105012487831560) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 7674728314962298044424) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 7674755369545411149892) (lf 5301739535)) (node (lf 4362444841) (lf 864783494948585512) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 105014366765092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437736) (lf 936825693676290060) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269787) (lf 963875884313002048) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 123156980039726) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 114362027737144) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 81369766608916) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813469) (lf 819749693805658128) (lf 15100813469) (lf 15100813469)) (node (lf 7047159879) (lf 7896161332227578953792) (lf 7047159879) (lf 7047159879)) (node (lf 1908965) (lf 114362027802704) (lf 1908965) (lf 1908965)) (node (lf 3326251) (lf 8560226089090658467876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 936859778536783928) (lf 4764803079)) (node (lf 129205167022219) (lf 117658213859356) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 1004400582834143244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 9002956938666584981512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907356971112272592904) (lf 1135014319756378152) (lf 9003002007648207601732) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 95669054717996) (lf 133603213598867) (lf 133603213598867)) (node (lf 135254830145686) (lf 105014367027236) (lf 135254830145686) (lf 135254830145686)) (node (lf 9298289549712696230074) (lf 1098955282677694476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129505521677) (lf 1008922875703066708) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730668) (lf 1008901981559586862) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 778319) (lf 1099000917242314812) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 1098959680724205588) (lf 3260675) (lf 3260675))) (node (node (lf 10773348921001831055364) (lf 1135002771930857488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979607051) (lf 8043735292514105196622) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577798375) (lf 127558314950744) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 9002893904764476096550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3539325) (lf 7674728343549600366652) (lf 1138699)) (node (lf 33538124849165) (lf 8265096193911231774748) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8560027917512914272268) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1220629) (lf 927848737299611694) (lf 134148203937862) (lf 1220629)) (node (lf 1107989974220161174) (lf 819749697698054188) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398212635) (lf 945860936248999974) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719069) (lf 7674611227969055965204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 123156241973344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 12885819456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714698912) (lf 1044942878508122180) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457297) (lf 7231925407792333471780) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 927847081589604368) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663173) (lf 8043744303011894837332) (lf 1663173) (lf 1663173)) (node (lf 8255266891) (lf 7231790284410349322248) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 7674692304856976687146) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 936846584397217842) (lf 1204359)) (node (lf 31338833158153) (lf 117655261069328) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 9150593986731289870426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 7674647250169005228040) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 113262784528400) (lf 9002956967253887303740) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 105564391079976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 1098955282677432332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1761431) (lf 954870335600754742) (lf 9003056057440805912656) (lf 1761431)) (node (lf 138001260109979) (lf 981879284283686956) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 122607492448306) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 8560136008302017871892) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 11274616848) (lf 1826967) (lf 1826967)) (node (lf 5302181895) (lf 16643981424) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 1004417079669555274) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 882795692824231972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 945863679390810168) (lf 4630814725)) (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 936853734980976648) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 9002893888271801679880) (lf 7852679251) (lf 7852679251))) (node (node (lf 81605370723237347941498886) (lf 981891931620196380) (lf 7748569367438147846212) (lf 81605370723237347941498886)) (node (lf 7583834157) (lf 7896134297435675148328) (lf 7583834157) (lf 7583834157)) (node (lf 9003002017000365523092) (lf 882810541331480612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 1098955282677547020) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 954876383787122766) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227884572) (lf 7084387489496965791790) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16980386013) (lf 134155384815672) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 909808494495481876) (lf 8657969249) (lf 8657969249))) (node (node (lf 303139) (lf 963864884028997648) (lf 303139) (lf 303139)) (node (lf 7047094341) (lf 9150539929242110165056) (lf 7047094341) (lf 7047094341)) (node (lf 2007269) (lf 1044949475577888848) (lf 2007269) (lf 2007269)) (node (lf 3309875) (lf 1044925280483475492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79187223900077411688054791) (lf 3277173) (lf 114355115524152) (lf 79187223900077411688054791)) (node (lf 8633913990596238000266) (lf 136349911810076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 1004406080392364044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 6936642381429482881036) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570224147) (lf 963877534184423468) (lf 111056580591686) (lf 5570224147)) (node (lf 1089973376418857106) (lf 9150368781461153497132) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288983) (lf 1044940127917113380) (lf 6510288983) (lf 6510288983)) (node (lf 68727329235005) (lf 6936714443421567451156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 1135023667417153620) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 116560447045686) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 909834889686761540) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 747687701855387684) (lf 3350935) (lf 3350935))) (node (node (lf 774711505958748292) (lf 13825064976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12175328519691862294538) (lf 9298113889528636407886) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 1044956072647655516) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 909818390100131878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 3441023) (lf 8560172059089269456956) (lf 9597722763)) (node (lf 103915460059277) (lf 8043744272225569259548) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327403610195) (lf 1099000914021089292) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 747674509863337996) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 107214061568046) (lf 7748569370736682729546) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 8043645201829859950636) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 1044940128051331110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549821) (lf 7674647256766074994708) (lf 16980549821) (lf 16980549821))) (node (node (lf 8117414157133615890572) (lf 136350381572208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 123159127523406) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1099000917779185732) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 90164651556900) (lf 3293461) (lf 3293461))) (node (node (lf 127004935774343) (lf 1008911876090232848) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663117) (lf 981901274516242516) (lf 1663117) (lf 1663117)) (node (lf 2056427) (lf 738665109437841416) (lf 2056427) (lf 2056427)) (node (lf 3440975) (lf 7748515309948968140842) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548869) (lf 3195219) (lf 8560226092389193351210) (lf 548869)) (node (lf 8486322024707295297670) (lf 963883575726948368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712269) (lf 9298167936022699835476) (lf 1712269) (lf 1712269)) (node (lf 16846250155) (lf 738665111585325064) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 107212852920336) (lf 103359999164476) (lf 13624270987)) (node (lf 11611185293) (lf 9298167905236374257692) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158341) (lf 1004396185324437524) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 765688908372852748) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 13087801408) (lf 990902974870650954) (lf 117108525670547)) (node (lf 1405189058262908968) (lf 8265069181109560524844) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956933029609626) (lf 909832139498405930) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 936830091722686484) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 783712100156669968) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 122609640030278) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 990882084149461028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3244381) (lf 8117504239017405317170) (lf 1597587)) (node (lf 7046766601) (lf 123152819290128) (lf 7046766601) (lf 7046766601)) (node (lf 1071978771065200782) (lf 1135030259722092640) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16040943823) (lf 7231970428395444469768) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 123158389325840) (lf 9003056046445689634876) (lf 95118293049477)) (node (lf 7583686701) (lf 138549740404776) (lf 7583686701) (lf 7583686701)) (node (lf 134704470319301) (lf 1098983322371915796) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 8117414146134136815628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805747849) (lf 963877535123947578) (lf 9003002015344788996178) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1116987273641852972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 122607492595762) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958079) (lf 882786896731209748) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 963862685005709328) (lf 4362346525) (lf 4362346525)) (node (lf 5436399685) (lf 8043744286519220420662) (lf 5436399685) (lf 5436399685)) (node (lf 8929278100447367282850) (lf 1004423676739420234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 990882084149575716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 111055641034808) (lf 10000375941)) (node (lf 102816082665643) (lf 7084333436405832597532) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1098953083654291464) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 11275624488) (lf 945863679793578052) (lf 13892968591)) (node (lf 7583834129) (lf 9150539916047970631720) (lf 7583834129) (lf 7583834129)) (node (lf 48934106587159) (lf 909832139095752740) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 8117504218126684389388) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 113260637323342) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 864786793483468846) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053717661) (lf 936853738470637628) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 8560226080294565445652) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 11677319184) (lf 1368227) (lf 1368227)) (node (lf 7047159889) (lf 981890279399964736) (lf 7047159889) (lf 7047159889)) (node (lf 15369543845) (lf 1004423677276291154) (lf 15369543845) (lf 15369543845)) (node (lf 3326265) (lf 91265371144230) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 990907372917112888) (lf 11208417415)) (node (lf 3020251149) (lf 864776897878818844) (lf 3020251149) (lf 3020251149)) (node (lf 133604958691475) (lf 909832137485139980) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 6272631652368769122316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 1116999921515298860) (lf 1044949469739221062) (lf 12013707411)) (node (lf 31339772698647) (lf 116559775957036) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 105014500982822) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675216444) (lf 6936723450620822208532) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121506572230805) (lf 1117010368419266646) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 136351925076026) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 1004418178778546244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178765) (lf 765702100364902436) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 16643981328) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9150566958536455831630) (lf 14698504331) (lf 14698504331)) (node (lf 1117020816129425576) (lf 6272523563778688778248) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375433) (lf 945847187119161382) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 9003001993354556440618) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 981901273039798288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810573) (lf 8265123247394833252438) (lf 1810573) (lf 1810573)) (node (lf 1925293) (lf 7674593206973476683784) (lf 1925293) (lf 1925293))) (node (node (lf 7453250302387237781643) (lf 1335312) (lf 909830484728037436) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 7084324435803647606824) (lf 3154468903) (lf 3154468903)) (node (lf 64327672078421) (lf 1004410478975811604) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 801717705391882252) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 14631329882) (lf 8117513262709334491216) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 954857686519414828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057755) (lf 105014769680426) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 7231970434992514236436) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 954848888546885648) (lf 1826977) (lf 1826977)) (node (lf 6778691653) (lf 123159664394326) (lf 6778691653) (lf 6778691653)) (node (lf 1892581) (lf 120959097602118) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 846766894597242916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 9003001997752602951730) (lf 2483101701)) (node (lf 128104447385737) (lf 138546787516432) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965263) (lf 860280996443275272) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 8117414143935113560072) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907278172292) (lf 138551552344080) (lf 990899676335620164) (lf 774704907278172292)) (node (lf 4362461201) (lf 7600923341861002149928) (lf 4362461201) (lf 4362461201)) (node (lf 121510330671253) (lf 860280998322323492) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284712) (lf 7748515293456293724172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10067542152) (lf 107214866874426) (lf 1099005860212703320) (lf 10067542152)) (node (lf 68723839311931) (lf 105564793733166) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 122608700391480) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 909808493555925012) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 1134999473395925008) (lf 6510092321) (lf 6510092321)) (node (lf 5973352519) (lf 1135009369001164858) (lf 5973352519) (lf 5973352519)) (node (lf 7852564549) (lf 945870283775557712) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 7748569349845961801764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 120952453644344) (lf 13221798021)) (node (lf 129205167038635) (lf 105563585773596) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227623530515) (lf 860278797688422412) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315731) (lf 8117504215927661133832) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731789) (lf 954870334661230632) (lf 990899676335767620) (lf 2214731789)) (node (lf 11289920815357025861650) (lf 9150593959243499175976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135254830145746) (lf 1004417077119418404) (lf 135254830145746) (lf 135254830145746)) (node (lf 16846250203) (lf 9002956940865608237068) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 981901273039798307) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8043735274921919152174) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 122608163684412) (lf 794719) (lf 794719)) (node (lf 1157563659344150720) (lf 9002956945263654748180) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10773096719422698307588) (lf 1008901980485435408) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101532535098593296392) (lf 1116998268758130752) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7986798663) (lf 120959097602136) (lf 7986798663) (lf 7986798663)) (node (lf 3277117) (lf 7674728331454972461094) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11342520455) (lf 3391869) (lf 134148203937848) (lf 11342520455)) (node (lf 4094009381) (lf 927827292662120476) (lf 4094009381) (lf 4094009381)) (node (lf 8043744303020015894674) (lf 1004418175020449804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641205973) (lf 738667309400621068) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013756563) (lf 878304193596047406) (lf 1098993765584617542) (lf 12013756563)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 747678907909849108) (lf 16980599005) (lf 16980599005))) (node (node (lf 121508719730837) (lf 119857707090010) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575929) (lf 117660629778496) (lf 4362575929) (lf 4362575929)) (node (lf 141302345474209) (lf 122608700555332) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 765702102512386084) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 100063074762768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832771275) (lf 9298167932724164952142) (lf 14832771275) (lf 14832771275)) (node (lf 136355080077480) (lf 630578720528236552) (lf 136355080077480) (lf 136355080077480)) (node (lf 3195211) (lf 93464394399786) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 7674728338052042227762) (lf 1335429)) (node (lf 3825541157) (lf 1135023662652096528) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806795) (lf 1008923971792142422) (lf 61028331806795) (lf 61028331806795)) (node (lf 2072749) (lf 7674611221371986198536) (lf 2072749) (lf 2072749))) (node (node (lf 9887580933094851559428) (lf 105564055535632) (lf 8560226102284798001212) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 783718701655769128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 936853735786283028) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 936825693676175372) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 16913031292) (lf 1098992666073038928) (lf 1237139)) (node (lf 103916399648923) (lf 963864885774172204) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1004406082942500914) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 7748479269057321205780) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 1134992876326060048) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 15033303136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 134148203995206) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 882795691616272420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 1098981670956531768) (lf 4630618117)) (node (lf 127554691580040) (lf 756690506821730332) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434513) (lf 74773166604296) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 7748515291257270468616) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301723147) (lf 927848736091652124) (lf 7748542345840383574084) (lf 5301723147)) (node (lf 3020234769) (lf 9150449844055423057960) (lf 3020234769) (lf 3020234769)) (node (lf 990909030104334484) (lf 122606552809508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477928) (lf 945832893065248780) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3959660571) (lf 1008911880586788928) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 11677859886) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 122609640030264) (lf 15101305045) (lf 15101305045)) (node (lf 8658034801) (lf 990873288056553492) (lf 8658034801) (lf 8658034801))) (node (node (lf 1581217) (lf 864785690750451728) (lf 1581217) (lf 1581217)) (node (lf 5973270537) (lf 8043735284817523802176) (lf 5973270537) (lf 5973270537)) (node (lf 16443580645) (lf 122609505861712) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 9002947946860493013028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 111056580591672) (lf 4764852231)) (node (lf 6862972516324592599178) (lf 119857237147676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 105012756152332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 878297596391964716) (lf 9003056050843736145988) (lf 1204243)) (node (lf 837769598262853778) (lf 7084333445201925619756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 122606553071652) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 8560280119092047478796) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1008922877850550356) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1116988373153480750) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1843423) (lf 107764957888580) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 8560280123490093989908) (lf 3285391) (lf 3285391))) (node (node (lf 10773348923200854310916) (lf 12214255632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694914) (lf 8265096221399022469198) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257831) (lf 134153237332056) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 936839987327451174) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 7748515319844572790844) (lf 2885787659)) (node (lf 103915460059301) (lf 954848890426392604) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 1044940126306500620) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 9002749775282748817420) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190509587) (lf 954870335063883822) (lf 1044956066809086022) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 7600923344060025405484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 67626072694859) (lf 105014501244966) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050845) (lf 765693306419363860) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414157133615939732) (lf 123158389456992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115624304800) (lf 136352327729216) (lf 106115624304800) (lf 106115624304800)) (node (lf 1153045214564941984) (lf 1044942872669577284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 801730898323456036) (lf 3178773) (lf 3178773))) (node (node (lf 127005338443943) (lf 954868679756480528) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713357) (lf 8265105231896812109908) (lf 13624713357) (lf 13624713357)) (node (lf 7181262891) (lf 7748299118475156291592) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 846770194340085802) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 945853783786176562) (lf 1597575)) (node (lf 57728185999397) (lf 1008926169741606928) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 9298167939321234718810) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 801715506368626696) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605188) (lf 116561319460880) (lf 990895278289256508) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 116559507521576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 105013293285396) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 7231970430594467725324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 990907372917162066) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 9298140892434703007788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 1004413779524010034) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 819747494782369808) (lf 1564815) (lf 1564815)) (node (lf 6912925767) (lf 16912449648) (lf 6912925767) (lf 6912925767)) (node (lf 1892515) (lf 1004418179181199434) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 909817289648947236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 107758045659192) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 8264916049926136627228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192721) (lf 105012487979016) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 936823494653034504) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 936856480538820676) (lf 11745222795)) (node (lf 7583670289) (lf 8043708250025619996712) (lf 7583670289) (lf 7583670289)) (node (lf 1098999269653250196) (lf 1004410480049553444) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8255332443) (lf 7674755338759085572108) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696652828) (lf 837765195719196718) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15101304989) (lf 882810542942093372) (lf 15101304989) (lf 15101304989)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 1008900880973791248) (lf 319523) (lf 319523)) (node (lf 5436383241) (lf 8043744292016778559552) (lf 5436383241) (lf 5436383241)) (node (lf 1876165) (lf 1044957723055947856) (lf 1876165) (lf 1876165)) (node (lf 3326259) (lf 1098968476817227812) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 990906273405468728) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 138548935098396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 882810539720867852) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 666609715362562060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570256915) (lf 981891932693938220) (lf 1098989367538040902) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 9297942734051098345516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 1044957720103157796) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227619420) (lf 738671707447132180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280084) (lf 981902379597906006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 1004413780731969604) (lf 1843297) (lf 1843297)) (node (lf 3457287) (lf 747687702794911780) (lf 3457287) (lf 3457287))) (node (node (lf 1026915284316102818) (lf 14227767312) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 1044957723861254236) (lf 8121098345) (lf 8121098345)) (node (lf 3260741) (lf 7748569350945473429542) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10403029131) (lf 3473791) (lf 9002893916859104002108) (lf 10403029131)) (node (lf 12684992683) (lf 8265123215508996046876) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369429) (lf 860277698713649172) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 765688906225369100) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 1116999921649516590) (lf 936859779073704010) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 8265006130714777223212) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 1098983323579875366) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 801722103438393364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 136352529055856) (lf 270359) (lf 270359)) (node (lf 565315) (lf 13825343566) (lf 565315) (lf 565315)) (node (lf 876645) (lf 122609103093830) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 909817289648832548) (lf 3326229) (lf 3326229))) (node (node (lf 6715398561535624495238) (lf 105560632983568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832771269) (lf 9150566961834990714964) (lf 14832771269) (lf 14832771269)) (node (lf 1925323) (lf 6936714436824497684488) (lf 1925323) (lf 1925323)) (node (lf 3457359) (lf 882798991359115306) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p26136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e3ad800e8eab1d5400747518ea2003a188c35f06210c4e1af831289f7154427d44cb8aa6132a266c5530999107e2aa841e87b30e0c1ec43dd87060f721ebc38307ad116e1c2845a8acf153c2b345638a9e158a2b2c54f0ac93f460d78fd0872f0e1c1cb437b83760dea8eec1c723b947661b391d8a37b0e2c8f04049838a01228d1c1ad234546662fb91bca30b194c8cc516d86fe45b28a8c1b5230914d629a915085330dac14c429f86d60a7a0f1c1c503c507760e281dc83bf07140ef44298aba10a212bc1c904ad096e0e4825a84b3072412c45018ab214021f5c38907d545360e5914c8847157421144218aba1082213c55d084d0bce1b482f285ef0da417b42f986d20be2193c367064d0c7e1b3831e840b071c1024207838e081a12ec1c904b9452e042914a85af072c16b42db83960b6a23ac38b08e911be1c5846e83ff071c0ff44d58ab61352269c55b09a50bc61b482f085eb0da417a467b817e19ea16fc1cb05bd0b660e582d885bb072c16e425f8392097a239c38b08e5133e2ad84ce89a3156c268437786ca0dda2bbc5570aed14262ac85088a0b156428245038ab2140a283c5590a0d15d62ab85748ae7155c2b945798aae15e2236c38b08d9482e2e2919aa36f07148db51a78366469a8b2c55b22c905f60e5817ca413216432f478b8f160612903c5b70bce48162cd8672903320ec40c47c190ce1f027eacfd50cbd480e0a081729fab1f8442f4ee99dd23f52900c1b306f147fe0db8378a3fb1df442f51fb818602fc01451f98b3a007c10151ab86d21a2c08d82f49fa3153c3a085669ddb0adc15c89fe892f3bb423e849709263c92776ceed0916121c7934eed9e96127c8634ee99dd23bb424f8fd09dd3122c2438ee8a197127c24590ca903b1ce42a991f30892207440f887910e220c440991ab02fe132a8fbc5b50bd547d60d4883d0f0f057c3ed8786a3e704ec360844909f515ae2a7856a872f01141cb51f19dde3f340ab8e7ca3df0da408d82f090cb219c4324bc797762f042248bc6a3db175c2f351eb9e5a434c23f90cca3d33d6486a8489224d3fa61c583870975028609f80a102e53f567788fe909123f5284ecf1f213a122483f432386ce0c8a3dac7d10f69479e0c7819d025147968ed91e3836206440bb51e181d211ca8efd1df090211e47ce51df9f7212347cd51dd80c60812236c5590ab611b22edc5db0bb21caa190c24706410b360e182cca3b706c40944b4985662d22238c38b01d211c28ecc6c90645475e1c584708ecb20bc3b251d582360bda8e9d0b3217610548624201838e175c100432586ce0c928e8c3670d920c928e7c14102f10a761b5829ca39b0d940d9837683cb07142e281e4847f070403b823ea3970a648e4c62d0c52169a8e3c1c100ee090a8e2d1c521a20ee485651c5878a0eb4879437b8e9a0dea8e1c7170e1a1ada8e0c3670c8a192419351bf830e064409551bd838201ec12151bb838a0a0c02447e1905e1f828dcc187032204c28dbc5c7009e078a8dac5c50ce546ce06d80390916459c8d8d16101f91df6417877c809301240f251af8b7a1bf4339518386fe05648b69183235b1f8c3bfc7d10efd46462da85d7232146ae2728566a3531d340dd8378a34f0d3c3a38378a34b1cd41ba51a38a9e1cf421f8568a3431eac3c9519fa3221d0c39541338e9a04ca8cec07b04811ede43487b6a337071402581e28af70ab416189c88267155c0dd857a825f04bc0c48132a33303c423a42ed86c20bb28cbc031005a3ab20f0c5bb03c11e0e4388782a32b06dc8c9c11d0261464636286c30b4d07860e281e08407071c101518f86ca1d2c1bd518d86ca0dea212c55d018e10928c5c7d7107320ec41c5189808e038c0145187823606dc09851858aae14ec2bb417d8ca603c416d417b82f6061c0be5183893e036407f51818b5a07523b1c7950d7321ac3b146b58d721c3c35a51718b7e45c481f517f8436098c0e9517d84363e128bdc1b7025945e60d8812ca2ef02bc0b1816903453fbe1478feea2eb086c0e95173880a3a628b8d04d075616d4836516f824e04940d1516d8b5e00ec24f8392a2d7122c8b4c0db01fd459e2d881d6a2cb1a5409184d2a2c703fc8b0c7990ef721343bd515f8d561ab439540e58aae15ea071c0e501c6068a212c62f08490a6e1b5829aa28f157431784288fdb072c8a347a98aba10923aec75d0f511f9643487ec8ea71d4c3f247ab90d21eaa405c11d03451f1e3ae87c68eaf1d5c40547bb8eae1eea8aec5c722a9456e3f8886310111fd63ac87b28f4321ac3d0429786d60a5a3acc7590fe945663d0886b0f591e7e434879ea2af0e1c1cb47af90c61eba8aac1c503c91dd641b88550ee9047e090811f0051454e08c811700510de61b28378a2a31b1c0a18504a29f1f2443c886ca29b039c16d467b8e2a1c44124829a8ceb19ec2c98674a297071c1498256a293452423c848d2079452681f848120c9451e073864905b545160c4819102f1450e0d8811b026145060e3801f0b3a081a89fc18b032605e289ec3ab078a0f0472041d3837a074a89cc1c70b360b44103493b8e2a1c340a0832291e744e449d8899056623ca89cd13911fa0abc455513b81ce00a42d282dca2730ac4163888ca26f1c54389913580ca019c0d149d385620b1c4e95133808e0442898c1af06e9) (q (ReplayFast.packedGroup 6 0x1ddc07e4705816a205c40887ff1062107c38292aaa57306dc1bb52b7829a1b4c28252b58e8619b435951838e66460a959c7490d65487e0dc8745243d0c4609b86bd06214a0e0dd9282a56306d42bb52af8e824aaa956c34b06f144de388913705394aae0d6843b0ad54aa628e8160a54f4a9c11382191f114a9e712821b1bf9462604081c923114a9628b8515180d290e6128b1f0a22290a612c50f0a3a28f2353c67f0d4d2fc60bc91cf027e09725f6c3670282068a514c141064928365068c25145a10d45f84a0d941a10fc21b8bec941b28a42198a0ca54718bc0638426a43304fc060921885db045417652a181024a7e300825aa3a30d248e851d98282476294ec6490ced17be2a081b5239d17b62f6858f0bdd4a6e082810d00514a6601f80aea5274a4c0a382d6a52f16f43394ba18c5e2e8217cc29703320be2949c17d25260b6294ac6bb0dc949ee93d815ea5271944282529185e21a3c16e528f81ce0b5a946c12309a94a2e08e84d4a307159c8c186e2a44b1ccc912528987160e24281528783320a6a940c0ad021605ea5d0c0c705392b761598adc910315140c88119022e486c5d0888085db1a0c17643e787ce052c2835177a2ee04c4097810d22a545de037807122a645dc014519187c24a023fed1910ff94a1608a86831dd94a0e3a68578a5031c34388927f8a0e49f60c987a8a4e31c3c3889270a4f71e143e552798a6e15da93bc047015d49d6124829aa4e7064c283526f83e60a6414b871f24dd49c60f9829d24df066417b47b38efa1eca52ec34114b948260639208a4db02643b887e2a4d71b441278324a4d3010489d8028a4cf460c2b352658fd604e435d8185098e13ea931c11b025949862599156a4bf16ec024525d8086496e2e09154a4b33b1c84a82751f65495e40f8832a4431d1491052558e32489a921c137248504f609e813f0051490e1999242a3a305048e852538d1a1caa928c64d0e55493e0d991ce83cb012c0f2524d80964552925c7d7107215aa924c0370139491e3a8879303ad2d9e1998b66973b1474399856896ef1d1c8ff4a5da3fe091c3868711064a064c91349e793ce29745bb82c7173929760db8a5ca48b1c6419252438d7a0c4a52eca5d06ed49063008258a47f170c8ab523d84e23a12405c55b101548ee42587d4a46b04240818028a46708f41895191902a133252ecb9d13ce48d452e834b24652e86054810f02e92bbe39e9191234529765ce8ba115de0af45bb8a5d226148e614b829d0c52097252ecba115de29743a39237857a2dda91ac2c716ed48ce15f8aeea45b06640944ba1973a29741a6922c94bb29745778ba1173948be369850897430afc4f34a5d94ba2e725ccc4dd07321a0c08a84cc96cf1af428e87332321297652e8ba1245e2e6491689e70a3a1ccc5b391a2a463046c17a522f973a0dec916cb77058e279a915c01505b548a6366814505aa0c9a913c247053548968c88568a447175c1015221836a15042bc521f8a7a15e20efc5c103bd487609c851709fb1aec27e521b8362042c0ba521987ca023a90bc14d0da6141a90ac04303c5484e8c58568a42318741cc841ea41f016c3a887dca2ff010c8bf43cf87320f3a906d13b00e54826317829aa3e706e42bb51eb808617040f151e18bae47725b3c83310960ca41a08b6723ab1af437251cb8eae1f7a8d9c34105b946964029208a33b066409851918dca460e425883286f70d941bd478d8f6a1e328c0c04b22ff16ec0f15177820a04b28b3c841106144ee02f8061034544c60db918c9ddb06144224881814600a23e6c7cd107921fe078865305b921f6008801d022121ee0239176903b19fc40e487986d2475243bc36b239521c624b91ea90df072c89d42b5856a3bb2435c55123e50c861b583208af70b142bd4869838e4642433c35d2349218e0de91b290bb00ec8c148558bee4672429c03922cd20ee0de9180905f00fc03948218b5a45fa0e7c1bd039d090e0e08242848b07041224241838209021efc38307bd15a62a7856883e306fc0f841ed837e07b20f7c1bf03dd07ae0df81ea87b70e0c1ed430f86be0c3a0eac1bd03a907460de81d083af06f40eb42cf83860b3a165c1c305951f6e1ae913086eb0d741ba439386fe0e4a22cc38508b10e961c083a488ab0e1422a445d870a117222bc38508ad13f62a884fc883b155420e47618fb61d823ecc7db0fb11f363ed87cc830b20ec0c2405d907601723c2c83b0f09200641d88008fd720ec41047d190761faa007c7d1001d1e763e8879c8ee31f443b847bf8fa21efa415c82f10551dbe417876e901b20bc406483f90aa20fa3adc8550eb5213642a88528fff21543ff47e990aa1fa240ac8671029212e438886e903f21c440f484190f221023afc8790ebd204643c88108ff321e43fc47c990f21f22424c84d10b920a642688288f9f21343e747c5909a1f12413c863104d1fc643187f08ed7218c3b540bd90d602f240dc86b1035200e43588028f8721ac3e1478f90d21e3a3a8c8690ea1201643488048e1721fc385484790f61c2a422c8810e15210e43e870a908321dc38545f9909617e241fc8490bf11636421858c8f2321042c6478f907e16323c6c8470b191e26422858c830b1e3c0c247738f1a06123b0c79103091d7e3c48184817b1dcc05e405d8ec201723adc75f00b9) (ReplayFast.packedGroup 6 0xd401e8c3b1aae317c622c4070762358261dc1cd14de00d4206840118c60ec463441cd839a29bc0cd803d006a35d42068c76839b31146278c3b258608240cd8d9314de073c0e68c77081a101c6ba83a71b7907360cd8cc31a2601dc5378035188a07343c9879b0fca1dbc3f08099013a03446de840107e2100c98e8d751b5237741c985f70a2a0f72661cc45189e0da41b58c3b00c6081c2cc819b25860824537836704ae09fc12f82811aa201d463b8035039e1e6c3b78099013a03440ae8dbd08063772622c19b189e29bc1308263199530ee0cd8c451876103420393331ae930ee0cd8c451986066c63b8cdd188a30ec2f88cf11a2617dc6d483f51b1235d2678ccdd14de00bc1b3836b04be01d410c80cd19e2074a66eca6f0336313c130826b1997095c6894cc38336364c53781cd263a10041d98dbc9877066c63b8a6f188a00bc0eb819b1b261e4c3f28d891aea10041fa8dbd1b52105403c83da94df29bc0cd8c3b19ba330c68383ab1995341e5378c3b1986066c66e8727033e312c01b9337197930ee627931f1a0e30ec616cc2d006200b462f4c2d986200dc6164c3b989e4c7c0cd840107ea30ec6228c35185930ee0cd802d1875341e2068c4f263e066c6838031264a3112683cc4f263e066c6188d57077235d2537c19b189e4c3c5378ccb081a4c846ba4ccb881a32f261ec2a505762d1a4f7c2fd13dd29be987819b189e1c9c0cf818d032a30f46838cdd198632bc65e8c4b260e095c20484010852331c13f8cd91996105465c81790c6a05745374d078336313c393819f263e4c8c6808d13185e341462880cd08020fd42138d0b25fa341a61ed30f0336313c99c931f187a35d46c98c4518ee10041fa80cd04ce01dc6de8da9261210542fb93358ece1f941ed4c3d989e4c7c61e840107ea4cd461a83b90796360299acc2d0772318a61ed321189d30ee63480d325fd30d60cf8727084e30d461e933518754ce6987819b0e4e067c66e8cc3197a312c99bc40107ea109c6658cc7266b1054989c63501a2282a987c19b189e4c3c98f9312a61f066c6c4930ea663313c130825704e2098c998840d18a1080611681308337313c1b4836b040208b40cd4d89875a0f0c6c45333875a0efc6c0419b83360634098533184c2098c12b8d00a65f01dc03c8d01260e3572996c28b2657180412f53298bee1e348cc53219aae4c7c990532793662b541578ae4a64b4c7c97dc3ab078a30d212bc36706d20dac12c92fb04ad4c8e13d8ce2a6430ee4618531f84524b0a98ed31d0b5a16ac65e531d9aea16cc66e531b858e0acc5a053198d624c5e34f89e6a62b1684339531399ba0eac66153118c8e03a425591d6a61f31141d58c34a61b0b6416b859b003a081a6bdc36706d235ec9758d18a617020412f530980ee0262983c36706d64c16304808d04bd4c0e2fb83da9b5f10546dc84ef1b5d325e6dc8159192d4c0613881d29077036441d52ff8e4e10ac0cf842718ee318c63392fd882a18d450552fb8b32006c10352f980f24bca97bc07b0bee0f7297ac7e107254bce3cd876f01394bc60b9840b02ed4bbe1b3836901e2194c16f5241839e33c63cb809899db0d9c1b58cf099d7013c673c5c722ad338e1b3836b248132ae0b58352989f338c6274c8396ea0abc59b4c4f99da32ac1b3836519ce313c1428354989f339c6768cab25d2313c6418367031a06541b28ceb25db05cc0ab8cf6a5d7192416c4ce799da32ac9748c4f190633f46758157031a06540b9836519ce293a67ed2e906ce06340ca8365050a1c0467e4ce799da32ac9748c83031a06541b58ceb19ce05cc52282b114b54ba62e082870091339e6768cab06ce055c1968335189e0a1c5714ce5865a2da2671cced1956012c92d836906ce4a3c6728ced19560d949748ce3050a33ac1868b6506de339a974cced04f632aa973c07701394b960668098a5c71714970c28522a91e5e3b58796a5b3013496d52cf8b72455a963c16d2265458632386fb0cf133f60ba835299ef293c526832f14bd33d6380835699e3020412b483b81fa458441d4ced839a33d46738cf119da4b844f38cf7258e33f411a869f259d33fe01c92d899ef339c0cd818d19ee04b435084b319fd4b860cd8715031a1c8c97092c7025a12cc35952c78b72066c0c692c6a5c31c5439186b6a5bf1a844f352dd8c82038422c4cf199ee0ea467852db8b86498296cd1b103a94b5e0eb92d58cbe4b46424879899eb33d41b4836b06ca4b42969c04d22ad4b465ad8a9905522caa967ccff2593170c1cb4cf5a5921c543918cf50d654b1e8ab8cfb009a04a267dc5b9072d33d667392c71956085c96592c903361c540c6872319ee1adc09885b719f62a8c2bb84b1072e2a7c676847b19ea14a4966c647237933ee67b8cfb09c62a7a67dd2c9021619b42588a31154e147467d52cb8336063409652c783360634963920b0b8a4b2a963d2c72592066c38a818d0e461ac42dd92cb83c6010c09452c986ca279c67382fd05fe2a72963ccff0096078c2dd8cfd258e279c34f8ce6a58f1c5439186b0a58b010c2e281e2a5870da41b5806303fd4b061af86bd10814afe0e481c705314af695d843b085a281a95dca1b08622f82928c65124a149d601491fb24e94aae01c81ce902f0a6c14e824b03ee169a408c1b9023a15dc38784d48fff))) (q (q (ReplayFast.packedGroup 6 0x102407e8c351af1466e24f9162a2d345b48b1c4091af121766f280bb1b5601e48b4885d233632940ac809d0eda1dec8b1519ba2d2217405d8dab1bca01e48cd8d790b5e12641c987e30ee21e7404e815d1aa635c40eb8cdea2d300cc01b8ca5233635e242ec2611bca156c2ac885d233646c46e480e908ea164c9269168a36337946bc84990b5e0e4c3ee87e5017636ac03c8a5509de0f641cc8d94a33702ec6d58a5522d6372427787130aae1c842ac8dd50d5e466c2708c1ca33715842008dbea2d712a46c7485d84c2329442e8d790b7e45ac8b4c27119bd217624e815910ba45b469587e31b5e1dfc8b48dc8a2d7013c8aa51638066056424e8100a2c30ea46ca45478a8e1f8a53dc5570ab229ec6008511180d45062ac855d011a18241f54ddd8dfe152a05dc3f107ea36fc6bc83a71b2902de05b80bb0ea136f62e280489b5f156c2ac8d8498ef0c541a94bd3807a31da5c6cdd509863652538d1fd0cc129565e985570ab62e3c538819714aa486c6de8ddc94ab377c2ad8559171a144452a4a718aae156c2ac8a7117a6377c6d78c0f2282363c6e484ef090236ac1fa8d78a28332948f3849d093637949648d789b5f377c2ad85590aba14345ef8daf143210d46eec4071b7d36be2ad8ddf0a1a156428d8a7d031e065c0ba8d8f0212372424084831af248fc6f24bd3880636ba538d1410ab2156c5fa855717ee063c0cb8ddf0a2229c45e98ddd1b5613bc6e48d8f080e05d26eec3f117a7156c2ab8bf70aba37745e951418ab615745e9855717ee100c6eec42d1b7d372e2ad85590a1e14645fa4bf98ab615645fc850d182936f62ab855d0ab64af26dcc49f091237942368dc89b5f36fc2ab855b0aba4aec6df84390ab615742168be29b5306740c781309acb359463c4d9b81d211d26c9c5c12335363e2ad85591b1111b6323846c9b1303a42374d85871646126c0c16f0a9535c61428d6b8b8249326b2c3ab18c935866e88ddf078235ca374c7330dd115063a285412561354653d850f14e5351e0e381c50465344e25383969a170c2c12e4d0780b607ba682c0b1030933f6068809899e3161c22d4ccb84ea332a3b9c77b0ed91d6e3ad87728f7b20343de4ced8bee01dc13583dd0fee1ed43b8879d0482026415581d299bb09d40eb4cd982ae45aa668c6c70a01332e0ab916303ad331e03c8098998700f40eb45ef869217ba63fc0e1059e31fc0eb4cb98b02075a65ad1cb072532c610581d28f2b1e843ca4caf8f361f8401e85b30725329e19986609937066c1478d0e990b11dc07e4c7f8f6e1e4a63dc2e31a5931b6680828f03351f4e3af87d298c70384320845a98b70a3c42a4ae386ce0d945718ae5065a28e2625c2e3060d3116622819a988f29bc0eb4bab8df62d3e2de8678965b16f48b04b2b861a0a3c596423d844208f465a472982d60a241a945478efe03f229ac5a10ce108f6658819b05c60da41b5836516b62cac15789d6844308846238c4b25de0d9c1b4836b06ca0b5c94782d900421684324825f195e151c11e828906a908f66688cbd18fe12241b3872906d60d94144835302e214d466c84bd07fa331c2778bab169e08f4585454786ce16841b5825f195e334465e8c7f0912066c65c828f06ce0dac1b28b33165a2cbc25e832f065a2ce42a38a4498af09e46764c47989e4ba46238c5698a31e7c0f74c4786ce0d94623828519fa0d52623d32318a2066c1b5836518b60a3c61dc36f165d30d63bd87df22d9088616482210b6616c46bd4221989e088461a8c7b0442313c61a8c4725de31b401e8c8518c530d661d92ef186a122424f8c671b9530d6642803d18693216105819a98770d9c1b482d925de326c6338ca7090e168461d8c85007a066c105826318ed325e243839298f7319c63d4c7794de074a631cc6303a931a62da85e498cf0d9c1b492ea8443313c62f82211919318e24580db2361088663182211a01318e0cd820b00720b249778d6518c609840e9879910921e6c3be8793100a1eac06d81bf051e21546ae8c67091618f48b5866108b6145c1fd8d7098cf0b246bd4c6399da340413188631af5313e1b38369251d311610581d498770d9c1b5930a986b29bc0ea4c2f8d3e197a5a6c489072529be97a879a84430d9c1b586012615073603c84ef07b9066e622840d188a07340cd8727033e0dac1b2840107ea109c1108c6318d2319c97f8635082a2ecc1578b4c8443067c622840107ea102463b8c3b14de07342d68c4f06d20dac8a081c7032a08849618063008a082410381d30b321e4c3cd87e50ede30bc0478029186a01dc98492e701a236046cd8c970bee03a41ee8daf07b530d60e68d050762342a617cc450802102463b8c3b189e0d9c1b5825704fe097c03a8099013a03446614221988a10041fa8c77187629bc0e685ad06ce0dac61a8221019a074c3cd876f2612026461780752655330e6dc815d1a8d30be0e68d05077230ba63bcc45071a4cc45374c4594de313c6228c7704c2095c661826318a1330e1388a6e9923317c1358d0098ef30ec63b8c3b14de07342d68c4f06d20dac3cd87e119860e4c97d83bd0756018c6c082070b3611dc38e819507e2100c2838d8f0902126c6c291bd1921330e0e68d57076a35aa622c1cd198631146ab4cc3839a0ef41d584071b0131de53781cd0b5a075a61dc1cd14de) (ReplayFast.packedGroup 6 0x2c7e1e08dda94e7156c2ac8d9a94ab00dc2d5871b0e26155c2ac849907261f7c4248a55096a2ffc602850f0a22196c6068a790c7218fc31e8703069231e46914a55893216ac2ad855901d211d431c865e92a70f04693494f8782335a421c0bb1ba20ed46c84821809a1b862df91568c43170413d924c8bf317246c840dd88f63742015c02b0176208451e80dd1ac10e8e05d83ab1b21037606e83a309e3120423c8d6e874711b41c2cd67091a371206ec38500f211b406e84ef1ace16ac01b83930fc61dc41d1809d029e057428b8d4b0dfa29ea1d1c26103ca0e8a228c6010c3103761c2807908da03746b385ab006e0e4c3ee87e30fca1dc41ee85f708a2343404e885d074709c466940dd81220e140c781970ab203741d181791a82057453943a38ab2156c5fa894f0aba2f542de8079070635c437e8cbf0cf200d43248d1b19be0384407800f0746356a06ec55d0ab22f542ab8bfb012216f41c280790cae063c0cb854d0b5600dc1c987dd0fc61f7c3f288050ee220a40e68cdf0b0e17d422d80dd01be11445398525012e05e436b8733016a06b419486e10cf221cc3248c29030911462ab855917f6053c0ae88430a3a29ec13086fd03ca09c465d438588da02446cf8da71abe16ac01b848107261f7440285bd08220e146318d1f0c9219e437e8a5502ba35121c2c42b1b4e11b46cf8481006e16ac1c987dd070a155c2ad855d09e22c7c5fb8bd712a6114422980b71afe17241d1878f0ea2188403b841d100217e258fcda70a1e14445c58a558122063c0cb86170dfa07940bc8d45199209d451d4a3d8b864b4a421c5570ab2210c5fd8b0b0a3a185c60048438aae156428d851f1636185c60f482188da02440c781970ab2328c64a8175193a13bc421882114e5210e64a8ca308da327427785570ab20574645884317f6147437e8c00908711b464e88218902323c2e1839723cd00ae04880bb031e065c23b8843194632540ba8079005628f42538c8f0b5600dc1c987dd0fc61dc43ce809d02ba322c66c827f050a321c4108c80947b328c048818f032e05d42ac8c9d09de28f46448c810b5a295401a827f19da321a51ec5570ab228f458d815d184a322c37e8b1e991315641428a5594aa322a015c843192a02ec69487dd194602440c7819702ea02ec69586fd04c216f423b8359198632740158c89062a099c643402b89de098463188090fe207342bf8d1122aa00ac0278393191d34a66948d2b84e6322a694c2610122063c0cb8175192a33646514d1184e2320266fc4ef18c5336637e88050fca11dc1ac8cc3193a13bc0e68c630bee322418a8c869987129c61acc8f16270f046504843817611dc25984ab10862c4c61a8dd11b8e369c6b985f70b5600dc1c987dd0f5620146618ca51a520384320845909863642661c71b032e0c2c19291c71ae209ac66d4c35817611dc25984ab10862c4c0cb871b0e261c8461a8d9f1b4a357c2d5803707261f744028cc30b0e336468f8649194a0c9435b91ae99b312ac6cf8da508ee038466c4cc3900a1eac6618ca51a3e03843208cd988b2130c6bf4cc38e36065c1858325238e35c41358cc8986b1c6c0cb85f7186a359c27781cd0fee1fcc3da875718c6346c652830b064a471c6b8826b197d30d62fb85ab006e0e4c3ee87e30f561f943ce81cd186a32946918cc31042334a661c1e51ae209846a5830d233132963248c7981ce0b7261ac71b032e0c2c19291c71ae209ac6694b139a060f046884843895612cc23b80910176063c0cb85591086217465f8cdb19a633242d58037072613bc3ee880518c632cc32480e705ba0c540bc8a551975217613d81e4908712ac2598477017616b401a827110ba09fc6b088430aae156c2ac8d6f1ace357c2778b1b09ba2c4a42ec477096612ac1388091031e065c2ac817910ba359c6af8d731a822e362778a5582ba295a42ec0350b5a210e1c985ad0fc61e74661477b8b8a1de602191548d4b1a9443288428ed713bc535839914f91d562ac855d082a13bc53545478eae1d52141c2831b7911be253846c817702ec63c846f22c23752237c40d1af102ee05d8dab08de1dac6ef85471af21de42368dc909de12042ac855717f6295426e8dd48ef3151c6bc8037017636ac3b58ddf00f20e0c52a855b0ab211dc3bc8dc9071646142558d2b194a070c06c815901f21ddc3a883a11b291de65c68a548a8f29543bc84a70a8d1de63b58ddf0b7a02ec6d5846d1b921de49698ca48ef302440c781970ab203d40ac817509de1214539476ba2c6217465286fb14aa1dac25185468ed700cc05d8dab00f2155c2ac854b1b72100c0a78dbf02021ddc3bc877b0fca1dac3ef8097072615fc21883da90bb29542588d8f0a8d11be6f2885d1bbe11bc61a8d8f1b9210246bc848719b2337c2d88035072600d42d88d8f1b9218f42ab85590fc61f7c3ce884903ae198413a86d71b02354a66ccd8f1b9218f405d8dab00f2155c2ac85c1081235e401b85af090e0e4c3f187df0ee2212433086d70a96053c9268261013930d62378a55094a151e5c68dc888df37942ad8559194a00cc8cd846f186a0e2c8c284a11a5635e406c854722d930d66f2846f081212ea237cca5006611bc6e48c350ef61f7c8b44c3581b6466c01985570ab203e466c814f1aa61c042a5446fa336156c2ac846f01ae)) (q (ReplayFast.packedGroup 6 0x29d66a88a7497af101c6d840838f1e17c40414bc7845201ca537c01322a929562778cf10399214e1da80048eb706f442991a110a915361d58004892312442428dc4800b001461c83cd1b190b961a487028163039c0884005816233142d682e51b061774203840308020fc46328d911ab60014019858d093629ba172c6350aae15745bf842d172d09f60b59276816333cc058858f04524852058c7130e4217746798d31016233143ac8c1c816302c468e8d310e261c842ee82e51ab609f45068c1d0e261c842e184b30d6e4a72172cd31043e16b401e81d50f361f8401e85ad016234746d78d87072611ec6c6427d816234746d78d871a6200e410f85ad03aa1e6c3be8d8d02a7036c23f80fc816333cc031806b18560fdc39281a1033a153439081c3059234c417a8205040e08241148cc5053616b48a08d7f07062f5c6cc8bc701b200e40ea87930f361edc3be876f14aa361c32082cd059e09f41728c6504e201e43a8809d013204dc0a980b10eb509f68a08d7f07060b240e18081186a09f43db81c30f1e0b3c2f88d0a978f33cc1148cc50b5a082416481c307ee17740038a0d18ca2f1c0408d870c8230d40b5827d253130d604091411afe0e0c38d81971a860c8c13781d10f261e3c2f88c05850209725ebcd310e261c842ee865726312956642846c8eb308a496245f9a5a207522c2c03901f90fde2e485dd1b1a30cc0038c65186a361c1fb847908f617e42058a5487ef172461a8d871a621774619879117ae087c506800718ca011c6c6857d0b0a0f0452a83f70eb24b6c6cc8c0510b22184402879d03aa000c22d84ef081617e261ac5dd186628342e48d8d22d60f0452a4c33833a063c614c0f50259307698c8d98980b15f42c28c2e97ff07041328c5a97e72f5428c8be8978f12ac6c74b139aca3182506c00701763124589840d191d020e2ac855d01060faa3c8ca0d081e1e4259fc3b5075635ba506c791000e35942048c608b97172c14782e303d9217616d8326805700ac5444791800e1e449748d6518c210046354791800e1e449748c488f23170438d87131ae21e44300827b10ba1c0c30c47919ae202ec392871b03421c4c2ad818f032e15641928a0d17fe45ac60292e918a63174637829b06f218d45f98ca5096631543c88bc7061a0abc59f4bf398ba1c6c38985570aba1c0c63e86dd184e10b45f94c05881a31d25ffd2e918c128369748d64800f02ec002800707e20fd450683f507e202ec6028bff1ac530161fa83f107f202ec5ff8091031e065c65f8d731ae235040bc815d01a202ec31a8994967b09b4510c15d0139283664c83bd191d21be251846c9087171c025926089eb08248db402b984614446134007806a02ec00285590aba09c42c6879b0ede17fc1f883f507d62ffc03a8cfd1ac5001601584f5000e0012165c14f0139001e003840901762fd463c886f1acd001e05d84b1081200d42d68bf5000e0b2c3f1879d0b1b00d42d6827122e90b2e1e08842800f35bc1e384031ac5001601584f517ea02ec1658005000e00dc2048d5f1ace32fc52a8a0d08ee12c46be8d6f0b5218f434e8d6b04f6340c2fb858d1092197a506cbf50812359c05d886f8806358c31a80d10f23156c2ac8a208c7312bc67342cb8596195c01584f501761c4c39086390f22307435785570aba100c5068cce8f2309846b54639805613d420480bb059616a45fa80910e3606840cb86391abe359c65f8a55070618f40258d710b8235046b5827b011e0c9468181c10bee4ca43c8830d0f5e346c42a80e710de0b5c14781e303f233ba31ccb3d0c7235aa59ec0bb0b522fd46698cc9090e01e42018393186a333a31cc0bb0b521c9438d81a10e26063c0cb8d7104f60de414d8325167a30141c986390fc61dc4201809901a23522602cbf5090e124c6e24639817616a45fa83930fc61f7c3b88849013218e4068863d080636c259ec07900ee342231cc099013a329c330833917520acc59e42cb805613d405d82cb0c7210242018c290796358a31cc409185230ca165c2cb04c209cc31c8c2503ca32ea31ccce11ae23552165cc79081232fc6be8d71241621742588a79180a35045d582291a06346c3b3863919de34bc18682e30f6e0b2a63ccc29017530d6068926c9853100c5ff4a21942628842248a1c984b05bc2ab85590962377260ec69f196d3036300825c980b155c2ac86fb0962152c0a7809d25ce01e4684885d19912ffe1d583bd1b052fd62528d8e97af17246624a798c9212c45d548439ade376c64b8dc489eb00ac64a8c930806326420a8c9901761574989402b817600ac27a8c348f131e245ff44f589ea02ea3c4cc050a2229e227ac40119320ec4649402b8056210c27a878917ae45ac05d87130e421abc5fa916b181a13bc1da8d86981b155c2ad8559183a13746094bf58aae15642ae8dc509de30745f3842d18192f5e421802b09ea1e248b580bb17ae1a745fa4c0d880236da5fac0bb1b1a10041d88db697af155c2ad85591bb6373427784e909c2303a58fcbd71bb61a8c69e4789817636941da8d7e8eb317246bf400d89de0e0c0e687f30eb21d5c3c4800d08b529562e48d5a8a8f0e0c66f80e10a8d13d605d8a551ade0ed46ad44f389ea13cc7764a558e4200ac38986af108602ec58f8a5517af1a7c34e8d3a963f2c7c05d4a5594aa) (ReplayFast.packedGroup 6 0x321c7da4579813e2c042da85bd0e221c7c4e082af15b615e43578b2709d21dd459045798e2215e43bac1b90c6f039420185768af31c7c3548af5138218bc5848b21255e20d440a8b9925162c5a04fc09f1a5111be21787370bbe138431b87d1079d027e2da85bd0e221c7c23782bd227a11bc800873f058e0af4317861b0e3e380c2ef863710a221942bc89b505fa027c270928b137915e638f86a888df16d42de87110e3e1ac4800862f08de1c64388861b0e3e18443ba82bf246e27d450187370bbe155421786a9037218dc4f5884f06c21a0442092c10d7627cc4fd814d0a52141c1f885788eeb18bc30d871f15ee380c4db8d53160a1aa42aa87370bbe26d431b83610d02215c427884110021aec3ba8afd0a522042800c2a315ad11be2e085b50b7a1c4438f846f20021ac491b5001857e0af44fe82a30c5e27d421984450bbe3ed41318233052a401a723cc8704c640041d58ffa88df16d42de8ad70c5e1c4430d871f1412391c237884d2279391e388861b0e3e2bfc4db81ad1c8e44f63588d52a26f32148624c87990e3e627b2ce5b1a513d5e2838501028e475a426c5df035e2132795c74124261f6a72dc5c10b6a08e2723c5df1099389629c85768307060c20f4da5a38a369270bc2a3264d34f64e08d3d16012136274884c9c1700f41c9484d8e7a21342b547f9851e2152091c12305ed1f9e3fc87e698a710e44df4c51807a075257dcc510f251f463e8885695ef2bdc16389b88eeb0b1c57b877515f52dfe4f2843116fd1dd61cc8c5281ab06b4274856b0eea0352683c5d11a0d380e21e842f137138067fd9001075a385a579c3b721cd26d657982c7136936560778d949bf7151490d4def806a377c9844de5806a026c6efc79703a5377642985ec9b37366c2834d419a822a9215bcaed056e27926a0ca8d057e2672545c2a115162a444e082ab15b534a615a8d41152234a44e04ba598122eec17e8ba49bab0af415f89f695532ad417e8aa8939308941088f6485470a8c15e82bf054e27226e5cdcb1c4a08547064dcb844e084c7e44dc9844608446fd4dbf84a20d526a2ca2d05762f3a150c2a1057e0a9c15c899a856b351415a82bd057e26826decdbd1b7e0f241dd8e009b7f3e641e18e049b7b381c7d883bf1f3936e60a683269b57381c1098f629acb02fc6b24da78e2244c26d2ce57227a38e26cfce471cb60eac71e4d9b829a050c1ac42a19b3626ac15089d09b370a9415b8a969b3327941528b369b2b0c5c16e4c3d96ea0aec4f242a3987a27fc15189d09a8b351415a89aa98fb3cac63e8f5a9b0f03447394d819ce203347024a8b95160ab416289b083df45640f74a8b93320acc5454d7f87523e826bccd791afe38041d48e029aff0edc1e18f969af3381c7ce83ad1f49097618c825c9acb020414b4d6193660b1c5724d5f9fa2462c3ed4d558e82492c3ed4d539606354616389c29a972b5415989b295af2b5c15982b1136d2b5e56b82c713612c1658282c713891aa60f98878813f1a04354409b813e000404d4d4585760adc55a4d43886a2c226a0cd41136e0b0c4cc4d41858a0b1c547484d906e213431b4d3d855e2b6a698c2950c6134ae07582da83bb012c0ee4d2985822c0268fc29504b1151e0e1854698ff190463f438387064ca268ed2bf24e9205e8e48816985f16a461745658a1a15922e5c2150b952cf603b8b3c969b00ec5a64ccb806a332a382c4310e0920ee01c883a9a3706a495448818312220240ec4df1039322e2e98c8a98d703bc6354c478b66311a3b5c5110ed5344e01c81d49a2300dc1c94bf99b962fe2686c5112549342e0619136965b10bc90841f989462cb2090c12103f134262e18d1286230ccc1884b9d83522e7242ac1c110a91f6e3a087da992f010c64b4c5d88863172681c281254133f607a879099e712ac9664cf184de098c7fa4cef86aa0d6c0a0832699db16cc24d8c4699cf4a9c10b82251c1533660258cc982de0442662c0e30221330e02092da99771a549464ca78ba617543954c4b841a312a577c51d15dd328e0d992ac9933020403e829a992f08bc0f04c95a21244ac2779120992706d42ba4c8f8b3a16542f24beb97d60efc1d990ac97d739041d38e38941706440c481749413282c5048431087a2faa504ca0b141210bc51346038c060faa645c5fb0b6a169a505c43b087210b450541f983f20bda644c223254d320664080d301a237ba640ce4d019a3b1263ec499093e3d5a63ccc8918f232041dc8c7c98f3322463c8e35076238ea644cc8b1902322463e4c8b98f238ca644cc81079642aa63ecc7d218532061df8c80990f0eac1de8fa0990b32141d583a72239321687d83bd21d132061e283ad21cd31f61e583b3216131e663c8e51075638fa63cc3bd074e3912637c22f22fd31ae0cb819518cb494416e4c618c4e169a62ec52907c246442bc81870316141c62dc7190f51314e05a84370c3a107a0ddc1bb0e9a15da623c03d188d3126040825c98731d0c35748538e9644c23b5c1390ea9159626b886b24ae15923aac1a902c111be15e82c7137d0016002818f032e177461c846f1892214c6398dc5000e03d420481750bba001c6e881590ab615642ae875507da1dac6d247559b6e1d541fa8da49893103461ccb3f000930d606d80d91a4530ae2ad85590c8e11d260ec6490ce5)))) (q (q (ReplayFast.packedGroup 6 0x45f46a0cd451a822dd28becae513660b1c57651758b1e166430c516d93662bb41628a8ca2d717f430c434d869a2dda002c005017545a60dc8e258e9203923b1c5b30912036c67f4101819a09c43b1806c81f7040400180fa984f2e245b682c713bd2aae06d80d9203128ce5198ab906662aaa544c32f1511207660d8c270a2e2a12302c50d1039176630285d89a3f06e471246958c0a347a230c68d08c1048e34a8122a2c70d248ec44f38aa213ca8b0c55124c944a67e9820d1f3943ee2e990e78b7217a2834c96512e211244ac5045a08a42ac1da90c2a08b0f041d490e6976f0ea41e083bb21cd21c64388497092a11ec7a74a639772298c2888bb69e1309ac7fa4e91a25212247ad4e7782b203fc00580969a6309ac6234b5185520b0c5a8478d8bee1e3442a45d98bb234c2723ce771c8d37a66f483c51d2139561e283ad21f538f603d93029c6f3a947c9826b1fed1d8e3b181ce91e30ab416188f09bef3c0c78684871e11080e2ec82028917122c24f848920d1122e822848b207937d671b8df51bee121c6fc4e379c6e127c2448e549c6f38f42458e368cc318f43305159a2a2256c26c8966a2a31384273894c9c63174c565c5b50bd12aa65548ad095932b2c27084e915910efe1df8e311c4e0ef471543bf877e0f2c1e29074877f41f41df9096a283454c098513d80ee09ac9204f4d8bbe4452794cf4d090e3ca2426c439109937be1358deea26f03a432a47cd973a1f34921500b83b201c411c50078b7a3072353c4610d4d2d660c88199011e454a5a1cb59058e2d0a7f2c65909ca14648c149f380b607c24c5c98b131a0ccc4f94c8389c23ba24c5c32f0672262a5e8d31b17a22eea5accb43055e2d625e8c2af16a1272e4e589f69797418434e9062978341745abd1170d3e44524e5ca130562272a532c50f14c92d560d7856a96a72d4c3889131145d2d4e3889131144d27564ea8a029697184c2d34b49847208cc0378206930f0ac44c349d793b6279c17e89d6948f0acc5234b4397a20acc5a54b2f91520ac444b4a27944e271a517cc83058e0acc5974a2793ca0ac44ed49d593aa0ac45174a1d837203924fcc577080a03924e6ca1d13f227324e7ca27139d287650e82b3055e2f02513cb49058e401a50ecb43058e2d4a4e7c9cf144d27e64fc82b114392d265e582af16a9274e7f289d3179e0abc5ab49d393a62d227f2cfe51459401e1598b44a00314b423a84ba939f273c15889fc9fcb274c5004f7181d212d27b3ce7d051e3a1a5d9c7190e3e2eca7b2cee3006a398a774d04d20da0eac81f4afd8a3a2bf2764c03d00723c9a39dc73b06e9395e32482da9c9b393472b83cb0762390272bce57076643ca726ce4d21c60ee488a4e7fa0160a3c7f54e779cee0f041e68e269cef41f41e18e309c8f428483c83c51c59380e5f58e4d217e0eb48714bc98b721f4a5d4cbd114ce0ccc5d44a6994d214445e44d619a7a380c4bc4d3d89d235825e1cbc309c234f2701c4dd12cd358627089609aab16d43e94d53851e3ba2678c7270e321c943888cf0987b0c9c1ab407f80fe01f40d1431781de0c5c16b41838cfe0e640c184cc88d711ac2824acb959e137456541ab835630f46a2c2bb057a279261ec1ab0e2244c461e8d41857e276a61ec1ab0e2244c461e4d3d89b22ef25e1cbc309ce2ed2678c5db040d339e6788f9104ca3db2630c193064d2c768a791d496330e2c95b897285f3006c0619238857307240e381cb05f10ade6a082b9056d2c5e37e8678961306e493c4b01887626e257bcaf7226d2bd621685629483086470841ab963206ac38891311a7918c62cd85a10c61027e04f886488c7118c1f0850090cb17ec30c4851838e072c179481586220ccc09b927a8fa7174c2f245278f06057a176c62b18c106ae3178b191612155404f88e111c6472440a87110e3e270405a886522621aa45808af506ba06ac2308b17022a20d459382fd05da2c840dc85771c4a45442938b2914822c7419c886702721f4a176c9c10356214417648358e221c7c67342ed8e820bf426f856b05da20d2432c62f16322c244e080b5102a186c38f8b0f0d522bd49458431162e13643fe46a791ce169a176c86505da195c3534d4383ea01a2673c6670d652c666d38d6091cf0e2c26748e591ca239c2d348159b4e34a23e0c80116590bb634181150e321c7c40a87c105d92c568be906c8997132c59184dd1631132e27484e116290bb626582ed088e0b2432a446188c2133a644cc8919cd321e2158562937310b44dc46af9c8e1abc1319006990b445485f83ab21c52ece284819109a51ff608a87fc960b196454f4afda4ce47523fec3990d061ff257bcc8521ae0ec48594ad995b23ed41058fe495b3086c10a8f6093f70c5412c46e9a4ce1ba204fcda7013d27d608a84ca93df359491c49bda3ea15a24dbc2a7057e271a4dac1f30465215e7b882671ced21466a189c0856f0adc6a0484f9d921a7c7654811902239a41318e7e902309c41338f668af315e415f82b315b115e64e782a7137d027e04f8d2881ab14a42b9409f8b6a16f4388871f0d623d942bc809f01aa1c443ba47fd8ffa107a06ac2a30c5e01ac2df85c10b6a1c7c6a2844514121abc137827101aa0aec51386a9035e13a44f78d5481ab28245e58bb313fe1ce405a80d48fa309bc1398e728d5f) (q (ReplayFast.packedGroup 6 0x15442a9845f182210f450c445f87d21d1422f869703021c3c06a842b1aee19c46ac84a7095a281c269445f83020fa421592a508be1c3c08e81b91d1204b46e984ce88bf15442a9854f181e1d24609418187d211843a687450e92117c06a86490e1e195c384855103021c1c2a9842b0a6230545df8c131d12142c346864305fa48c45d3468d8aa2154c1948339065e29f449d8bac8c871b8c91d873a8a630fa406a86470e1e133a230c45f01aa191c1f4870f0aa2154c2a784cf181d117e1f4871112d50fa606a842b08be14c434683e90c8e190c367846118b6134a230c5510a9e1182367c3e90d1a14c422f85510a9e0f84230c46117f50fa66bb842b0d1a30843678be30a62117c2a7895507d11b3e1c583890d9d30865f1868d0a62117c06a85510a9e10ac5fd84a318452f8e2a78be30a624a825f1c42b07c249ca5f0c3e124fd1a3634685310aa2153c2a98c0f07c215442a78553181e10ac939468d8a62154c2a7845f17ee15442968c0e8a6310ac50e445f8856117c2b985310a7a117a298c0d508ee1a3434b867488bf1a3434b847701aa19d42a8854f0aa6117c60780d5085614c42a8854f0aa6303c363847707c23d5c323922e8d1b117c2a9854f0d1a2e3a511c647169d1a3662e845f0aa2154c2158c2088bf1a34952845f031610ac072468d8d1a25ae21583e108411a3622f81990e3e135222fc0d508be25ac38f868d1437191c267468d8e3e239c06a868d0b7a0bb24b5c42b084d1a362a8854f085628744b5445f8856365c6bb80d50856308c323871f11ce189c31585a70a9e317493e40d58856288c22f80d50856288c22f868d0e1e14a42ba818909a9281e0c485748d1b15542a9868d17c610f4503468d88be31745114469828e00a222fca231aee15542a9854f14362f844a189451ab21a3461b83970a5a117c34886cb08d249e42d34c3798820ebc1e48c369883362c1d98c408d1b153c2aa8a1b0aa64a2c5f0446988d21a3426743e985da108421383e9033248fc2d34a1ba3b2288c50d846908be0e2c6bb842b1ab2455c1f0801705da10826accd591ada0e9c6c54d59875e0eec6ac52a78e221acc3e94a1b8aa6153c50d51d98aa6153c8ec8b8e98b706440cc8c5b0a1147662158c229b2f0f843d44c2389a2133c0cc871f084d30868b48c1297ab1d148ec4a23a54a10ac5118bb38a6e3a22511d2a51b2e15442158bb30ae61d243a28a2297674a942158a1d254a14f45ea8d9708561c443a4842717652f566cb85510856062c2ba8e2501ca1d1429b8a23944610f45fe8c210cb2308a5d9c5550aa22ecc5ea4a23941e288c32c8a24a543154495052a58aa2153c950cc1b087a287a946c42108461c7c0cc84d2a4fb229421e8974a4e71084211871924e548be28085030e3249f260bc14d245d2f9e298850092ab14b44aa4a1b943610f460b4bb38aaa15445f346cf97661082365c6cb0d9e169a943c5b109061b743304be98baa1a342d34be797ce19645f4527b809a12a48ab52798bfe1402406c80d10bd35de2df8d76a37b1d142b94dd98aaa15446ec4dd3894a46f26bbc5b51aee0ef41dd8dd29aef16d46bb83c71ad9376603c83d89b2f37641d78d96a4eb03a4014526d8d12133a166c6410599499e13d929e847f09cc186828f047d49962408c46996316cc658515d809e4572930cc970b764934097524b8d2e196433a912e8f1b1cf42b441c183821e32795c1af1e552f1e0218063178d490e1b4868b0e553a260dc857490af215c13882631d1144d689a82069da73ac475c83ab1da548fe34884d49c3f494416c4e1b8b624b5a70cce1f1c360ea470c5239922e242c327c65913cd192e327864b0e55486e346872b0c9e134a909c5d70409453e39786bd2486453c37152118c8a190c39544638d96118a8fec6c9064d34ee35d85130dbd34e669d8d39034547d634386850b4d2d2e3068b4aa3cf07cc937827b0465476629c8572a3971a2c354456b8e7a06b421f856a97a31c040ba4ab58d12135254bc541152e26ac1578ab493972f444e551c5994e17928bec5e51a8d36fe8bf85ec9a3b175c11843eb8bfe0faa651c74d1945320e02286e098fb042c54aca0b025928be11c82310bae31a2513c6e1082106d61bd81b5133728bc51345418a820b1c158899a8a832a5415989a0836b06d429f91c518fa04240818c8322fa06ec2bb85410e2204c48a291cb026204640e491411a3a36fa8e5c27f2309471e3a48576a38b320c29f81b50aee04c43889286a3630424081836b23f6068c09f9234a197110c9514c8386d606d42ab8c7d024a320c09f80bf0345320e0da853f18fa15dc3a487110e1e06ec08481031d22007c03986a911ce323c1c38c83120f241c16389149d234afc01491fb00c60a7263ec53f036a46c42bb4ad19d22432c63e4ab7956e26b41638ad09f93082c10b8fc8a36345f40da853f02ea064c09f814102f61c4414d827f181946be0e3829e96ff2dfc21e842f13b9350e0378d42a3432e7c4f482c716f1466e3cb92e6a317110c21245358b7a14d430c51858b46165430c517f84622c3e2eb85e495f3166c2f249bb93762be416382bb161d26ee4dd89f69bab28b415d8b269377284c15e89ba95f32be46ea8bba9d233a4486b517d8a7e06d4203857496072c0c91b8bce9907275c4568c83114111be30e846e9a8b) (ReplayFast.packedGroup 6 0x36d41358077012a10d4598424383d235343a68c9a844307a46a6836706ca053c1ab861706a507a603a857d031a065419481e9193e4bc4121815702b60884638424384860d9c1b28a4d149e0cac30b8ae2848707a464f832900ea15f41b3818d032a0d94121840b25da31c2121c1e9193e0ca41b3818d032a0d946e7817702b633da0f4c0750afa01340f48cd50c720d9c1b4928f1a4a090c6eb81e919aa0ca438e8715031a06541b28dcf0e061b745b48b79061a0cb46878a5f18ae05e2121c0750afa07a44218cd483d301d42be847300ea15f40f484b30b860ca438e818d032a142c12186790c8e370c282840d07ea31c40bc8b8d1b45090e03a857d065206340ca8617081a090c0bc8ae283d30d9c03a857d009a0ca438e8715031a06541b28dd703d2370c07484a90222128c6e7870302f21b745b48b79065602b457844a380ea10242be41e99bae0d9c1b480750afa066c38e871506d60d940f484738812373a0f4c5b10652142c36e92870e062de45b18b3910c22da40f4879d0656074219ec0791441090e1348ce31a1d08fe130819b0e9a21ac68742218816373a03ac23f193e08840488075071a06340ca833d1a9a05cc12181571a4a319c9778dd70976125c529424380ea0884048823f067a35349918d0f061a090a19ec367031a06541b2828506a62f441aa4243847e327c110809106ce06340ca8d4d02e61bd211fc0752646343c0cd836706d635c46278d4d16563492110c07525d231c203ac075044231c416592ca844301d43a68d0f047e1bf466a803d03360d9c1b2826b06ae053c8cd8cb080eb08fc66a82211a4a00f42d9836706d6353419e827510c6075c3cd876f0486343c300825f00ea026406884031b69090e13a81d70f261edc3d58077061a090c63f91990b0e370c6d182cf0c8e128c27f80d708e50cf619e8cd5044234946a6823f0b7a00f42d9836b18e24b2c6818d0f061a09a463f8dc30c8e12ac33c433d99aa08846928d4d047e00f42d9836b0dae1bec4318c712596340c6228d0f0f320c3413487cf18fe0cf46e1814f01d212ac89948639b9e335411f803d0b661c740ca827503ae4994676879b1b86327c3b78cf3167a141c9838d0e847f08fc6eb47298932344211fccd5044234940cd836706d64b2c11f8c711a06343c1658b2b1a990b2e1b383650e5108fe1b38365174e12646e7823f10c6353211fcba7090e370c07484770442349401e836706d609d45d187930f361eac3b7823f1a1e180412f801300ea0b2c088423f847e066a5d3cba70e9a34c4687486382de33d2110d2ef1b86319c6eb838d04420d9c1b4836b251e0b6416b8c9f0b42008412f8d0f04d6218a5d3cd4d04ea311a281c55b24a5119619991d4828f051c2328502974716c466e4b3b845a355414e4b1d8b663442582c04124e917be91084070bdd2bee8ba91f695b7163c2cd867895af1a2c35b448b891637da56acb05154d0b3607082cc94fb17842f185a687d70fac2084a458b3e165c2f2479788f6124c7674095806a075c3cb8094943716ac2d7912e943340fc83284891e150c3e1978b1d061d1cee39d90ac8bcf16742ca85e6940f167c2cb85e692d716642c885e492ab07248d7493b8a7e324a409c68b05e91c1e34588788deb055c526458d8066055c04e457d86d615f42c68ce31a0231b41328ad48b1b15f4194818d032a0dac2c6827b050e34046368c5f0dea34646278c8d02e6055c52246f583360d9c1b4836b061a31ec59d458d8dea31b41408c5f04c2066c65e820b006a073c3cd876f06ce0dac63693051aba01e404c857d1a5a0dbc1b3836b18da180412f802103360da41b282b30b1a34641718ba28deb15f41b58365187634b22c6c36706d20b5a2bec19b1a7e1d346808c6d0afa30c4029821310260984144828518be30b43838cbc8afb34fc3a68c6d1a020dac1b2858d0afa325c65e826315ae2b6a2bec74d18da34040cd826105120a1462f8cbd0dea00d41058d5d10aa1eb43d587a10f26074c2be85b103da31ec6bd458d9a7e35d4409826105120a1462f8cbd006a16343cd876f0c2e317c997836706ca0b2c1ab48139a7e204c69f874d18da0dac680826715a9204e1b3836518be32ac965474d84fe338a37ad307012232f46488035265e066c37a805b1aad1bd6680819b18da082c37a43a3808233140b3916e83c3012c0f040dd92aa36ec2008d73074610046b980dd19b631bc4098c4281bb24ec6b980dd0e9a311a4aac5570aba282249dcd91080236ec1d78dd081bb11dc49d8de308da03746e3493b89263742435c28f0e0d204e1d68d908e9b09c463a840d080e35cc6dd83a71b2117e62d885f90cc11ba639986e88e7743d424390ea88b718f422d4709807a00ec76c470780ee1bd637a857f0afa07be0f782408deb074c36787930b061eac12046cf95f6074a346c1b90259190e28e81a9230511a6289886a88bf06248c643e9903e204a0c0c66f0cce169a06ac3e901aa10ac6ac81810a5211a42e185750ae6061c3a4845f0c8e129c338418181aa35642e183e9030215542a8855308562f7c32184ad0a7a06e40728e250e1e286c338464388563a241f444698e8a14ac2b9445f8a0a1c342b9414b829611a21f4ca09030303542de842b07d2117c0c080d523221bd429686788a632a1421e899288c310ac5d9445fa54a))) (q (q (ReplayFast.packedGroup 6 0x23246b8908691930ca41b781c383d22262018c3871b4a16542ce8031041217a2018ce41060a0e1c6d2838b006208ac5ce91f922ca2e644688399119900c618280311c82384443a87a50f8a0e1c6d285950b3a00642f48c8f1c4645542d280271206070c34582f311d60b74123926e860b0c144f9823111911ff61c38c8f1b490c161c38d790b662d9c0188da50ffa0eb410c830520991ff671183871af2085c2d98b6700623694182c5950b3a232448181d503e61e6447587c50bca070e34b830505622452018c387003e16741c582e1038635e40188e410ffa081c5cc81351c460bf448489e7073249b448647fd8b4a0b8401382db1881070e2d282e1004e0b6c1c38da5173a3102018c5a505c2009c16d838717d6310410c85b307160eb487585a505c2009c16d902101c2070c018801f06fa16741038b99026a413417e89e71212075448a879324da187405b87fd1219310662083ad204241341718fd898830e1c70c8e2305c638425cec01f0b3a08ac1024b67806200f47034b3d8dfe19e2520c5950032078a4f9cdab04162902482c5b303a522d682b836f211d22c61c38389071642e4243910491271c5c38686b290eb17444f94497870e0e2c24b90d31eaa12248914783875a3ad2295c4c509f5119608e8b9c837714ac6224135913206ec09a84651166224448a81b30a16469c8c7891713ce1a043c182bf11b11e0e3988b99121218742aa8a5d1946241448892c11062468a232c1351132224461f87830b4a009c45a846514ba0b7409b446591820afc4584135913206ec4498891173204d405a8908826b461452e88910a1604d42d2802705ba240c09bc1b702362cf417a4135973221d452e83890716119409a8139026e24a4284870d226121d61c585530aaa30dc49f446594ba2d9c4298905122e21d44f3872f08c92d9e1b081a50ec2044c08a8b66973b0e2c2684b67871644c438784d31219224e61f8898910f247c8b289608e7b224c8b288a08e731ce427485628377226439e81ba8eab0e1c1c5912b2242120486841bb97321d544568c8f037622ac2ef889d085e229c22284e922291dae1c3838b21ee42c424090ec8eab22ac5cc889d085e0e241c58be711420e643aa88870ed64a0c87290d921c2229c277851d11463344457476b837611123aac1b3231d1cf644c876b0ea91cde39b89790e7a25fa39bc7370e7225da3c1c1b306ee16542d1834b0c311dae57191a723091d5644c8c410046006405788b306f629740488b99189e24443aa876b069a24c23b5cb9d10661e0c62b8d1b0ed6310a3aacb99189e2d9c3aa8511122e311448747558eaa315e19492b88eab04dc0d287550f0620cc2b4872d2261313e6278977086e2512627c435087e2522622c38907163342621c929026a4a22435c6bd10d52d9e5b38b9c98832e641c3838908220dec2224c3f8e8e44c261dcc3b0a3e14744ab4c3b9172146445f4c37823a1342483c5a5004e16541c380190716044433b8ad09133241c44c4c318372471a5f3c68911cd1b1e1c4838b0d8e2f9a5ccc62f18611c161cc8b9909ba1c12618c389018e10a2616c3870716308e88f90cf090e44b2610c38b09c6139c26c897924da258260ac22f2415304e0a1928898230e2430d861d085224f2607c61712b92f8e4ac82bf11b52efe1c480b3016a2efa5efc0ad23092f460639146979f24748b2894c977f24f48a388f6975f1f447c94bad83622fb25d4c33919ed2b3e6728cf6958f2b1c56784e715852b1e27484e3158d2e9e1978fe49747214c6944b8d8dee1bbc3954b698b7a2cd25adc9e709d22e1a501c347240526ae21c89aa939345bc0ba48d3a17e445c24f8f4290d714740d49224842b21ac4e482149197161c22a48c591a6231415888ca8bf717ec2fe872a861f280c1bc42c38d7a0c3a160c2c305812d46323867885832dd416089e485870b0c4ed82c515390b0e16182c713392d1e30a860f0b4d2d066c38fb0967b1c3c8c64b39858627da59ad1c90b4e180414d4b319e8603447314b2b8e861ada544cf9304e23a92530cba91512298419c8bae95130cb45444a498b224c524cac995055e2922581c71f0e221ada335c6650cd6169a571c34b23992b160c5829a956f326494c42c185822a92516cab7145a0b141618a00945b28b41608bce95732c0c6ea92371aa129365098ac505822eea510c2c5058e2ac23cbc7971d9a121c76a47f98ff23fea4e8cb5116820ab45dd48438c02210a251c5a1094526be2bd89d1135d280e0c5829c93a30aac15489fe935f27441608b4693433fbc7e3421590d63d7410a8f88933f400425f486b84363f22431c9a105fa267a421cc0d04b2021414e478d881e05da3a6c40f1d611bd60688271006a01e49204639844a085c7de45398c020a0462444ff85fe2d6a251c24b10ed11ce29c87450aed102e2cd85930bc9090e11691e1235617aa11fc63d1c3508863be80fa83d31d2c8ff4195835214443c6925709f502562c885a10cf101de03b89af058e2ae203bc2c3058a280a03ac1e91a9a01d42be807719aa0a148ae407780ea15f42df81e91a9a066c1b3818d032a0d9403b86fd06aa0d5c144820b18e200d411f8053187e330c1cb84ad02e901de0f48d4d0e9a343c11080750afa1c9c0cf8715031a0dac6eb85b1094615dc1218b35081a0fd42008c710f52) (ReplayFast.packedGroup 6 0xb3c2278057000200c400f837d01c206f42d9803d042e074c3c9879b0fca1e3c3b787e1058605c48438ea5075617448508fcd045a20ba0b8c5a50b2a0e1c1c5839308ee05c41d386790e7505c617583ab073617341cf85cf07160e4c23b83d709da15441818171080a152c8868db322d2119424384f70d4a259a181c4770b4a16541c586790f2d0bae75c840521c50b0e02b80010a160e2c03c809d01320f741ed81a50862032c09c839b0c46107c87587fb169a149a070c05701c2000202cc05700020164070cfa5074e1ae202cc00100ae016407041d788ee16942ca8b670cf21da485140e1871643ac1d38403221901660eb80e10016015c10b803d0afe074c3cc87c500b21e4c3f285f30bee17d4167844f0002142c1c4838b188e112c22683d90aaa0c0c1b9867d11ce257c60b86c7124e0b0c4b441d780ae00f42bf821703a61e4c4028c47090e000428585f50be61e643e281d706060dc43b18059059e113c1b9867d11ce0e3c17583070cfe2432175c80503ae16241be868305d611744b484f907aa34ec3a888731a0a22821c7c057090e00042a488d686e717cc2fa850b108e211442588390dca3f441b9853d12210dce45782c713050c0e02c82cf089e007c2ca859d026a2264184830310a606dc34082e1231a211c103874710961794372823311a90b3e396837322622262121c01f00320abc03988990466214c64741d78aa6154422e405986c20d7418140578002142c1be838707120e2c6b68d69215a42e48638f9d048611dc16780f5072213e422683a11d6200d403c83df071e075c81f805900ae1e6c3b7809d013206943af878102be113e19487fc87bf16941c385b11756434a1d0c40f00010e4600083871f3a0e2c8638389217242b41d0840f1d6200d41c8857f0b06161c0eb87930ea6201422e800909a20e921c8c3871f3a000412182cf081e3ac401a8497037a0e2c8638389217242b41be839101c2113c80d8a7921a616c40eb87930fca1e3c1cd83de874300041678497070e3e7412184770716431c1c490b9215a009c1be83a10896151c1c88035258e3ac22a3c387071242e41be857f071e1d32268c415080642fa1c8c1bd07220e741cc800f0ea2203c3c984d0872306f41ef83910fee1fcc1d0879d0eae134665c845c892f0e1c1c490b900f21d321c8c00f0fee0f7a167c00104860b3c24b4383919241e2167c4770b4a2eaa121c3870486434c1c18f9d00020b3c258890a859f0e2c1c390c701c206f47648f270ffe0e2c1c390c701c219041c490b9215a008c2d1837d0f6e2014167845906160e843a8807b00f23ffc6028eb084870e1c1c182c91f3a00c42ca859d0b6240fc1c881d1043e44a412190d087230e2c1c390c70c820b2401885950b3a1e4c3cc87b710920b3461782e321a2090c7e9438f837a13421c1c387215a0e2485c838b218e3e7480d838f21a618f42d881bd0b4a009c16d82dd22ca0c2c486839f07060e447ff44d1806a01e49234391870e169480d802705ba0c5483c87fd11a10e3e2d280270b2a0e2c16d82dd22ca0e3c60e8387215a2364486839912122e641c89079068223ca1c8c387119240fa1c7c6fb000300c41c3838907162e741c790ad2172431c7ce84ef00022ea425b812509a20e241c5890f121a4a24280839903261c64214890880030e2c1c390c7215a006400f803100e6082423b8483090a434c7939149119a406c00085ad21a208b47e9839105c61e943dd82cc80030e2c1c390c7003e0064018807308ee120c86984851e4e233480d80e122920e2485c84ef0412151c0008754919b00c409388cc8eab0e2c1c390c7071242e427790ad0c8207443c987e5100a11741cc83d88a8f007c00c8031024e11dc1c58387218e42b4039820903a61e4c3cf880507223f4c11687550b92233480d864101c2151c1d0845c919b165494e87ed231e472c47945478f6e06f41c58387218e0e2485c837d0c8203843c782cf0ea217dc185807917d50e4602d85d103e20b8417187ed20350e3e00c801f006201cc1048b9d070e0e2c2a391df0902126424d838f072243ac8918f4b119a074c1d5879322421e7c1168fe700b617440f882e105c61fb481545478032007c018807304120e2c2a38bd31f71151e00c801f006201cc10483890a8e2f4c7d645478032007c018807304122e742a38bd38b662f4a2a3c01f003200c403985a5004e16747d283a707563ec47de822d1ec6016c2038e73006e01e42a38f7b05b61c1c6344c438ece31063f281cc97d73ffc29c8eb097530e241c58951188a4a24609850112ba061c386857718752e761c38fbb219e43c41d5912b070e433c01e85b321e200c400f80230b4600640398209045a074c8358feb0f26016c2e886cf0f3e0a3473f81f104be0b8c81683150ffa427a5b3c5a50b2a11dc33c8496959f2ea456749f390a62262481c85306ad235e01380190a86044437d8f5491a30e1c81f48cd871641923fec36f257222623b4c0270032332235cc4031f6112261c4838b220a122479e430591c60b1c159813511ad00c63fe8387006223347ce83051d62101c7014305870e00c471c802f060a08248568055071242e413880cd00f202643b486b900d923361c380310b2a006481f88c925c241e2182c3870b2a16742f48da4806304bc01883ad070e36946478305209a)) (q (ReplayFast.packedGroup 6 0x13644a8405d80ba119405b8d3c82a704d447c40b78a6e454202ec46500ba02dc0a9896702c214dc4a64161829e058418181c282c311dc01383870032058411f81111e1d0c0e19c853d12d1054e05b805d02a60c0c8d48899066a0ce426c8c0f11b50c1e5cc88f6860714dc05b4153816e017429b814f02a6242c11fc02700320e2c23b8302816f119405b82b1047d0c0e0b0847b02223c5a158c90b09ae244211fcc21129905861c3838b08fe125483b40b788ca142c1c4838b016e05844b0895f0352305c297892712d21af41888733066620543e480f510da3fa432b86e282c302dc26e8160832b00d411f4153870e0e2c0a941618a5a25b20a9d077098641ca05bc05d016e054c4bc8945173223ec0f48899056225da0a9c0b708ca01740a984dd127e2e6447c82b112c9057e1c584c7099242120a9c89903d2358205bc47708ca01742858543016e054c09a889902be07a44b3415f82c2057c05a81e9035204e447f897f0e6e26141b186250d760614263819482c310cc0f4897e82bf07a4456415389ba25a421683390e8206a409c89bd0ad203d44198fe91096195c0a940b782720df41c3897912c222144bd86bb03860d740d3833906060c1c3c287eb22c2057c0b084fb083600cc06d8f8f20e602dc3ee8b1c860f0ce439a88730dc906162a881850f16211440f852a86070e241c5908109864232161c61f129102e605c82da848b249c60b895e82a71aec39a86e280bb0c0c02e815303af119448641538b4a009c0a982db09c213744f389110d164aca0a9c153071613841d48f77203e3a3481185b30c7a3f546884153870e0e2c80c84c3202902e61c591650236253409681b909ba255a02ec3030b4a009c2ca86570dfe0b0c339837105b60b7418a891707160e2460b890f0d760c2c5f3890d11060ca4285837d060e130c263845306e6075c7378edf1f3e3dac01b80790bee054c3738777025e1c1c43987ab0ea201ac0f3805d017209120ebcbe7121a130c00f80190706397c3b181d7025d0e0e93181b1112222cc0498c4686e70e1c1c48eab1f2e3fe48548f21006a09ac07e87b323310c1e1c5838906160b8434b838706e642dc7fe8eaf207a3e6c13591990f621f1410b830686e72f9c486838b09ba0ea41dd891121c215b49314371870e0e2c1b8837309860e0c7ba8e8b1df2404401a8aab02a61ddc40284590b02085c67f438386e20ea41b9c387202a3ddc77d87090b662d348d6815286e30e1c1c590190752407a181c477004e0e1c00c838b06063324438430388ee16942ca8b3c85d70004175827504d23a1a175c057000239cc1368f6e859f00f42d98cb519bd0b0e25887688453085c1088f6283c716cc62841c18f721f0c1834057800209842ca801922a900c609a88f6800300c41c3800100ae0b3c11790d1207e070486986b5262d0706000801925c60e1c02b8001207e169483c82c306de08a202bc0010b2a00640f181c10712015c8478001006216942ca85a30b3a0064117910920ae0a14971910b0d6a1a7c4724057838200042d283890652015c8859057116a2324114c89916ee46d202bc1c100ae00dc45885af072616bc0e088b107160e24882863d000200c43ef884920ae30bc32f91090d2e08bc2f341c186060bac000803100ae165400c81e322aa31bc114828504f607041b887dd0f560dcc42a844f13410dce80183ab20190dc60708d1083830df41c590a32136421c8508fcd1fee18f42e4828f03810c0e000803100324b8c6378059060600c40008c6f00324b8c175805700f200dc01383710fc61dc404e833d029e044495c84b111320dbc83543718b4a16541c38d1108ee0dcc77443038002165400c915504f600c43ac92e305d6015c01b85a5070e0e2c18183711a2211dc50c8373919219da1b8c07901221f743f187ab0ee202742c691f117fe3bda181c079006e0df41c5909b210e3c647e68b4d01b606fc90742eb800200c42d280190b560b3c1178a1b20da4b8c85088c906de22645bb9296859f290400042c3870e0e0a02bc0010b2a00640f180010062008c1c383890716015c85c90c71d620b0c85f82872532101460990cf09de237a161c057070e0004018822f02e343441d890ac80af0004018822f070e3b4c774844f00ae016684383ab2141015e000859523750006000805700b205c4121917320b9090e1d3904c82e301647c280590712415c018801f003205c40ebc20900e505c603c805702e200dc48287930f361e7c3b780990032007c018807300b20e1c774822d1f8e090c683417180b2413207bcc85074e0ef487940e1870e0e2c39d83ab2242121c8974059889e05c402c80e10b0205c402b8001071600f410b81d30f261e6c3b787e101ee1c0484d863d0df6428a07bc58100ae0e4c3f2858b0b0e015c000850b06fa0e2c0eb90eb074e44342028ecd00f20f6c1ee809d01320e7409c86bf09f606943a8882301ee1e1a0ebc63d03ad05c602b800107123eb484785b3007a085c0e9879b0fc20e4c23b876909110166227800100b205c416782c30e023e4a161c057006e0df40de85b3042e074c3c9879b0fca1e3c3b787e105850b3e02b800105d616cc01e82ce85d73e9473983a7080a3ec2167c0010e02015c018801f06fa3e4c8438ea5037a085c1d581d321421e4c417878f045a17447e6417180b2) (ReplayFast.packedGroup 6 0xe2c94688a1029e25820bfc42b054a0e241c589410a7e4a344b688a3029f10fc834413b826e10ac1c3838917be104209bc137085616942ca82a50ce20dc41c38389071604ec0a7817f035e19644618b190a2a43248578449082a25a4946894a835f0e1c1c590d5219a13bc45e851f163105fe2d28595054a19c405c8371070e24c449486590a2643520a7c5a50b2a0a9433880b906e20e1c1c4838b182e49cc49889230cb2474a09dc5a50b2a0a943388371070e0e2c09d90cd0cb222bc21e898282770a9405c8389071604ec2a58c171256225421f892e82770a942948465029e112409d88a2829f228409dc43d20d104de2d28595054a19c41c38389026e48e485d413787120e2c09b8487074e436a09bc5a50b2a0a943388389074e437a013c5a5004e0b6c8b1411384b6474205cc113036a02e2089c137116502e609b88b3122204ec152890b18260dc40a7872f0d7a16942ca82a5022619c4185805d004e008c2d1838707120e2c32c8519035e47a405c813505be097c817900f061a4294371816b10e6104441c8c868277142c1b8814f0e5e1af41af82a500ba14cc05c813b047e255c48e854f02fe0c0c09a893d11ee1894422883915e904ee285853302760dc40a7838b1222075c33e84ce83af142c0eb854f0cb21cbc35e835f108221b436f41d7835e226409a86590a161cbc35e805d07120e2c30d81d7251a10a421581990ac6134c419870f10961b8c194920083af0e4416188f4835f1af40d78ba682ff0cbc17e8d5e827702e40a7837100ba04ec0bf8961062225b448f81d707d211a20bfc0b902760dcc486413b85920dc40a7872f0d7a0d7c152805d047e255c4a8894d123a0c0c09d893d02fe1f5c422862511ee04d4197830681730dc40a7872f0d7a0d7c152805d0716459416480b9047e255c4a8894d02760c0c49e817f0f961f5c422862511ee04d419787db06020c4c467823b24dd05fe41c88190fd6159c2b184fd02fe1054266430380ba2e6447b889f12b215ac30f916681730e2c8b282c906e2053c39786bd06be02e44b0831112da11a43f58303108902e60a783710cb20e2c8b282e10e5e1af41b9895f02760c141988fe50dc606bc43681350f9248cc05c437386e21814487430785fa1f6a09bc137029f044c48b4137829e0d7c1b882a507120e2c35e872f026e142c61d85170a3e254411f889f12b24a242808c5d0322064c38b893d177e30442698555108a1f044a64137854a242c15285a50b2a044c33886bd06e20ccc32c914f00ba190c0a7830b003e0e1c2ce838b060e42741ab835906da04d409b837b040e354c47d4307854a053c1c741138d8e0a9408980b7913e25645f182c7016d044e0898307073e14f428a82a50b4a165433b8372873f0e7c0898371054a14f46478465036a22e446088bb0bbe0e643b543d5836a22da1cfc30702260dc402e838907160e7c29e8949191e177c64a439f873e110c08943a1889224fa1cfc383022508fe1b882a5071608fa183c113060e0e0e1c383890a7a0e0c208430786e225c41528951022614f42218c8f1282177c3b5839908ca257a089c915121e044c48841d7889227d2089c7370226075a11fc67f0d022f3a0ebc6c10aa20d7c1b882a507120e2c44f86050a1a22840eb868102a621044188739085610cc946889c82a7187430f889d17322232089c13b0d8215441af8371054a01740d6843f0ad620c4089867f0aca054a089c11306e1054e420861d0c3e0c1c49e41138aa2054c02e856b107a20c40d6838b073e0e84420867d09a6044c3b080b3016a08fa1d0c61d0c3e08fe11f8b9901710e7e02e856b10621a04420861f11d60b1c09a43918c3a189447e438f804e00640884383804600649108617015d0dce02e8c2c86e322b4158897e854b0dc41b98023070e00641c4830504c222442a18383015e10442228b99054a23aa1c1c37111220c148d382bb11310c161b883050c2e222a182c3710c2e0c121bec42d087225221b9c7451a3d0dc602e918506c3098400041378b4a009c09b4303860625da09bc13723664ae2188c38b0cfe1a0444342c98aa615444af423f8716246c8b2893e83af0e2c39e40b9871623b48b288f880bb119405c805d03ae30c448841d7a2b235841c5805d070e12d42d285950372471c239867280bb103c02e41c3840a0a720c2c1b102e6057e0c8812c80bb119402e80b989ba243202ec05d0a6e244205bc34d11310176164805d047e0c440eb850b0a7a14a44ae89510d7604e4270895b22d207a40e184431132057c44f8959127a0d740d3873f0309017618881d700ba16940138cd90a7a02e405b423f847e075a188c4d903ad0b26610895682c30f1c858405d82c2075c02e831106c20dc4181855309820b242858d611842255c8d585430a8a14b448f897b117e25b434187310d76211c425837303870ca419c81c286e71cc4372437186ba0d8c09a88fa86c313740eb431182c2075c26e89768607187430f8945173223ea158c2c7056604d444c885311fd05860eb805d0a7a0b2429b80b789b21384285895b12ba14fc29491ab22d2058405b891d088604e435d8361022a227c4ac893d034a1cc40c2c0b50c3a06120a9c2c70566054a02ec46500ba0ac445d8545129a14fc61042b180ba08fc158854509ba22fa11fc5370a7e058626c88b8816f))))) (q (q (q (ReplayFast.packedGroup 6 0x146451244f78a16063c0cb81771b1e05e4056871b0e26155c2ae8703080e0ff420681e5141215646a48d9d1ac636c466784ef090209bc58544f3a49a16ec67e44dd831e065c0ba8b1301ea001a26ac01b00e5134625f8a730969133623e8b9a8993182c30883d689474a7438387ec892f17dc621833c89130304062838888ff469496e447d94b2145c5c941bb81ca06ec1598912855f1a2435941bb855e165c2cf917d038a071c0dd8888855f214c1574473815a37ea234c1b118f91196161867888c716f458b445f8b6e19e222ec5b50c311166046860904b5114e0628028843f16c410f8c2f25a20742227c0690051113638f87110d61112e2eb81c70b6e1ab48af92110c0e0d7202bc5d700ad00060008b34888700045b4443f800219aa219c001168d107e00084a2883b0004582441b800229f20c0c00103010fa60008b4a87bf000436543dd80022fa20a5c00102950f6e0008e90827b000409e43d7800247d21eac00123610e860009140873f00045ac42ed80020bb21c8c00119150e3e00088168717000491a438980024a6a1c3c00123110e0e00091c886fb00044404373800249a21b8c00122ed0db6000887686c7000443443618002467a08fc001023d0d7e000915280530004014435d8002169a198c33104c648f2198cf6d04ce39c2197c00122be181c0c042eb8c7e386a0d4c1a905d5053e247814e859f1204167432b86da2b3a189c0c31a850c462bd854085871d24161430d807a2412185c74116a90c1e2d78728860b14b4231430381aa3332179c001051a03948fd42f1806639da175c73315f90ae601a913c856f098415b42af81ca0ae415782b312710ae659780e485630ac407282af111d0ac695c80e512720acc44b42a985620aa449c80e5051a23c2158c0e5051a2312154c2a901c906b608e8ab4822b062c8c640e591d20ac4072844511d20c0c08a82f1060a10d44544115911e0bcc46388e9022a4afc38f82b90e2206b48988918835b23a408a830305d606b40e481c7052e066495f87190e4a1c441b585971a8e47143828ab512690bae6d392be835b4afc38882b1226224ca08ac30311d20c1c163830b06da0c1408a832f05d6185c4c04115816a06b40e381c9257e0a5c38f861b0e32064c0cc82b91242045417e897d156a1c144b141158e820d743ed8f2b0fae142c400841d07a61354283896312de1a0c08a84f2860f23a416381cb038e072495f82970e32318449643058562251a181c0e511d225d495f88a50e220b1c898893685e723a415882f306060bc44548435128d0c0e2cb859f041207140e385e915b10bce0728975058a2292178c0e511d20ac417982f111490bce07288e9056210fc21b894285e310cc44d42eb91c224e4195892c859314fc89f42c38a6e15ca158c0c70c5e2552072c8e9257e071c0e4829703161c442bb88e9257e071c0e4829703161c4420180e4854b3c2475142459cd6099c7b4423f84c609c474041d785e60bc4387845e8377281c10a41af8bae08b48ee417f808a01ca0a9ce0302fe054c1dd83a91c7d060e0c183b7079243920c1ce4f075e390a0bfc1531c660ebc71a4153876e0f241e190aa829f124c23e90c88277123c2468479219904de28a851f0a36307a09ac33316f1044e751909502b23c52070c1a9034e06944fe40b9935e2a5a05bca4d14422ce44d2405d8002199c337881680af08b42f4403188521112000c00113e601741b0803111160af4455403180021a5c15882bb11c5009e29486d4804721d400fc79503c5006634582f68003017402b800104c202dc01880b906e2006444a88a723a2008c4558d0302a6213409a401984c200c405c801f070e006464780230a92101c63c8073004e0afc497402780620a942ca86c9069247448b180271a061aa494e870f0e05008e05b80310046168c1c383890a9210442228b990226053a02bc05d016e0e1c6478057173211145048c8480af008c00c805d0002098405780570062168c0a7825b05d638dc1a288f2816f11940188383016e038401881bb06e20a941c584430a7a24f41ea89411292323c28a85df2249038605b803103760a94221893d0742250205bc03103760a94070853d20d2323c0da80b706e2177c152890681c300c405c8371054a008c00c80e1073225340bf89270c2e14f446e88a10bde323c4b288bb015e177c28a80931dad03861c5805d21d500c605c837107120e2c01880e1026e24c460b897308ca25a42248983191e177c1cc90ec826f04dc01885a50b2a0a94338813b08ca060a09bc37100ba16942ca82a50ce200c432c8513225a0dc402e85a50b2a0a9433881370062196420191168307038405c839902ff0e241c5824481c300c41b880e10cb205fc4a540e1806216942ca82a50ce201741c38c8f01c2434a0bfcb99120222bc1598982829f02e449788ef05662252018c2a5006224f45cc88f7113e0acc4ac4031826e0a944ae80310c3a2562018c2a500620e2c1c480b9124a305c4a886bb0aa20dc4397823f00ba211440c8801030611944a6403186ba0d8c0184137854a04dc4ac843d113d04ee02e838707161cea09bc1370b4a1654152867100ba0e1c1c583a70e7504de09b813b0a660a9491c85a50b2a0a9433883870716433409b813b071210ac8e9817f089214fc152814f06fa25120a7c42b0712) (q (ReplayFast.packedGroup 6 0x1406e8db71b1a0d4459f80bb0046376c0cb82cf031d065e6d48261192e149a0c7c0f9071a36a41858d8d167e02ec6238384804703e41c68da90616363459f80bb000a03740d0819d031e065c2db8c33194212c469c820d045e08b466b8cf909460a0c011420d8616065c0d0819d031e30cc6508d392416335c10b8713031e001406e830b18663284612855b1b1a0de40cb81a1033a34e46a784b110de3714110839906de2aca011c0f9041a008a1c2cc6f19ad0c2e07c83a9000a03742018d8281fb018c116922281f3001406e84091b520e146ad80fd01f235f40358713031e157469783f70bba0e4c1cc842d07a21fa441b830b231a2daa216cd5b07260e6407e855d087627721c9c0f91afa34bc1fb83851ab60e4c07e43f78e261c8498c80ba872715742ad8b7b085a36a40358713031e17741e887e9106e0c2c8c68b6e870b03e438987211ab603f427486b313cd0dfe2cd85930bd108862ad85590aba2afc55d8449157903e600280dd044203e46b7800501ba21bc6b38d5b0986155c2ad8b8f09c62e0a07cc00501ba03e46d44351800a101406e42cf890e127c6e28bf519410af627284db171d0a0e1718d26844312c4268420184f60c9207ec5570ab615745be8399171d03e625692c881af16f423c408384f6457201dc0cd1361001e11b91b6800b06740c78c2901ae1c840ce820101f200140f382f7017600ec2d681bd07ee0af423b855b141a001c25993110fda31646978d371a2a0dfc70582cf0c821f740418d3281af080407c8005017600ec10782bd01ae28341c284b309e61a8c4f340d78e42067410080f9000a079c17b80bb0076083c2d682bd08ee344c67f879b01ae1df46158c350c9214a207cc2010e421c4c35880bb163e279a01dc201007633f4268403b8076080405d82bd08ee32dc65f80f919c210341a88c4d000e0564617822110bd03e627882bc8077080405d80f900761e444a740f9840202ec4a7820101761534100879119fa02ec2d582bd08ee0e4c3f1877f071a142c0f380f9097a36bc4a982bd08ee03f207cc721033a0bdc1008791017616ac15e847707261f8c3bf838d01f205640ad84b7050603f606c80fc896f080467e82bd0a16156c2ac8d85096d0a0e68b828318a903e607c80d701b2036c6158e571a450e1610083848a571f944028a5488fb11f428e850f14ad14a62c280d705b630d227dc6fd183913e617182cc840308040d08725053a1c4c0c7918d133513ce15e847703c635ba278c18f033a12cc09644d1833a063c0964201833a063c10085d70bd216dc15e850b0b2616e426844d78bae17a2248c5d723ed11e630086fd04fe1862236c0351c3510d6005845a86a318f431f8cd31b5e32ca1a7c9971322143c4c942bd88da0d3c15e80bb086a0d442798b3f1b1911b615e83858e261c8435b41e3995e078a15ec351057a0e14389818f231a1c940d0819d026208b414e89ca869f0d441a785570ab21e2215ec2bd03ce0d4439281a10e26063c8c6829d13a10af610482bd0b6e36a490a805719d2085c6564435833a063c21a812b25920af21c2c351069e155c2ac8384886b28f415e4385946a2b0c2888ac086a30af41a8848508f20e142e192d319410e162788351857a11b41c282bd08da170c1a892d319390d4615e846d09210af61a785570ab20af41a884d7086a13e427d851b183513ee2ab8559085a29fa27cc50d0a2a2a1221ac4350a2a155c2ac855d14d6146c5f244d7857a0d442ab85590aba135c28a851b085e2f9226bc2bd06a20d3c21784358aae15642ae8a6d0a1a29aa1a8c4d706a2363c21a849d09f110d66548dc1093610d226bc4830902370421ac4011af90d466e68db1093210046b342bd869e1c4c2ab855909f629ec30b835114ee0af451d43518e260d3c27d8a7b0c2e155c2ac83510a222c2c5fe82bd857a44c45314351869e13ec53d85571806185c58682bf14210d3e1a885570ab214a41a785190a26287c29782bb17890d3e26b8351086a06742ab852b0a660d3c8bd8bcc869f155c1a78b728a67155c15d89e28a5714a42ac850d13c20d4415d850d086a1564295452f89ae06748bd452b972a0d3c5b8452989f60d4421a852916da0d3c5c545298576277a27dc557170e15642878b8489f3123c65044f38aae156c26ec4e909c22fda26bc43502d6135c410850b09b9135e27c852909f62fe426b843506a20984279816b0a4d14a61a882610b6a14a430c87130e42166404a86b318d114a621a834f06a209844dd452798e609c466b44f98aae13e42938bb90e26063c8c645278aae13e41a882bd180513e627c84fb886a13ec23c84830dfa376a27dcd8f086a371424786fd1b9913e62ab8b9b0aae15642898b9289ef2bfc1638b2086a313e421a855709ee0d4457544f789ee13ec28984f90aae2e6a27dc52709f313dc21a85590a3214345ca835115d113de2ac8b8509ee2e2c21a835115cd13de2ab850f170d10d627b843509f214642868559172913e627b843509f2143c5c544f98ab22e1221ac4f7086a13e42ab85270a262e1a21ac4350a16063c0cb81771b1e2f5c0bc443589ee155c21a852709f62e1a293c5570ab22e4a27dc5570aba144c5f78431145513e62ab855b0ab2306460f8449180d10d62ae84f90a1a143c5ee8435142d13e62ac855d09f210d45f944f9941e) (ReplayFast.packedGroup 6 0x198c14882e905ce18ec36d8eec82ab16c401a81d50f2620143cf82710c7a17e470d872f0d423f846d991131a0e21d427781510db20a44942845481bf11dc2c6911b222e3b2c87484ef098600d413885ae817b02f42c482710942034406a857f0b9210543b390ef188243e206ac271086902f623b85b1094202f43508eb91da23b3420a84ef01aa1fdc40782ea81ab39f42d8875d0f7e1e7468384f903a20a347b38e8f04de173454440bd88ee02f475b83af1d9902f62d8863d0cbe216443088050f3a0754001845b09de3b441d78eba801b002467d82c30952167c1048477001a16c406a80bd07ea437486d86a10c7a197c430879d03aa00d42068eb281ab00240068cfb058612a41fa8cfb08ee10042068ebf21fe02ec87e40bd8702002400685b1037a33ec16184a9095e167c116820908ee03541fa840d075e441c8828da11fba3b0431e805b0ba200d413880d1088d02ee31e86a104e211b2006ccfb058612cc00683f521bd003667d82c3096600341fa910a801b33ec16184b3075e10041fa91028013167c11780090ad2167c1178009001a0fd47d6400d8b3e08bc00483af001710041fa8faa801310342cf822f001239cc7378401075e39c2004c2c30b9e33ec25484af0b3e08b4117820908ee10040048fb31f760ebc7d34009860600347d28f5f19823e847d180d10ac213bc05d8419082e0024146828f1ed6180405e8cdf08b63ddc2858f8f04e60dbc0ae86dd00160cfc3e7876c817b180440788090f7e209c27c85211eee1b742858f8e801313bc3508cc10012203c40388090eba206c3f88827039a148429185830bea1b6c0aa815103da4a1427540098c7a13bc6608cdf08aa116c7bb84c7098a037c00487f7105a073429085230bea1b6c0aa8eec801300243ae877103d6002c170827304ce3e3c7b58315251d02ee31e84ef0ac2034403c83d90fee1fcc3f787710eae20a4401845508b614842918441098e1314004800b01be1b6c36c81550c660a9c05e8eec801b11fc0068f61075e3d8a006c4ef00b61744006857f0ad6073426187f70fe62d043ae87710eae07c4683845b01760a34147800b1ede17345d7447f9f5e0ebc7dc400d8ba2016c03c84ef0c7a00342f885f708fe3ec45a08f6f082a0f643fb87f30eba1dc43ab81f11a0e116c05d828d0016142c5d7447f8c7a1a84261847f08aa203c402875d10b2341c32d828d075e1b747b68f790a163e422e7ccfb0966167c1178fa91f7e10041d78fb68587100416144a184e2176a223c46d03a20ae436785f90d361a643c982910db21c2c41f878e886b176c2bf844685d710d41ec42c38b3e08bc1048cfb08ee0b0c17584a11dc23d0c7a084c308123d1420683f51cc23cec01a827109de16be2b581d30f261f9440288cb039915ae277857f0b0207348ad845489430bac2cf822f041210341fa856b0b5e09c425045af8b9e16bc2bf84a10bb7034401a8ddf0b91173e1d78f3c8b5f105422384a1875e398a223c0d100f24cd42e442eb8586167c117820919f63cc47998edf05d63ce42568f37081a0fd472f8f2f01a200d413885c90ece1dbc3f2879b0b5e0732175ccfb0586195c20484b8858733ec68482eb1e6a3cc479c82c325bd0bae67d84a11a12167c116822f04120bac7aa8ee31ea23bbc2d8805b0ba210345988e631eca173c13881d30d9e37943c9879b051a05743cf876f1e3221d42e482e31e7a3bfc18a930485d710342cf822f05d60ebc77042eb85d609c41d78e6085d733ec2508d09088e167c1168209075e0baa161c2c314110bae23b8eeb0b1a3d14730805b0ba216c4350803503a61b3c1758799051a0a3c77e88491dea198c36e85cd1e29173e7318def1ded1736300850a8b9300d466345af8afe074a2d5c56513cd169e0c080dc81172ecc50440878116021c1b945a59f0a168e1058fc68b3f05fc02f80630b2a16762f688530171165687d829c8b1b44442548f488b17268c1cc89a68b133b541d78ebc8b0b0d4416d40fb80f20564019809d0ee603ea2bdc3df0a0d15b606d8159006614ac3bb80fe8ad70ebc771456987ea3e7a2b3c87f242e36122b2c4e909c22e3a2b1ce691f0e056476d455d82920514014446788ce12e22a3d23f156a151a2adc02d25c9156671683ad210d155e8228c848aab062c916455386d2046c0c74551818211122a7c2510292491414d454d8b7e00022a3c5b90bd515063a2853d0aed14fe179829e80cb019c032818e8a6f058c0c745338a6614dc7a784991e4914de24084831e5914ce7948f588a5f0c640448c0c8a5302240c745278d161ac2285c27f13f50d8e2da836322d513ce57c867088972a644f382fd15390016002844a865f001419744f1800a387a272c0051391136e00285fa89a300145d644b7800a2e321d1c0050745128e002921a88930014632442d800a47121eac00507a901fe002807e87ef001432543d1800a48421c9c00522690e1e002920c870b00149214373800a45ba1b0c005194d0d460029250861700145f642cf800a0e1a141c00506e50886002913a841b001443d41a3800a176a0d0c00506c10676002915e81c700140714197800a1caa0c7c005034503e60d88a9481bb0f5c35940bb9ef60b8c7b1400b8016000c04c4023800a071c37586f30c16176c1ae400581f200141d383bb1b19001618580f9071a))) (q (q (ReplayFast.packedGroup 6 0x2b12167c84f1d2d0b0e6f48e9a854740dc81a869d20650a46915915484c7098c751415582aa3fda137ce1504ce37aa131c0d1019a38aa122c5c108a107ae1538618839f079c0cd835105de136c1ae415584ce3a9205dc01d07b5007e05d81cf04c207ac0aa8407003d05566b281550586017c14b41eb8176101c0f541ed8326062c0bb41eb803e018c05d81cf04c206ac64c8154837f1c5c38686b082ab00fc15880af03620e2c0df401f8176103400f8dbc80cf020403392768177007c0aa8273017610047368e73075239ba05dc01f02aa09cc0e781ed04c639b405d85b5048a1804158826103d60a8a05dc00901762e82131c01f02aa09cc73883a71cdd08361b5826283db083400f815504e639d420081ed1cd9083600f815504e639d41068e7084c716f422182630c31055600f815508023e347c7801f07522eba0aac01f02aa073c1378ba11f220a446ff83c9175d0a460048f8f074e3e32137c01f048a073c158826102aa07ae2da860104dd055600f8f950522007c0aa81ea8523007c7c8820d878e2eba033c081041a05a403382ce84df18641b582950bae0aea11fc2d506b9007e11f860104de073c130801f081a0a4420382c3077e16d4151c61904620a8a161c0810a724a640a0840f05860b860d5829c858700fc0c582f3020605da148c23f0c02073c1b582b104c20a5414885b50bae186415dc5e5054f0f5c0d0429184c2007c11f85390102073c149826f081a0ac41388407077d09c601f929906be134200fc23f0c0209c413781cf04c20a9c5d082910b6a1864151801f1d3e0024118401f84de09c473c820b039e0a34750801f1a0d0a8e71882b50e8e0c3a148c27104de3aa4151826f04e20a4475442a7847e1804138826f039e0dac1588261052a0a9c75485b50bae18642f283d7000a1d0c35942a784e209bc0aa82a39d3e100475183b11d4105561e08154852309c413783ab1d41098e37983d0847f09bc131823f081a3fc42038ce7074e3fca122c24504ca09cc73341f18c620e420f6c3c1175d07ae2008f8c839f4ae415141bf827a1e320aac7d1151103ee09e818e81bf039c014409b8b86129c5a8405186be45e200ccae115ca003e17e89e6801b0144007400981be03ec634800906ca1d1c5bb800b8de20d82004c40908023a2407d8c690baa16e405d800d00320fd4204840d0802167c104800b192e00245048155013606f694584ca82ab275c0a8c2bb057e2dd207dc0df0c1606ec67d85b907ae4ad206fc00b017616e406f88650c32180407ac2991c2d037e2dc917510a61792065c3df0a01027610b92aa8117045c079401982360062005c00919f6011420683f50c1e185c2cf822f00de002c25380f503760274065812d030e062c06780f3011600a413f808e819f192420d900681170a2c0dd80f501e6022c01440cb83760d7c1cf808b8492266a005c045001203d420683f50812167c130808b041208bc0dd809d19f611a4005409da2f64ae413f839e80170024200840d0176266c146800b1ce23ad473d8ecb00720272005c409080202ec004803300163f8c8728fb32236027602d85d10b621b3a005c009006610041fa80bb19f611dc07d8159220643640058fdb14a216c41cd839d0d9d026e762911321fe3ec4019815900f2025e97981ce811710040458cfa8033006417b85d50bc901465808431160d003e4dc89be801b10340068209017605fc02f8595003631bc0078261253e2042007cc6f001a08240bf80610a8e014420080bb001203d420483f5001e3d747be8e691f02158c7bf81bf070200cc068809b082a01e43b387510fca036c06c80df07b1003e2d1820b1f860ebc7e2400d87ea31bc204800f0012003404b84011f01025e01c80970f361dbc0678401081a417c74b807902b209c404e400d8812003c05d800919f611dc065800d1efe416404b879b0efa1dbc2068e9501a20bc2006c40d0019025e2d88d12801b10541c080f5001a3d747348563037e016c2e8803300f2034404b87670ea61f943a883a507b2036c06c84c101bf13b47c18d851ee5003637a800c8197411c7be86f5081a3a4a007cc6f01760fd400740bb8bae08b4873400f801233ec23b80bb0196037c25384011f8a41247c0905520be417482d81bf00b60e0401c84ef0986036c22b880f001e01e42068e9681bf100483140cb895a0ffc83140bb881202ec82383af20ad02ee0048cfb08ee103405d84a701963df4825904f1d2600e413880db00f2034404c852b0ecd032e20a800d01aa032a05dd0531f16055474e400999f6002405d840101be054405e4155882a03520a8c4b320de0ebc82940df9e0e12cc83140bb8012167c117820919f611dc05d83f5019e100478390491f0212bc25485b120ba417c82d84c30c7a13bc22a880f081a1e7474b80352601033e20090548177002405d80cf075e0fd482340cf87ea415a05dc0090b3e08bc05d8f7d01970ebc7c240bd9e160ebc78240bb8b3e08242d884a100121034749800d875e3a62004c00d001233ec16184a9096612bc2cf822d045e082423b8401081a02f406f80cb21c6438405d8eb4819716c40658ec51d863b1c35084c30c7a13bc32f880d08a9032e2d8803504e201e40ea87930f361e643cf87e50ede21246ec85c9013a032c0678155221e44346d68fdf02a21a84683887508da) (ReplayFast.packedGroup 6 0xbde13982f68a5b18bc063829e897712ec25f852d1b09160633185810cb916162968be083431ab435581a107a2117a2c1c16500c9122e28b8a1e85bb122c16e456d85da1082132c1370a320992281c5a10a0515ae413885a8297052c284426f828a09ba2b4c3df0a09158e2c7920488930b7431884488ac300a4245c0eb0915157e3a48ad68aaf1b241b041a9953606a4551454fa65a0c6c14545238a463ba22a6c00b22d90a862de84db0dd61862077ce570c9203bc07582a105b1151e37e8b768a6718c41e841a9954e06a4518452f844a085c7da45278cda1ad219dc61706ad0cd619d833516f112f625e8f80855b0aac552899d05662a4a155c2ad05560b1459b42ad93ca0ab44e345238a46410c1d490508a470ed41e0903885cf1d0c1734157a12a3b1c0ab8f448a4316642c885e8893f43447a9849f225d143638f87190caa0bb2285c481224511e63a184788a07164c30c45018c722c5227fca3715a62b340d48aac89db0bb421344eb87060a7212bc8550fea4bda015c55f0055019e12b8066892f06ec2a640238c22008a1eac26d092d01760dd805c800306ec000421983620f52080c2190201107e2c8841e871f06ec1c7436d83760db2122c27b0489139605f854e8627046418941a383ce068a26ac4772495132e38f92a6820300bc080423f828a08fa263c015070d13160f190be8733004c26a409f813e3ec217acab307322aba166cc630f7a0b3208fc2f510a2047a261cf910436425a260ce2104323e0225ec21b20c1087e88f912b225a3eec31e821e895b09dc61e43aba082413c1d5907089470934193423f856208fc192448b81de063a1d7c3af20760ea482442b58042052442e424f823a4a2c39182b4847f093c11f8322826b04d45b240898112097a242c32b146511fe10c8fc088b708cc92e8236861f0c3c0cb433395e2116c57241a9866606a2109c20b1bfa084c7ae420b8416086410b8e0c88f30f5c17386eb032d08a611485a4882f105c27184e71645116e19c8a3888af38ac8498455876e420a225d09321060ea483a44418aa636548f743af87760ebc81c41a38336068a20bcb1109d22c321d3c4850ad90d160c8808f023d0cde527833714bd05c616d8cee82c3464c56440f78aae058407b817082c32edc1d78160856b128c91f835c85430d9c0c742658a1a2a0a071c35f0052038c09641df874e0ebc1dd8f96813f35fc7cc401f8896279c18084fe8017115c04f8261003e077c00582b505421d2c8c6818b1c620a6a04fc1df0b6a06ec00f826104ca08b41a28455082e0a6438f8711013e1bf4359426583be16d40dd801f04c20d146a0913110a61c443a3844108a208c414d81f5017e15541c4826488b330c4201916888af077c2da81bb003e098420b81df003e09841a2845586d61052223c2732461110e22c841084bb022412e44418b76325c115924d0aaa0a7220cc4190461002e57d86f91a520d9457d800b23ed10d62dd924c8833175c1c944178c02114423c83d70df21aca20ac5b518d245d437c86f108590ffe14a8230805700ac28e850f15010fde38f87110d650f6e36686d108350f163668326874f3e741d38fa4877f147453243a588020cc21cec4db0c310e6e3698db883bf077c1a243858b7a292430c438187ca1ea21a2c9b71b31024e0498a5a84fb1d2c293426584fa099205dc01b01750ade3a1838483bf077c15b433f81e600a218cc5fd0d9a0d7205dc01101750c3e281869106b90c0e4fb8a1505fa27b2170c43f089909be91483270da20d720efc1df003e098492e826f05c206ac14d818b231a1be418142e18b8229bc170430384c2007c2e0915500260b846b888650aaa0a6a170c245068a3032137c26103be497400f8d710b820dac8dd915d22aa005413781ab24de0a6c0c9818b18f20c0c201817484df077c13085c122ba007c92e8d71048a11e438081ab046e07dc1378155097a2ae467589bb09162b442998df505c21a7c1e2848521990c0e1a9835b0df216148fe42e189162b4434f91e884e71a4c347835c84e30a34072836b04a20c641af818e841b052c28341df851a03941b5801f04c208e46a0823303560dec0fb827104e618042978293041a44c442981b700e20dcc40586f9031e114408b835f0b2616fc4cf808d03be451c2228af684e30984206827105c10bc60d884e484e30a4c14680e5193209c429c42e1a412098455b8407036a282435742d590860a6215fc60106b909ce9048a09088a0cc2137c28d01ca0dac300829503d5099e07982f284cb098429a885703bf077c4ef82bf1711077e3278b9f057e27a20aac28d01ca0dac37c860b0c220fdc1ae41518de21be40cb401f84c2007c0ef815105e2098400f915d0b824554009804324ce0994133826f07860552132c2f102a2007c13085c122aa004c933804322ba09941398de71d060f0c743415185aa007c13085c122aa010c0a8915d1c8d05460a882d5803e09842e091550456010c6b5855505c10b0e21f86b282a3007c13085c122aa010c13982f122ba06ac16a815105860dbc4ed42d596ee0b52178d2e9003d0bbe04280c885470a8c17790a70d424282177c69f0d46428a174c2e91d45099e74f82671fe10bae175907d076a41ca175c3a90782422207fca7101fd0ba684a908b1e2a15b484842e787ae1ac216ac377048a)) (q (ReplayFast.packedGroup 6 0x6ec38391430aa60194179845305de03f48e18a288ac303bc1934479960611e2046c1cb260e02342b04321a4aa0c8210ec18b033204b2013c59b0b321504013857683ab16c4017821d03a9165e37e8384862f06ec18b459180c620ba268c68b1871096651883391539077601a92f9052504f60ee837b0b7a16d435a813d0c2209620eec1dd0b8216d42c7844507e218fc119806309a22f4410344d18b6a17044da82a484b30d6c110c3330546279a0eec3f103ba11140d9cbd1151504fe23b91d7027504f62e085b50c7e100c09f8d29036a04fc2cb81b100e201bc09e840702f205d43448611024a15442688354827f165c2c8837b080e100c1f8841f03661a0c12c86890aa204fa0d9c41f0b2e2a2c07c81b306ca1a0400d805f00c608846068165053e1c44900468981f201bc1c5468397a21112340c125043118fe11c8160865f05f495b9292846b079411a85b70bc20cba07fc1b90a81036631f80d901fd19fe13f845085871d0c264860b058519f62be8bd3047919de81f8bd31f0907be2e881ee88f74524820906708f641aa15dc5b5057503b68eb847101da04b2338c06f23710a4e01a81d280cf0a4c033455786ba155c624466f88ee2f4a335c015003a01ca064c05f019114ce1e1853281e7064c0794533875239120f7c28f00b607ba256c4ad06b5117e903845f0d5a14ca331c6b5165619e232fc45f0dda0672321c59f0d6d106620c823888830ac4321426984d20de60898a38866b47bc43c870f0c9a11041bc400f801e2d82199c33506650a8638b870d054111fe1af83890259086e10d847e89ef290c27b40f3833203cc22943bf877e29a2297c1f317410cde29789c2866b0cd419b45898356385c1b581968a5f002c56e8b26839f073c13944c18b12130225ec52f097911fe23f8e588bf3193c4f340d381a617e232ec65d1c5d073e0e784468cbb033475340db81b6424a329c3f9073d10de5ed8a15086e3022325d0e51c9e0ee488c45cd8b9a1a9a2f3c64b16ad13ae0dd84ea84df009413744f38146486220fc343249d094e05f8252857f06ec20f40df8396037a0e4c1c9057d033e0e580ce839f072c0e744d58b6e13ca0efc6d709a9027e0ef809e84cb29d413285e689ef2c9458d8517147d0d161a282f6821f002c56f89c505662ca2078c0f10ca6196204bc035012d00068ba85030001041e087810700510a462ff845c82af170414841138226055a152c00b1a962bb2069c0d301a237c207ac1ab01e909b627b89be84d309b413482a4824707cc091426984ea09a4742426d9ce23db41368f908cb30bcc32ac3830535173638785cc832b3ecc88d8ec7032a443a327cbc11796192e35086a32239190e18c83248c371f941ec43018e3e14fa17fc30105fe27aa06dcf43221a036c7d88ec50c364452320c47d172104fe09f808e8c77194c078842e8c730b1c523417f80c605fa319d093212e1a7484c46319312296c1638a4e890b1094242442f88a60bb43d4415b942610bc502403382b600cc01c8e7082b73b8401a8e608227056c08944c7a2023ecc802911b0eb63d1218bc489084d0bae18b84c705ad0166175805920f118961b6829703260f122c1c49d0b05188e2298426887310e4015461f8c3e279421d8b968c3f10f421c89e28c3b035479f44c58492089a1d1c4c51f610e060148453070105ce1d181728c3716b46654609805e01b223ac4b5097e11d2303cb4313a918161b69229044d0f761ee928a8ac716d42b185e482b7056c0ae8e608bfb1bac379842c897f3dc425f406980d200a22fdca3115462a9c4358a9a8907146c241422785e60a5a10dc227043638222fccec7019a393a044c179239e02222fac1c903ee0a5415345f3818a081a2f8c5330ced12162118421018a080a03bca61090a01dc162898a8b0712647874267852e064c0cc82668a770a641b682970e3e1c6417980e7226d079e0f381ff0336160c43e44cf85e60a6a08ec4cf0e460472195c53b192504d6195813519ed17be21d89aa8a8b151494045eb8dba17e2229c0c108a517764fb8a170672263a285c36123ed134e26985ea863b4a3c8a6865114510b760c7831d05b9053e53b843d131d04ee09d814e89072e1c529851d0c2e2e2a09dc13b0a161264241450b8276142c86944d389a61234247907e89a7428c24c9078823b0474269870f0bb9053e611814f21aa11ec89345eba13e4294249907a8a3717ac28d85190c2e297a2f5ca590a3e185c5cd45e7950e144c53f403187e200c22eec7170e3e0c3a2edc44507d5173e01b8e708b9b1c5c38f8723061d120e24190c68b930e2c8ed432d953628c41968a9c8b5f367c72a90b30772435a284c3df0a11169656a89e685fb279c5b682fd16b9098e13180d101a637aa034c35f00d109ce13988788b4712242aa4529810a14a2054c0a901460d7a1d6ce23207e0eb4826434583320d122acc55920f1162610b82231c090af62dc92d28427279c15e8212889f023c1cf844e82c305840eec37b1a5105860ee8161001616222c6c503169d058642981b70b1a07740b08da5080239322cac3cd1c6516365d185ec865f07241974589951e2a4416389988923062c8ce41e190c626b20eecba3025e07840ee8c8883c304bc0f0849104150cbe19781a084a7094c14f44dda426082a109c4dd13cd082e109820b1b91) (ReplayFast.packedGroup 6 0x101c1f88f13034e37cc068827b1dba085c17b8bd3034a11dc51140d19cba01e4780800b1de60a2c2fb8bc71dce08440f78f1081333c3c1dd8f18806f3c6c00580371e2a282404c83fd07c239740bd80d10366185c21c853102e628aa0d9cc531381026601b8f151412104c787800b1e2610442128d031de638f43fb87b50f3a21541478ee7090a08241868edd0456093201bcf0f1e36002c20383f1088a39740bd8f13082601e401b8a3901320f642888515137e2c840668df3058a002c5e9925d1db90266789807900161fdc3f287710f3a1f742ad83071be6070c0d985bd04120c343bc8edc806f3c4c03c8f0f006e104c78d800b0c2e3c041818edd048a3bcc0f18e3d23fe0ddc3fb870d030e1ed43b8850710aa0264159802a860701e400585b3042e07741868bd30f26145430d41e380f2104c0058ef3241238f44e786070fee14743b89248834f0f0c78c41a59e1e3b740e1858303c5056e0378128829f091c3024139885604cc21581b51766053c0ad842b243e2ecc09c843d181504e60ad81a5068e10ac8b48bb302720c0c6048bbb0e5e0ce41ba80b7174a14bc0d34303887a056a09cc15b068e10ac5d98139087a056c2158bb317fa31740d3c43117b104e63ea884b0fae1fac21591690272145c27e83d3084a10dc397843d17760ce494a415b88562ecc1818a0f243e285c0da898f068e056c8c583d3243a208c3ec8133142e263c2ee81a6860710ac5d98c5d02b5069e4fb81a7085645a443380b7060614bc0ad434788562ecc1bd89ca86430e44226431f848e0c7c0c98320864b01bc038855c828b0ac412384e5064a0a2c0a281d9005207d4113434387da10a219ac42700110c76037807100510c2e1b5836513350bde7878f1b1e2e12045e942f188a6108a177c42b13ce45a430f42dd845e167a15ac71907f611ac301414b8e1a052a129c1b7066907fe38e82b48293052425141698c52094a057c2050b36071c2c7865503fd01d602380af02d201d429b41cb86d617d2078c1cb01e10b2e0dd86588587072c31d42b58ca20b72143c1b9050d0a7e308842d06c20b0a143c6010a82117422885bf027a31e2138c27b24b9096612c8aa684b7185417b4255a2fe08e20fdd13906ba07ec16d41158e8e0452126cf0f077a3c7211ecbb3072d08d63158420841f0a1495c41eb86ee02e20e1c1c30802083c0f58df91e920f247aa420f847a09346fc84011e920fd479f8f5b046a3b942d684a1049a37e411a8ee51eb60824107817f1de109367ad840107963d2211ec40d1cc908d692e81eb1eb63c3414282871e3e4ae4732836f046a3d242008f2d07823d5211ac63501a227fa05dc0bb00e507ae0f581c383863cb20f5c1eb1e9200242cf8413041208bc772840d07ea187473241eb8386100479641c39e720ea47aa41a187de2f420cfc23303462d220cdc193031605d20c6c135048e266a015c02b103905ce28e848a81df299c31c898c80eb01d438a818d13f1029e4e789cd09be274a03ac40f0596029c0cd8de102e60244206800b01de15f433e849300e9066e1b2836b081a15f4077809102e608f438a80a70e3a1c0c00589cf0c0e14645e9417386d60d941438e1681df08241b583650171029e053828703c9029e1b583650172029c38e87150e460d942c440a78412024413092d90afa08f433792d90afa08241308091047a0c343cc87c506d21fb4393819f0e2a0634077857702e6109c03a819b0e46029a0b9c18d0e2a15dc1f984450e4e067c21440efa5b215f41048261012208f418687990f8a0da43f683fb080a01d40cd8727033e1c543918a1d0f52029e94582130d2e28246908c4b1a69025631183ea811b07ec13940818b7a17f203ec1b100fa04b403e812f010201f40468199012a06c493181af07ee029c1a180ef053e385a0b6c0710bd103be03e809507ee06c49318081035e02340cc80ef002601c4290829d04b503be03e80a7011a0d0c0cc81b104e2385a053c1bb0152061204ac08100fa06c4096808d24c606642db8367037603bc8b1809515b606ac0d0409580fa06c409681bb06f902060d8807d025a0204046c1b103760d1c50180a1014e0d7a040c1b100fa498c35a91c3025a0664046812f00c22c0c0a08367037602040c283490ef60df404a8adb02da09c45a4838682db004c03881c304b502360a08560810306ec054407d82160424081814106ce06c40dd80c9003605cc340807d0e0e46ac34582d101fa198c2de86b480fb0d9c0a0817306e602340d881030212032403e913f068e107c0dd845300361a0404091d1021605b40f5889307b6117a0f5c36703760ad4677859b0b42164c32483f703d505ce04091d103620d9c0a08103021203240dd9143063a0d1c0b0816d07b6140c15a416d8d6a470c8e082b4810306c41b3814102060424064808d02160204042825104aa09345f8855305e205841a4865f16061ad411a8adb072503260dd8283074102360858109020605040d881bb02de0bbc18e863f06461fb435a83f702da0324229830b02320234214416d82da05bc0858109020605041b381b103760bcc1288173074103260b7831d02da042c084814106ce06c40dd80c9061605cc1af824d0cbf498420c81608193124404280c88c7f0d9c38c91c311261b3432f431d82820c7418f42ef8212040c0a083670362)))) (q (q (ReplayFast.packedGroup 6 0x44c1ce40f38ada108c323864901e50d0e021804b025d038e0718303888a0f94214418588a60d0a028c12f0562061401f805085ef122410e42bf8d6a279a14fc5b9095e4b4a121c5b10d424b540ea42358062109a011c2f70045078608d8d2a81771c045bb84030a7a1844305861701760ac437b86ef0df60a7c06e81e10453002c0d941e18bce2ae205dc40308120ebc05e407780ee02ec14e8041043901de2a6866b057e2e840dd871f0e2218b471881a72262078402285bf0c86100420486e1044e053c51686171d1228242e6827f1592151427f80770bbe425a0f0ce3116061c448988e31034e1c7c43c8ba100d628b411481e115520b1c557846f25162aca114c5ed0a4502f611a84010606388c05e917100ae148a05ec0bd0a9a06ec11a840320d6082411a8401207e090c05e8233001606ac33b8477093241bc0d2839109a902f61218f8504c245c411a8401080e08a41f88403207e19dc74c905720d611ec2d981dd093602f2114c2090a02135c1144243846a0c0c7118c6f0802148a05ec49902ba02f48378387206508d682e823520da0ec482642358606388c0dd8243207e33ec00483f5084208d417c862703020fda19cc0410221090e121905c862f45a450442d585aa31a2181c06b1c460c0c82e83b320990c0e20083ac8447088c2224005835600141b542ff81ca0a6a17dca0b23b50b5668e85ec83c3078417f82d485f32f2421042e5857a16e400484cb062d0b564d68a0105f627c205ec0bd1e0e10047818f0507523c2a046c1bb0b1e166404642cb850a165a153d2d90d65057e0c3815e84bb06ec1ee42198c22182c15341f58e8a47ca0f7c5bf24f506860d0844483db017c21441c9819a18220b9c34f02e628942888a2a833f06e42a941778c72261a0bac99b048e3512072c28d01ca0e0a03ac0750775022e37586f306a501d630b808b0df61bf403a81e525d205ea03ac07501161bec37e9145227e01fe0d88375026101d60ba808b0b7a1bf437586f30df6185c0dd80750cca04840d281ed033e040c08482ca80eb022c37e86fb036205d42de86f30c2e06ec0bb811b24de07b403f810b0206042403a845306c105de04586fd0df605d48e88617037607240bb81f503de07b68f291e303da0dd20f7c0a90431072604585bd0dd61bcc181819e82ef27bc17c8199043207b20bac08b0b7a1bcc30b81bb1a0614e430091630c9207241b281f70465022e30b808a823f037c08f408b8116469c70b4155836a2822045c617011606c42a481bb028247441a4825105ca05dc685838a81170eec0ba81ab05aa07dc1de81b10a920eec0dd82d5053607d40c98199017e08642e4817700e21be4267833902aa022a0bac1b10a920eec0dd86010a720e845f8825d02ea0a0c37886f91ad608e40f783ff05750ef60d88549077606ec08d926f0d5249c4347869306ce0b941f48c0c85cb1b2417241b3836610ec21e8b208257282c0d8812b02ea064c1ba43bba34e185c69443a1810a3032102c06504090e760058a388727002c2ad435d8b6e0bdc1ae439181021bac0ce43878956191c23143778c2e0792036c0cd00d90abe3a482ae86e306ec179824906e103ee0dd8109024a03ea1bac1bb00e201bc07d437385c236921b8c35f031d0b8617083c10a650b8617083b7076a38ea170c59521610a9e17082a686d706ac14d8e168617100490f40d98b620362135c26b10a90a7e185829e81930c2c0644369861611e2040c30b0101021e185808686cf0c2c29442bb86160aea1b2c30b0aad0d8618585f086ab0c2c20c43538616142a175c30b05d50d46185839c85430c2c150415186160542187c30b061d038e18580e2868f0c2c20a42a786160a9a032c30b00c90016185800486730c2c27843218616136a183c30b096d0c0e185842c80ff0c2c03f42f786160f42169c30b07250b461858386856f0c2c405428386160dca13ec30b06c10996185835084bf0c2c141419d861606720cbc30b032d063e185818e849b0f34579413784ca343409b8c010a3a2fea11ec30b0a52097a112c5ef135210f456640238616008a090c12103d208920ffc04101610486429823d0616214c0ff811b0e0e46ac34581bb0e861bf40a8824d064238c416982d1239604841168353089213cc2e441ff82361c1c8d5831522961a5413e8c7706aa06c40ff82b684fb46ac3a581b718d6154a126c4d104fa08f61ad807d06a9089669491cb1c2d088e1f08bd0842b004c10a40fb861606c407d421580421312108c1b906e107be1858361034608da057c553015d078e09a831f0665070e24984950385069e10a820923d6069c1128dca834f069c70982111b95069e1118dca834b0c2c2da86ad0d56178426d843f073903562ac80d5076e0ea471340d5a0e60f0c71440d186fe13ac05c4099845647b201bc0370132100c78a40998132102401bc037034a00dc2068e5d034e3c740f18df3019a0344005842b1412104c1fa8f13046a01e42ad87670fca38f477981b3159609ec10480d483c7103472e840107ea167c00482dd1e2a3c4c104841301ab035476e41a7806e100478a83c71e3106962008f1481a300dc20085bf01a208f46f940d1806e100478a83c91e3100de068803723523c3c78d800b1a5208240d38df324ba3b745e9848d1e3103467878f1b0016185c78080991e2a) (q (ReplayFast.packedGroup 6 0x120c84a84090895014603281b101420142064c2b10836191c93640bf816a11642b140b58102185c37e82b1034902ce05992270186087405f8388816718a41fb862d030101ae4ef82fd058e27dc03580b3016a2ccc8658bb080d727dc09c806b01922ec4865931a81932ef42ef82c515624c6c0918bb517862cb43f383ce815f03bc0bb8994815b4a2c56440a38686496a04ac5d518d1022632b86a1057d01fe1eb86b680fb46e4248819e805f00bc2f5406581462b8c03f81030212019417980b880cb042408586e101c6028c056807d020606d40d8808900ca0dc4124829502860252032c0e3014602b4064828b00fe06c40b28065015d022605180e3015a01f4064807f021606c4044828b02ca154c0f3408984fe0222071c07f0212038c08182270171038e03e80a30206042c08481b50362038c1b8824902c6050c5d086e10bb5038e071827f0145038e0d880a300fa02261408601011101f6064807d014601fc08181090362059c16880e30c020dc411e8119023605d2071c0a3021605bc08192c70516032603f8d9280fb01f40a0807f021604240d880750cea364c37082d10bda32242d285ae814701fc2a64087a52221e203fc0a300fe05ac95c407f81464ae40858821020604240d88165019205bc08581b500fe0a0c0438551144d01fe03f837281530b4c33882068147028c085807f047233ac1b940a38206042403780e301f501fe05180ad00fe042408181b1019202a409f81b10332028c1b38491045e0a2a054c0a900fe042408592cf024104fe05480a300fe042c08492cf02060d2c07181218506054a071c2f3133502a603f81b10376040c08481b5088a114c0c780a30232038c3178ae31335028e03a80a302de11744b581e91a89028e21a807500fe042408181b1037604fc05480a3031e097c179812112d61172090c12106a904fe03a807f020606c40bc85b50a0645ac1a384510242214c0b8407f8326064403f4095837600c404a40198b260062011c6f30045043608c815a813b002c04e40998b76026206ac1c703f5033635a85f8804f1c3401340ab8c2e1532023c173087a00aa00cc5a10c92111a00bc3e1028e0c14176842f0b0a0e541ef8411015645d200ac17b04d1004e1a092b880233f3c43a90aa801f003c5ba4005800a010406a804d18f1001600c80cd0022075c020804b01aa3224002834d15c6005402380170026043452e83410a9e07ac935818904b50046025804101aa3224066837b000a0d3457180150022043452e8341040607ac0c58030821b0dec020804d05c206a206ac0cd002a3772066c2c1002b00143078005008e012c0088013002a005c00c8041046208e472d85d718d20354145810908360334429833a819b07cc00b8015002207ec06683c481ab07cc13f8601265a0f6c0fd8323019b064440940198032116406640198032033606a8041009628ba00cc0d50082012c11c80110462175c1038005008e005c00c83db14ba0514086814c8033187c06a8041009608e408480110462175c103828d04120014005804d008e006411d9209088a072c6c0820b019a04fa105cded1c6a0c343c987ab04d639241fc8bd30a36393a0e5c4451b7a072c15c8dec83970ae409fc7831d590066020804b01aa08e400882310bae081c026801924121114700401981aa01040258239002208c42eb8207003207a409f40198082012c11c85e3000a08c400c8109120503560088041000a035402581cb10a60d341bd8ae3021a4ae456383410351072e26e8c8881ab0134020801101aa484c1b940d58172013402080d5053238c41b940d58172012c020804d000a082c084824704fe0cb406a414d800a012c020827f1cb608e40a68dbe82eb02e411c82310bae081a09fc0050096011c1458175000a011c025828b0476043408480410c3e120c09f818d2342072c4f189d90f9a26220e5c263080619720a6c4590022010402582390462175c1039209000a011c14585e3027e11140a681a189220a6a0a6c0e5034205bc2a58357029a47041fb41a1809a011c00983eb065e0e6c0848356827f185c00240198496072a002c10d0a9a0104025823106a6385c0f9813f04da26ec00584e3017a00642a68041009608e41a989bb027e08c470b804d02a611140d08223018e001409d81ad1b1104fe020804d02a6005400b804d0082012c2a681ab06a626ec11c82311cb60d8c6df8345033a100c2d082af027d0d4e2a6804b0082214c517433780160cda1a2c7490bc6067406e403d93be0acc5c44035868a00f401a8eac868b173c7cc41978e8613240cb43338b1e166c343866285e30ccc1ad81dc830b06ec0c284448527199c176819c84db002c136425788420bc4073850c83bb10041fa81dd19060ac4120c2f708450776204840103ba3a2450441dd80120d4c130840907ea10342008c8308ee425c751908b04823fd413d8f91098616b401a81dd0526044c2c392d90c66386c84c4241881a100475183f5211601e420490950012425c1a9860f04c216fc02282b1047617dc1458bc720623f2c1a2828f0482095c3d684ef0f4242440be85cb20250a4e7519095052607743c981130fca12a40e6909086a70ac41a983f5080216fc2cf800908420be40d284ca86a710242008e8908121034200834f25b20a8c35a92b915710d3e114834982f6) (ReplayFast.packedGroup 6 0xd04387803f1f3203dc07e840b00923f3c43c82d903a2405c3c982e30f3e004201fc285007500e68558e35076e42fa01ac035007200fc07b9181025d00fe01c91eb006900e601a92a3051a42ac01d800b041207640ed80f7045608bc7e782151c6a014c68387a70f461d943d7803904f2089c14b836d053203140c982b480733ab48cb806c806b03dc02e8313006a42ac0a98f990092082414681bb0076002c01f822d1f9e08542e8805b06be1b3c0418039024e3c8a02ec03500ba164403b405d806a42ac01d8e350772430c71882810b6a135c14c403580ba00d402ac5ed01ed00d67cc903b006a3ab485580f7042e0a34005805480bb3e6481d8217006a3ab414690ab001603dc02e80558092074c3c9879b0f3e1d946838fcf045a38d402a81c880bb4a8c4298f992076085c85581ad154a0bd4163858a809316c402e403b8076430c85f83b5215500ee0428ffb0092153401d822b1f3240ec1168e3500ce1e4c3f285d7038e01ec860809d052242d497b800b15da385c087837b0a1e15e204ec1ab0c160aea03dc0851ff6153401d822b1f3240ec1168e3500ce1e6c3b783f9081e42d4756807b0725021602485b508a202ec07c406783aa017602890c4809300ec2a6822d0356068401d854d045a38d4855805504563e640808ead00ce04ba01dc54d0356012401d805d05320a740c5819901860214041c28d03763e647e78209207608c48558d070f4a1e7c3dd8793013a3c8c00280f3083a405c27c90bc80bb002c5768e1706f615e485f885309d20cda024c45b0a9900ee005822f0b7600ec92f8ead0c02186403a80bb147243040ac8d6b1e4500ee71a85bb1f9e06ac7fd8299051e0124005803b1d59013e041805d0b8e0b740278103178e041c07782970a760872083cceb17662f1c04181c5141214b417b8b53084d03ee09a814f133501762e3804f22ae040c2e392150966457410e80fb00ba266a07dd15d0966057c23981030c2e171c60e86730c8a03ea081c20f22b903ee07184ad064501661ab813500b1038e1ab80e281f3340c22140ef8d6a193c4e9402981de00a2079c0e701be03be1b3822681db0f241db904881d30fdc4498196818b42d43fc8fce818303140cd80c1020d038e09a81dc81c301142de92d9037603ca05ac1c311a500de01b8ea3211642541d39090815b003418840a182f60de201ec6c50d86106c0df402587e2100c006854d0552183c30a83d7004a11145e880b8804b1d248e386b70316135c068400d987e06dc8c6870f00fe02d4012800d007a028443286190bfe07b422892090a06214c6348d4706f601c4018821d0182047c9268b4880ff0094006837b036e463438882350326124410e800505a1009603f80ad004900c6176803109d902b68ba92b904fe4824156407f807a45d2012c37b0a9a111450488530bda0092006c37b001a1534222800d06f6183c30a8a09159606ec03f8025a57244c4142870f097a2a944f380ad1e99003600580a1007a00342ff8618801b214c6348025001a00f41c2402588120092006c03d06f6003405a8d470142214c898807100de45ac22280f70e1e08343278397081a06f459184691486444a050c03d0b7e04f42da80f6807b183c30a803d0376028201ec37b01c6111495c827f01c60fc405a80e1004a0a1401e823300c6351c1448ae30c2e09841bd913120160e7c386871122f6083407482f7006103a633a8339026e03a409d8b5b043e0eaa071c0e1007a03da070c0b5257200f46a3828904fe18541bd83f508020e5c0228241141210041fa839f22f64b642fc403d816a00f405fc3f508020be4004403da57209fc30a840b016a08b41b68a4500a2183c0129131036e0f74386803d08ee03b409d403d817e12fc01e40bf863a0f9c23a803d807a2cca05ace5b10a602d489887471cb604bc0db84912372461c926800106a902d695c828504a9028603f8051019d009642980250176100c05a4025804a0284201813307f2057c10e92b910a644c40db82b7050a09fc38884230536038203fc74b00fd009620183f90142009425280bf0962183c30a8005026606ec06792b92262041408e8d7104fe1c44267824101c328242d582ab0745033e3a580dc817f00942a1840310a602d68ba8c6901ed0096201813300490286201813308ee0284012c02507f202ec05a816f239902d62a592b9036e0d642818c1701d203b419c9194804b0fe430b800515c6152c43e811122620094074814a814311dc201813307f24ae438080a10c1e18541a5854b016a463c3a58187037603740fc8adb0a1102d63808477026619d44f3861f0c9e29144f3847711a6193c1ee821281434ae4201813310a61c0423b84030a6a002c576800b08ee0d1c20b88d30c6a127a028c5b7016a158c35586ad06420d4406780510376106c32280bf01410326032812a817f02fc89881bb0cfe17841ab814904de0c7205fc1bb051219fc2f08065036205b407c86530259028605a85630d5a1aac19081bb083619142db8051019e028433f80bf22620d5a05fd1b9064d0286032812e80a302d42b186ad0bc21aac19082b106ba106c32285b70b4e0d440f480cf0cae02fc0648051014218bc0708323064a46e2070c135139a02bc30389cf13961364070851f0dd1028615885b70ac61aac356835103e21114504831f026a))) (q (q (ReplayFast.packedGroup 6 0x20841cb812e807f10342df803f081220841cb82fa807f102403281bb0b7e0134504842b07ea103402482ed008e05ec14280150c9200fa026c42b0655011e20683f5037610ac2df88650812011c024893b1411012606087a8808f10242df8865081a0fd4215882103361ea40aa403f88560fd450485bf072a00dc1618065097100ee2df83f504c221942158421141100de019882108c2187a019c0150076103436b80370b7e06ec01f840908020c2c30586170c3e0b9c01989e7059e011c2ef8fb5223244748148f47093a056406c404793ca024c576403f80ea005201dc015006e06ec0748401002a355404a8307237a187c01d812e802b1024200840d0b7e0e3400a817b008e012430f8113007e28c431881e904a90126206801502f64a0c02481130c61012694183f516fe10944cd404780763a2430f403b806e16fc06684cb008d00560dd83f5006e16fc744861f002a0e5c0668241001100561c680150b7e19fc744861f007e0ca4206803b0696214c1a082550bf500ee2aa91bf13360b0417f812b078a0d5a00ac40d080210242df845122d60e3401d80492506187c01f8015009a10342df8451074901360958a8c802b10241fa85bf22d61034200845100760124941861f002a366c194804d15da2bc457489b315d628e435d8aee809b4a0c30f8330809333bc5bf8014807710041fa8425054900de006840d081201240bd8037009a0fd420084a708ee014c2ba8573025e061c386803a80a705ec30f899b03c60ba2024c04d0092014403f82c08093035c00683f5006e129c0dd840d072a04bc029823300c608740af804880a70e540bf82670171013601b84a7081210342df86fd0dd61bcc33686690a8e02044f3840108ee06ec5ea861f13360d2406d80e50c1a0c3c2b24037806e16fc1cb804d0dfa0fd420081bb08121034231809b15b6032c1bf8c89133a2a9c54f8aa10a26034a026c051047100de1fa8401081210340bd804d0c2e026c33a81e90516014c0c6803680a719d434b82ee809b1004204840d0b1a0c2c1a7404788020fd421080088057100400e92d907ee062c1c6800300a600aa022c225008e086a00ec401003a0134022812e80a70fd43d4401d881230c40dd80530b724b3c00e805b0e3e1c4438c83f7054e0a4c004812e80b7016c097821d066900760dd8021003a11fa029c6e100ba014c20481bb08ee1ad458184b3025a04bc0308117009e01cc1c08209005644647d9902710763d1202ec0532356102461881bb0dc2149c35a8b032386026c259926d025a057c097837d00c2045c282838102e611f432084cd16c61c145c0405380a6013403280b100a6039c0268409186212cc35a83f7030a016e259804d071a06ec00182e5141204c408c838080a7014c32481e10259014e200812f043a1ad41fb833480730e34001402f8376084433d8b08805b0a1401c402b88560c5a001c02b002200fc001802f005a014c02d840d1d45016e36e840d1d8d014e016802f00064b64048805300b61b742df88212226417c92c927b08ee1a840ca405ba5b207748499095091e07bc02d4053809e115c027802d005e000c36e91131c9e0edc872402d805e4b6484c911b0b7e103493d8ecb07ea44440ae910300f2014c0278e53005a0f54310900880a742647db8275012d00be96c802e80074b64001802f895e0172001d2d90b7e2084206927b08ee0fd4017909922363b2c888910302ba13bc2928825105a1f94295877125ee000c19e900904ea18847db402f8b7e0fd4410847724f61034017909322263b1488690ff02ba13bc292882510561f9442f81cd0afe1982017c5bf07ea49ec206882125b200bc3278477011240c482f906120b63a5c82a85a90c7a0574277865b0ad61492017c5bf07ea208423b927b081a4b64172806700a6388482f905b1d2e415401683d51fda188401740538d42014a033c4551c5500be7108f8120c6416c017905e80b738ac7c8903121264264848863d0485014e1b7858110c21f1c184402b8022014c96c806708ee12a402d840d0056445c886863d1d8a002c6b8846d1f61016e34b805a80cf4b6402ec2bd019900ae015869725b2016e02d864e805700ac4f3405b8b722c3a015d2d900560b9435a402ba2d2019496c81c7009a1ad48dc85b90bae4b3c93d84af01d215a40c1817310a600ac1ab835b05660b1c05983bf1689014e01f801100a64b640664007809e001a029c04d03de0194029829f057a12cc172805b0922041474481bb0b7201a402e911300ce453419785a1081603a4067835b02e6029464040678b721c1c04685e480bb0af425982e5092206ec082804d00d207bc61b829f1d1216e402e82730e0e094c0b480a680bb0af425982e5092206ec082804d00d207bc032829f00b646e42dc82d7229a0c542d0840b01d2033c1ad80a507ea113a02dc4771d1247bc02d805d01da388202ec05d1c1e0edc7eb405d80ba392c1db90e080bb019c02e8e1d076e4072033ce53076e43a202ec2e30d42070427c405b9fc202f48869113204a0b8c1668b5f0a22292a029c59f02c209fc2dc804d154a4b6429d80ac8093023c1cf833e807f082400884f50982167c25e403b8646038a01cc5d50ba605448ba4035800a037a008c0f7002200d42ce4011802200d44cd4011a07600ec01c8209006a002c95c913110a6) (ReplayFast.packedGroup 6 0x19d2003c4590001001600185bd000a183c02740058b7a0a841c28865033a157c00040038002000c003807d0006028c30b8003000e17041228005050a002c2cd801105ae46e42204011800e039c097400b8006001c8a6812e800b140c0ab40038006001416d864d0b2616842cd8e5702fa00041bd92b318d2002c03c81a7003e279c55280bd09c2016c024400b8002000c00282db0b36193472b92b318d20b5c0dc800b047202a403a807104a2133c3888636801747748dc8204800b039c075868d0001000e00080ff0002000c2af900700162ecc005893b0eea00442b7800500f90046744800b8eea10041f884030ae232ec2b384b500fa06d4002c11b03fe04b2001c5b500fe1a2c3a492b3064201443248045004a1192000c013000a000422e8601001a45d42da85e91c2e0dac07a920903160664116807b025100060018005080e100c00080c90a99000e00080050a9a03dc2068409019100060058001080e103407b4001800a06cc00080130a0645d400a80410022125c222838d0812062c001918f06b6028200ac0050549000600280010a9a01e40f982a4800300140d9801322ea15340d58079002a111407b838d07ea16fc204800308a202840148019051a00040c9805509ee192c00384c6803300142a68e17040e06dc0864015808217cc11a401380260054002834716ee3512009c005001606cc00980790032005400d8445001a193c55c401b800a06ac0208235022a385a00cc0050356008a00ac0130e86005403c86110c16019c01d805e802b004c0028063007a06ac0394013800a1532008c041008d0016008801d000a184c3a1860d00c201440344005802a006400292a31411001600880150032006c0a9801300ca001400880150032006c42980f70b6a015c0a780fb06ae112a009c011002a006400d812f002603da00dc01d002e00ac0978013008500660088853133500560088853088a005413d9209133500562228011002a2c0c00c806d046900660088015003a08e403780790c2a183c01b84450d6a0ccc33180190082081a00ac011003a111402883f7002a124411a401580221854222885300ae006a008c0110bda01da008c615002a01e44b5825d00a20034205820904c2006c5048445004200241178013013e00445e9804b08ee124c24384712219006e5d0899a802b006c30b8031141211140108057000e03dc01c801480630034020899a8037017400d8079081600d4018914d043900d6504844500424534009401b801a185c307801b14121114010805700e203dc1c6840d08121b8400180c9043a00d45a985d9071e03c432484b8806b1d3c1328059071e029c4e78607015e1474889402180f604ba00dc60f00ba0104986801b004201bc0fe82552372014c14282008043010467880348037006c01080d4806b08d401a821c80bb01fc02e8077810203dc1c68017000604bc156817f00ed020622280410559017630a807f011a479c3078617001a2d4c3a7805c80ff31a404685ec80f728242228003071a054a021c6b500f203dc01f85bd03ee0e5c307804280f308cc0038236808318bc063804080932acc16389a6808f111407b401d90a60b02009c009008e1534009801d008e08742f685b710a646ac0d780d0808f014400e4033848e189200ec009002202d402380090022001c7db8fb109260e340238007013d002605f859f001233ec2048853003a00ac0368033036201e4024860f05e101260248835085101e62f083e307ca0124021846700e900ce0dd803280eb06ec18e4031837600c201ec1bb007900660dd801880e706ec0cb406d83760bda034c1bb01b9019e0dd821880c706ec0d2406183760da202fc1bb05cd01760dd81ce80b706ec08e40598376093a02ac1bb0af5014e0dd8318809f06ec223404d837610ca024c1bb0835010e0dd8180806f06ec1eb40338cda03a2014c5c309f60b2c0194007800e00dc014821d178e09c414b4037a572266a003c007005208745e38037053a0a1470b40378356001c13b8bc70052087414b899a800f010c014821d18de0dec0db812d03760d7c8c68711178e0c0c00380f6805335c46b5803700524ae45e380ab03b6012201bc0292572019401b8c970d6a088201bc02918de4ae401b8bc718de069c032804304b2076c07d4029a57201940928043178e17140f28c1525b20ddc01481110cf22b6c322823f00b100a6905806f024e010c0dd81050052266a020d0cb046900de15182be802719ac1cc804d0082037c09382d100c6017c027801300a64ae405c8227049600dc16f837f01ed00de30a803680a70e6402080df00c6049c092866b010e0baa009c013063602e429f83f700a9013e3f68ca504a621e418d83010171013602680f70bda16dc26b8853043a0342026c011016a03dc2f681ad0976214c05b403f807e3932025d117075243a2024c04b1a8a09ec29d899a808f002c62340458dfa0ac437586f300a209f421f808a807f093471f83b51ca100ee37581a2806f06ec1394017802e0c2c30b8228802f00dc01d8017006f11840234017808e0fd42158017009e10ac50481bb0b46108a00bc047072a28241fa81bb085616fc00b80e1006e0b0c21182570439005e02385bf081200fc1fa860f141206ec21580170b461ea4388862b0b4e0b5412a8044807700ec0d940478b7e)) (q (ReplayFast.packedGroup 3 0x16d4005800d05aa31a420580570c2e00243e985ed06f6266c59d8ba1053200cc0c9818b03322dfc13f8281004e48fc16481e30896100c1f884d30a0e11d4613400d800a4acc34286870099002e000800500164acc3428687009a028a005c00718de31a401680012352002c13d82868017001c04c85b508160db44cd4007800e00344cd40078016148c000837b058201e400286b513ce001c000837b03e6003c6a2802f0bbe01ac30b91a109ce077a005c005002e1004066400786e6005c200803e800b003400286fb03ea0002002c5bd000a001c1c286730816002c20086750002148c4cd802f003d002e00080071766) (ReplayFast.packedGroup 0 0x4001837b1a89000e0018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26136 : (runProg 6 (evenMask 217) (s26136,get4 s26136 0) p26136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h72 h76 h88 h90 h92 h99 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7454 u99 99),(R u1 Z4 1)⟩,⟨Z965,(R Z4857 u72 72),Z965,Z965⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5846,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6754,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7697 u99 99),(R u65 Z226 65)⟩,⟨(R u118 Z1112 118),(R Z5184 u120 120),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2141,Z6104,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4368,Z7799,(R (R Z485 u12 12) u26 26)⟩,⟨Z1412,(R Z5370 u120 120),Z1412,Z1412⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨(R u118 Z3223 118),(R Z7107 u92 92),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4726 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5565 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6574 u99 99),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R Z7231 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7600 u99 99) u108 108),(R u65 Z28 65)⟩,⟨Z986,(R (R Z4895 u72 72) u120 120),Z986,Z986⟩,⟨(R Z2024 u99 99),(R Z5866 u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 Z2820 63),(R Z6822 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z281,(R Z4028 u72 72),(R Z7724 u108 108),Z281⟩,⟨(R u24 Z1183 24),(R (R Z5230 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2167,(R Z6152 u108 108),Z2167,Z2167⟩,⟨Z3087,(R Z6983 u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),(R Z4458 u120 120),(R Z7834 u108 108),(R u79 Z555 79)⟩,⟨Z1495,(R Z5412 u120 120),Z1495,Z1495⟩,⟨(R Z2369 u38 38),Z6422,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7128 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4773 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1774 36),(R (R Z5586 u26 26) u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2534 113),(R Z6609 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7258 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R Z7648 u92 92),(R u65 Z63 65)⟩,⟨Z1046,(R Z5085 u120 120),Z1046,Z1046⟩,⟨(R Z2054 u38 38),(R Z6011 u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z6851 u99 99) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4180 u120 120),Z7750,(R u79 Z341 79)⟩,⟨(R u24 Z1199 24),Z5293,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2189,(R Z6197 u99 99),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7011 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4632,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1528,Z5457,Z1528,Z1528⟩,⟨Z2390,Z6496,Z2390,Z2390⟩,⟨(R u63 Z3274 63),Z7152,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4796 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1832 36),(R Z5740 u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6652,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3575,Z7287,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7670 u92 92),(R u65 Z116 65)⟩,⟨Z1076,(R Z5135 u120 120),Z1076,Z1076⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R Z2990 u26 26),Z6894,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4302 u120 120),(R Z7776 u99 99),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5327 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z6232,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3199 u54 54),Z7046,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z695,Z4680,Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2465,Z6542,Z2465,Z2465⟩,⟨Z3347,Z7181,Z3347,Z3347⟩⟩,⟨⟨Z913,(R (R (R Z4821 u26 26) u72 72) u90 90),Z913,Z913⟩,⟨(R u102 Z1899 102),Z5824,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2682,Z6698,Z2682,Z2682⟩,⟨Z3639,(R Z7378 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,Z7473,(R u1 Z9 1)⟩,⟨Z970,(R Z4879 u72 72),Z970,Z970⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5850 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2745 113),Z6760,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3982 u72 72),(R Z7702 u99 99),(R u65 Z237 65)⟩,⟨(R u118 Z1122 118),(R Z5191 u120 120),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6945,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4392 u26 26) u90 90),(R Z7809 u108 108),(R u76 Z496 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5394 u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2347,Z6320,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7112 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2520 49),(R (R Z6582 u99 99) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3460,(R Z7235 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7615,(R u65 Z34 65)⟩,⟨Z999,(R Z4899 u72 72),Z999,Z999⟩,⟨(R Z2029 u99 99),Z5902,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z2847 127),(R Z6830 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4038 u72 72) u120 120),(R Z7733 u99 99),(R u102 Z291 102)⟩,⟨(R u24 Z1187 24),(R Z5244 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨Z3096,Z6989,Z3096,Z3096⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4496,Z7841,(R (R u76 Z612 76) u92 92)⟩,⟨Z1500,(R Z5416 u120 120),Z1500,Z1500⟩,⟨(R u102 Z2376 102),Z6436,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3262 127),Z7133,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1820 36),(R Z5660 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2543 49),Z6618,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z7264 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R (R Z7653 u92 92) u99 99),(R u65 Z67 65)⟩,⟨Z1052,(R Z5099 u120 120),Z1052,Z1052⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6856,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4200 u26 26) u90 90),Z7755,(R Z349 u72 72)⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨Z2198,Z6204,Z2198,Z2198⟩,⟨(R u127 Z3154 127),Z7019,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4640 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z5462,Z1536,Z1536⟩,⟨(R u102 Z2394 102),Z6508,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3296 127),Z7157,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1836 36),Z5746,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R Z7340 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3866,(R Z7677 u92 92),(R Z139 u99 99)⟩,⟨Z1081,Z5147,Z1081,Z1081⟩,⟨Z2121,Z6074,Z2121,Z2121⟩,⟨Z2997,(R Z6905 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4314 u26 26) u90 90),(R Z7781 u99 99),(R u65 Z441 65)⟩,⟨Z1350,(R (R Z5335 u26 26) u90 90),Z1350,Z1350⟩,⟨(R u36 Z2259 36),(R Z6248 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3203 u54 54),Z7058,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5531 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,(R Z6549 u108 108),Z2478,Z2478⟩,⟨Z3373,Z7191,Z3373,Z3373⟩⟩,⟨⟨Z922,(R (R (R Z4825 u26 26) u72 72) u90 90),Z922,Z922⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6719 u92 92),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3656,Z7387,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7568 u92 92),(R u65 Z19 65)⟩,⟨(R u24 Z975 24),(R Z4885 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1972 102),(R Z5854 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6774 u108 108),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨Z247,(R (R (R Z3996 u26 26) u72 72) u90 90),Z7712,Z247⟩,⟨(R u24 Z1136 24),(R Z5205 u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2149,(R Z6134 u99 99),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z6972 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4408 u26 26) u90 90),Z7822,(R Z510 u90 90)⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨Z2352,(R Z6332 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7119 u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4763 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1727 36),(R (R Z5576 u26 26) u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2526 113),(R Z6588 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z7241,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R Z7636 u92 92),(R u1 Z39 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5059 u26 26) u90 90),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u36 Z2037 36),Z5990,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2855 u120 120),Z6836,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z4128,(R Z7738 u99 99),(R u15 Z305 15)⟩,⟨(R u24 Z1191 24),Z5261,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2181,Z6182,Z2181,Z2181⟩,⟨(R Z3119 u92 92),(R Z6996 u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4512,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1509,(R (R Z5423 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u102 Z2382 102),(R (R Z6460 u92 92) u99 99),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R Z7138 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4784 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1824 36),Z5725,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2550 49),Z6632,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3522,(R Z7273 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R (R Z7657 u92 92) u99 99),Z88⟩,⟨Z1063,(R (R Z5107 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2095,Z6042,Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6866,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4232,(R Z7760 u108 108),(R u24 Z369 24)⟩,⟨Z1274,(R Z5310 u120 120),Z1274,Z1274⟩,⟨(R (R Z2237 u99 99) u108 108),Z6210,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7027 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z680,Z4656,Z680,Z680⟩,⟨Z1546,(R Z5491 u120 120),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6522,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7163 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4810 u72 72) u120 120),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1844 36),(R Z5751 u120 120),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2610 49),(R Z6676 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7356,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R Z7682 u92 92),(R u76 Z181 76)⟩,⟨(R u24 Z1088 24),Z5172,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2133,(R Z6082 u108 108),Z2133,Z2133⟩,⟨Z3012,Z6910,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R (R Z7787 u99 99) u108 108),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),(R (R Z5339 u26 26) u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2301,(R Z6258 u99 99),Z2301,Z2301⟩,⟨(R u118 Z3212 118),Z7067,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z717,(R Z4700 u120 120),Z717,Z717⟩,⟨(R u24 Z1623 24),(R (R Z5537 u26 26) u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2500,Z6554,Z2500,Z2500⟩,⟨Z3380,Z7201,Z3380,Z3380⟩⟩,⟨⟨Z941,(R Z4836 u72 72),Z941,Z941⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5835 u120 120),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2700,Z6727,Z2700,Z2700⟩,⟨Z3665,Z7434,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7591,(R u65 Z23 65)⟩,⟨(R u24 Z982 24),(R Z4889 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1981,Z5859,Z1981,Z1981⟩,⟨(R (R u118 Z2801 118) u120 120),Z6808,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4008 u72 72),Z7717,(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5222 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z6144,Z2153,Z2153⟩,⟨Z3075,(R (R Z6977 u92 92) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4426,Z7827,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1481,Z5406,Z1481,Z1481⟩,⟨Z2360,Z6410,Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R Z7123 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4768 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1770 36),(R (R Z5582 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2530 113),(R Z6600 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7250,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7643 u92 92) u99 99),(R u1 Z43 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5074 u26 26) u90 90),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u36 Z2047 36),(R Z5996 u99 99),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,(R Z6843 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),Z4164,(R Z7743 u108 108),(R u15 Z317 15)⟩,⟨(R u24 Z1195 24),Z5267,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2185 u108 108),Z6190,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7004 u99 99) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R (R Z5430 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2386,(R (R Z6474 u92 92) u108 108),Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z7144 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4791 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1828 36),Z5734,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2570 113),Z6638,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3555,(R Z7278 u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R Z7663 u92 92),(R u1 Z103 1)⟩,⟨Z1071,(R (R Z5111 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2107,(R Z6056 u92 92),Z2107,Z2107⟩,⟨Z2977,Z6878,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4260 u26 26) u90 90),(R Z7769 u99 99),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5323,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2244 36),Z6218,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3183,Z7040,Z3183,Z3183⟩⟩,⟨⟨Z689,(R Z4664 u120 120),Z689,Z689⟩,⟨(R Z1551 u90 90),(R Z5507 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6535 u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨Z902,(R (R (R Z4814 u26 26) u72 72) u90 90),Z902,Z902⟩,⟨(R Z1893 u38 38),(R Z5820 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6687 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R (R Z7365 u99 99) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R Z7692 u108 108),(R u1 Z201 1)⟩,⟨Z1108,Z5176,Z1108,Z1108⟩,⟨Z2137,Z6092,Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z6921,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z481 u12 12),Z4348,(R Z7793 u99 99),(R Z481 u12 12)⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨Z2313,(R Z6276 u108 108),Z2313,Z2313⟩,⟨(R u118 Z3218 118),Z7097,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z721,Z4716,Z721,Z721⟩,⟨(R Z1656 u88 88),(R (R Z5541 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2504,Z6560,Z2504,Z2504⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩,⟨⟨Z951,(R Z4853 u72 72),Z951,Z951⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5842,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2724 u54 54),Z6747,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3680,(R Z7444 u99 99),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R (R Z7456 u99 99) u108 108),(R u1 Z5 1)⟩,⟨Z966,(R Z4858 u72 72),Z966,Z966⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5847 u120 120),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2738 113),(R Z6755 u99 99),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3918 u26 26) u90 90),(R Z7698 u99 99),(R u65 Z227 65)⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨Z2142,Z6106,Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4372 u26 26) u90 90),Z7802,(R u76 Z486 76)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5371,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2343,Z6312,Z2343,Z2343⟩,⟨Z3226,(R Z7108 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),(R Z4728 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5566 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6576 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7232 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7604 u99 99),(R u65 Z30 65)⟩,⟨(R u24 Z987 24),(R Z4896 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2025 u99 99),(R Z5867 u120 120),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u63 Z2823 63),(R (R Z6824 u92 92) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4032 u72 72),(R Z7726 u108 108),(R u102 Z282 102)⟩,⟨(R u24 Z1184 24),(R (R Z5231 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2168,Z6156,Z2168,Z2168⟩,⟨Z3091,Z6985,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),Z4484,(R Z7836 u108 108),(R u79 Z557 79)⟩,⟨Z1496,Z5413,Z1496,Z1496⟩,⟨(R Z2370 u38 38),Z6428,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3259 127),Z7130,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4776 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,(R Z5605 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2535 113),(R Z6610 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R Z7259 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R Z7649 u92 92),(R u65 Z64 65)⟩,⟨Z1048,Z5087,Z1048,Z1048⟩,⟨(R u102 Z2058 102),Z6016,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2940 113),(R Z6852 u99 99),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,Z7751,(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),Z5294,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2191,(R Z6198 u99 99),Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z7016,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4634,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z5458,Z1529,Z1529⟩,⟨(R u102 Z2391 102),(R Z6500 u99 99),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3291 127),(R Z7153 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4797 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1833 36),Z5741,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2575 113),(R Z6654 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3582,(R (R Z7334 u92 92) u99 99),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7672 u92 92),(R u65 Z117 65)⟩,⟨(R u24 Z1077 24),Z5141,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2115,(R Z6066 u99 99),Z2115,Z2115⟩,⟨(R Z2991 u26 26),(R Z6896 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4304 u120 120),(R (R Z7777 u99 99) u108 108),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5328 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u36 Z2253 36),Z6234,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3200,(R Z7048 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z702,(R Z4682 u120 120),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5520 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2475,Z6544,Z2475,Z2475⟩,⟨Z3352,(R Z7183 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4822 u26 26) u72 72) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1900 102),(R Z5825 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2688,Z6700,Z2688,Z2688⟩,⟨Z3641,Z7379,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z7479 u108 108),(R u1 Z12 1)⟩,⟨(R u24 Z971 24),(R (R Z4880 u72 72) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1968 102),(R Z5851 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6761,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3988 u72 72),Z7705,(R u65 Z238 65)⟩,⟨(R Z1123 u88 88),Z5193,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6961,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4396 u26 26) u90 90),(R Z7811 u108 108),(R u76 Z498 76)⟩,⟨Z1447,Z5398,Z1447,Z1447⟩,⟨Z2348,Z6322,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7113 u92 92) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4756 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5571 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2522 49),(R (R Z6583 u99 99) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3462,(R Z7237 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3747,(R Z7618 u108 108),Z35⟩,⟨Z1000,(R Z4900 u72 72),Z1000,Z1000⟩,⟨Z2030,(R Z5918 u99 99),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6832,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4040 u72 72) u120 120),(R Z7734 u99 99),(R u102 Z292 102)⟩,⟨(R u24 Z1188 24),Z5247,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2172,Z6170,Z2172,Z2172⟩,⟨Z3099,(R Z6992 u99 99),Z3099,Z3099⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4500,(R Z7843 u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1502,(R (R Z5418 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2377,Z6440,Z2377,Z2377⟩,⟨(R u127 Z3263 127),Z7134,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4781 u72 72) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1821 36),Z5688,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2544 49),Z6620,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z7265,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R (R Z7654 u92 92) u99 99),(R u65 Z69 65)⟩,⟨Z1053,(R (R Z5102 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2087,Z6034,Z2087,Z2087⟩,⟨(R u113 Z2952 113),Z6863,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4210,Z7756,(R u24 Z356 24)⟩,⟨(R Z1257 u26 26),Z5301,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z7021,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1540,Z5463,Z1540,Z1540⟩,⟨Z2397,Z6512,Z2397,Z2397⟩,⟨(R u127 Z3297 127),(R Z7158 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4806 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1837 36),(R Z5747 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z7346,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7678 u92 92) u108 108),Z141⟩,⟨Z1082,Z5167,Z1082,Z1082⟩,⟨Z2128,Z6076,Z2128,Z2128⟩,⟨Z3002,Z6906,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4316 u26 26) u90 90),(R (R Z7782 u99 99) u108 108),(R u65 Z446 65)⟩,⟨Z1351,(R (R Z5336 u26 26) u90 90),Z1351,Z1351⟩,⟨(R Z2265 u12 12),Z6250,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u118 Z3208 118),Z7061,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z714,Z4694,Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5534 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2479,(R Z6550 u108 108),Z2479,Z2479⟩,⟨Z3375,(R Z7193 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z938,(R Z4827 u72 72),Z938,Z938⟩,⟨Z1923,(R Z5832 u120 120),Z1923,Z1923⟩,⟨(R Z2697 u100 100),Z6720,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3658,(R Z7388 u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7581,(R u65 Z20 65)⟩,⟨(R u24 Z976 24),(R (R Z4886 u72 72) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨(R u118 Z2797 118),Z6776,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z261,(R Z4000 u72 72),(R Z7713 u108 108),Z261⟩,⟨Z1167,(R (R Z5208 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2150,(R Z6136 u99 99),Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R (R Z6973 u92 92) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z7823 u108 108),Z512⟩,⟨Z1471,Z5403,Z1471,Z1471⟩,⟨Z2354,Z6338,Z2354,Z2354⟩,⟨(R u127 Z3251 127),Z7120,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4764 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R (R Z5577 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2527 113),(R Z6590 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R Z7243 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7638 u92 92) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5062,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨(R u24 Z2869 24),(R Z6839 u99 99),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4136 u26 26) u90 90),(R Z7740 u99 99),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),Z5262,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7001 u99 99),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4522,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1510,(R (R Z5424 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u102 Z2383 102),(R Z6464 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R Z7139 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1825 36),(R Z5729 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2551 49),(R Z6633 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R (R Z7659 u92 92) u99 99),(R u1 Z91 1)⟩,⟨Z1065,(R (R Z5108 u26 26) u90 90),Z1065,Z1065⟩,⟨Z2096,Z6044,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6868,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4242 u120 120),(R Z7762 u108 108),(R u24 Z372 24)⟩,⟨Z1277,(R Z5311 u120 120),Z1277,Z1277⟩,⟨(R Z2238 u108 108),Z6212,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7028 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z682,Z4657,Z682,Z682⟩,⟨(R Z1547 u90 90),(R Z5496 u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6524,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7164 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z887,(R Z4811 u72 72),Z887,Z887⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R Z6679 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z7357 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3878,(R Z7688 u99 99),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1090 24),Z5173,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2134,(R Z6084 u108 108),Z2134,Z2134⟩,⟨(R Z3013 u90 90),(R Z6912 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z455,Z4328,(R (R Z7788 u99 99) u108 108),Z455⟩,⟨(R Z1389 u92 92),Z5341,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2303,(R Z6260 u99 99),Z2303,Z2303⟩,⟨(R u118 Z3214 118),Z7071,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z718,Z4708,Z718,Z718⟩,⟨(R u24 Z1624 24),(R (R Z5538 u26 26) u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2501 u108 108),Z6556,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3384,(R Z7215 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z948,(R Z4838 u72 72),Z948,Z948⟩,⟨(R u102 Z1954 102),(R Z5836 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2712 49),Z6737,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3666,(R Z7435 u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7592 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z983 24),(R Z4890 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1990,(R Z5863 u120 120),Z1990,Z1990⟩,⟨Z2806,(R Z6809 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R Z271 u38 38),(R Z4018 u72 72),(R Z7718 u108 108),(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5223 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨Z3084,(R Z6979 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4440,Z7829,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,Z5408,Z1490,Z1490⟩,⟨Z2361,Z6412,Z2361,Z2361⟩,⟨(R u127 Z3255 127),Z7124,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1771 36),(R (R Z5583 u26 26) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2531 113),Z6602,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7645 u92 92),(R u1 Z44 1)⟩,⟨Z1023,Z5081,Z1023,Z1023⟩,⟨(R u36 Z2048 36),Z5998,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2917 49),Z6845,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4168,Z7747,(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),Z5285,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2186 u108 108),Z6192,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7005 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4544 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨Z2387,(R (R Z6476 u92 92) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3271 63),Z7145,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4792 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1829 36),(R Z5735 u120 120),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2571 113),Z6640,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3559,(R Z7283 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R Z7667 u92 92),(R u1 Z104 1)⟩,⟨Z1072,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1072,Z1072⟩,⟨Z2108,Z6058,Z2108,Z2108⟩,⟨Z2986,Z6882,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z415 1),Z4288,(R Z7770 u99 99),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5324 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z3189,(R Z7041 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z690,Z4668,Z690,Z690⟩,⟨(R Z1552 u90 90),(R (R Z5510 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6536 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩,⟨⟨Z903,(R (R (R Z4815 u26 26) u72 72) u90 90),Z903,Z903⟩,⟨(R Z1894 u38 38),Z5821,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6688 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7370,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,Z7693,(R u1 Z213 1)⟩,⟨(R u118 Z1109 118),Z5177,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2138,Z6098,Z2138,Z2138⟩,⟨(R Z3017 u90 90),Z6925,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4356,(R Z7795 u99 99),(R (R Z482 u12 12) u26 26)⟩,⟨Z1399,Z5367,Z1399,Z1399⟩,⟨Z2318,Z6278,Z2318,Z2318⟩,⟨(R u118 Z3220 118),(R Z7098 u99 99),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z722,Z4720,Z722,Z722⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5560 u26 26) u90 90),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2505 u108 108),Z6566,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3417,(R Z7222 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z952,(R Z4854 u72 72),Z952,Z952⟩,⟨(R u102 Z1959 102),Z5843,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6748,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3682,Z7446,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,Z7470,(R u1 Z6 1)⟩,⟨Z967,(R Z4876 u72 72),Z967,Z967⟩,⟨(R u102 Z1965 102),Z5848,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2739 113),Z6757,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3958,(R Z7699 u99 99),(R u65 Z232 65)⟩,⟨(R u118 Z1120 118),(R Z5187 u120 120),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6939,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4376 u26 26) u90 90),(R Z7803 u108 108),(R u76 Z489 76)⟩,⟨(R Z1416 u26 26),Z5372,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2344,(R Z6314 u99 99),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R (R Z7109 u92 92) u99 99),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4732,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5567 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6578 u99 99),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R (R Z7233 u92 92) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R Z7613 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z988 24),(R Z4897 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2027,(R Z5869 u120 120),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z6826 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4034 u72 72),Z7729,(R u102 Z283 102)⟩,⟨(R u24 Z1185 24),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2169,Z6160,Z2169,Z2169⟩,⟨Z3092,(R Z6987 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z593 76),Z4488,Z7837,(R u76 Z593 76)⟩,⟨Z1497,Z5414,Z1497,Z1497⟩,⟨(R Z2373 u38 38),(R Z6430 u108 108),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3260 127),Z7131,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4777 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,(R Z5635 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z6612 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,(R (R Z7260 u99 99) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7651 u92 92),(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5088 u26 26) u90 90),Z1049,Z1049⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6018,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u113 Z2943 113),(R Z6853 u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4194,Z7753,(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R Z5295 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2192,(R Z6200 u99 99),Z2192,Z2192⟩,⟨(R u127 Z3152 127),(R Z7017 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4636,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z5460,Z1530,Z1530⟩,⟨(R u102 Z2392 102),Z6504,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3293 127),Z7154,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4798 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1834 36),Z5743,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2576 113),(R Z6656 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3585,(R Z7336 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z7673 u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),Z5143,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2116,(R Z6068 u99 99),Z2116,Z2116⟩,⟨Z2992,Z6900,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z4306,(R Z7778 u99 99),(R u65 Z437 65)⟩,⟨Z1344,(R (R Z5329 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2254,Z6242,Z2254,Z2254⟩,⟨(R Z3201 u54 54),Z7052,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z703,(R Z4684 u120 120),Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5521 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2476,Z6546,Z2476,Z2476⟩,⟨Z3357,Z7185,Z3357,Z3357⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1901 102),Z5828,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6708,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R Z7480 u108 108),(R u1 Z15 1)⟩,⟨Z972,(R Z4881 u72 72),Z972,Z972⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5852,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 Z2788 118),(R Z6767 u92 92),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3992 u72 72),Z7706,(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5194 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2147,Z6130,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6962 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4400 u26 26) u90 90),(R Z7818 u108 108),(R u76 Z500 76)⟩,⟨Z1452,Z5399,Z1452,Z1452⟩,⟨Z2349,Z6328,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R Z7117 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4757 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R (R Z5572 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6584 u99 99) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7238,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R Z7623 u108 108),(R u1 Z36 1)⟩,⟨Z1006,(R (R Z4901 u72 72) u120 120),Z1006,Z1006⟩,⟨(R u36 Z2035 36),Z5954,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2850 127),(R Z6834 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4044 u72 72),(R (R Z7736 u99 99) u108 108),(R u102 Z293 102)⟩,⟨(R u24 Z1189 24),(R Z5255 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2179,Z6172,Z2179,Z2179⟩,⟨Z3108,Z6994,Z3108,Z3108⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4502 u120 120),(R Z7845 u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1503,(R (R Z5419 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u102 Z2379 102),(R Z6454 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3264,Z7136,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),(R Z4782 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1822 36),Z5693,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2545 49),Z6629,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,(R Z7267 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R (R (R Z7655 u92 92) u99 99) u108 108),(R u65 Z70 65)⟩,⟨Z1057,(R (R Z5103 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2090,Z6036,Z2090,Z2090⟩,⟨(R u113 Z2953 113),(R Z6864 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4224,Z7758,(R u24 Z365 24)⟩,⟨(R Z1259 u26 26),(R Z5307 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2214,Z6207,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z7022 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4652,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1541,(R Z5485 u120 120),Z1541,Z1541⟩,⟨Z2401,(R Z6514 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3300 127),Z7159,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z864,(R Z4807 u72 72),Z864,Z864⟩,⟨(R u36 Z1838 36),Z5749,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2606 49),Z6672,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3596,(R Z7348 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R (R Z7679 u92 92) u108 108),(R Z162 u12 12)⟩,⟨Z1084,Z5168,Z1084,Z1084⟩,⟨Z2130,Z6078,Z2130,Z2130⟩,⟨Z3003,Z6907,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R Z7784 u99 99),(R u65 Z447 65)⟩,⟨Z1364,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1364,Z1364⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3209,Z7062,Z3209,Z3209⟩⟩,⟨⟨Z715,Z4696,Z715,Z715⟩,⟨Z1606,(R (R Z5535 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2495,(R Z6551 u108 108),Z2495,Z2495⟩,⟨Z3376,Z7195,Z3376,Z3376⟩⟩,⟨⟨Z939,(R Z4831 u72 72),Z939,Z939⟩,⟨(R u102 Z1951 102),Z5833,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6724,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3661,(R Z7427 u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7588 u99 99),(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4887 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,Z5856,Z1978,Z1978⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6782,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨Z268,(R Z4004 u72 72),Z7714,Z268⟩,⟨Z1168,Z5211,Z1168,Z1168⟩,⟨Z2151,Z6140,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6974 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z7824 u108 108),(R u15 Z531 15)⟩,⟨Z1478,Z5404,Z1478,Z1478⟩,⟨Z2355,(R Z6404 u92 92),Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7121,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4765 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),(R (R Z5580 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2528 113),(R Z6592 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7640 u92 92),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),Z5066,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2039,(R Z5994 u99 99),Z2039,Z2039⟩,⟨(R u24 Z2878 24),Z6841,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,Z7741,(R u15 Z309 15)⟩,⟨(R u24 Z1193 24),(R Z5265 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2183 u108 108),(R Z6186 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7002 u99 99),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨Z1514,(R (R Z5427 u26 26) u90 90),Z1514,Z1514⟩,⟨Z2384,(R Z6466 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R Z7140 u99 99) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4786 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1826 36),Z5732,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6634 u108 108),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3525,Z7275,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z7660 u92 92),(R u1 Z92 1)⟩,⟨Z1069,(R (R Z5109 u26 26) u90 90),Z1069,Z1069⟩,⟨Z2104,Z6052,Z2104,Z2104⟩,⟨Z2961,Z6873,Z2961,Z2961⟩⟩,⟨⟨Z375,Z4252,Z7765,Z375⟩,⟨Z1280,(R (R Z5313 u26 26) u90 90),Z1280,Z1280⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6214 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3175,(R Z7030 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z686,Z4658,Z686,Z686⟩,⟨(R Z1548 u90 90),(R Z5503 u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6532,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z7166 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z888 u26 26),(R Z4812 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1891,Z5818,Z1891,Z1891⟩,⟨(R u113 Z2622 113),(R Z6680 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,Z7361,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7690,Z194⟩,⟨Z1093,Z5174,Z1093,Z1093⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z6914,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z459,Z4340,(R (R Z7790 u99 99) u108 108),Z459⟩,⟨(R Z1390 u92 92),(R Z5349 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2304,Z6270,Z2304,Z2304⟩,⟨Z3215,Z7075,Z3215,Z3215⟩⟩,⟨⟨Z719,(R Z4710 u120 120),Z719,Z719⟩,⟨Z1629,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1629,Z1629⟩,⟨(R Z2502 u108 108),Z6558,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3395,Z7217,Z3395,Z3395⟩⟩,⟨⟨Z949,(R Z4851 u72 72),Z949,Z949⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5838,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2717 49),Z6738,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,Z7437,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7598 u99 99),(R u65 Z25 65)⟩,⟨Z984,(R (R Z4891 u72 72) u120 120),Z984,Z984⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6811,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4020 u72 72),Z7722,(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5224 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨Z3085,(R Z6981 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4444,Z7831,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1492,(R Z5409 u120 120),Z1492,Z1492⟩,⟨Z2364,(R Z6416 u99 99),Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7125,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1772 36),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2532 113),Z6604,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7252 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7646 u92 92),(R u1 Z45 1)⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨(R u36 Z2049 36),Z6002,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6847,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z323,Z4172,Z7748,Z323⟩,⟨(R u24 Z1197 24),Z5286,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R u63 Z3128 63),(R Z7008 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4624,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u26 26),Z5443,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u102 Z2388 102),(R Z6492 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3272 63),(R Z7147 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4793 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1830 36),Z5736,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6642,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3560,(R Z7284 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z113,Z3847,(R (R Z7668 u92 92) u108 108),Z113⟩,⟨Z1074,(R (R Z5113 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2109,Z6060,Z2109,Z2109⟩,⟨(R Z2988 u26 26),Z6890,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),Z4292,(R (R Z7771 u99 99) u108 108),(R u1 Z421 1)⟩,⟨(R Z1286 u90 90),Z5325,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2247 36),Z6222,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3196,Z7042,Z3196,Z3196⟩⟩,⟨⟨Z691,Z4672,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5514 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6538,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R Z7176 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1896 u38 38),Z5822,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z6690,Z2647,Z2647⟩,⟨Z3632,(R Z7372 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,Z7694,(R u65 Z221 65)⟩,⟨Z1110,Z5178,Z1110,Z1110⟩,⟨Z2139,Z6100,Z2139,Z2139⟩,⟨Z3018,(R Z6927 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4360 u120 120),Z7797,(R (R Z483 u12 12) u26 26)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨(R u118 Z3221 118),Z7100,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z723,(R Z4722 u120 120),Z723,Z723⟩,⟨Z1659,(R (R Z5562 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2509 49),Z6568,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7229 u92 92) u99 99),Z3418,Z3418⟩⟩,⟨⟨Z953,(R Z4855 u72 72),Z953,Z953⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5844 u120 120),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6752 u92 92),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3683,Z7447,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3699,Z7471,(R u1 Z7 1)⟩,⟨Z969,(R Z4877 u72 72),Z969,Z969⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5849,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2744 113),(R Z6759 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3980 u72 72),(R (R Z7700 u99 99) u108 108),(R u65 Z233 65)⟩,⟨(R u118 Z1121 118),Z5189,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2144,Z6112,Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6941 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z492,(R (R Z4380 u26 26) u90 90),(R Z7808 u108 108),Z492⟩,⟨(R (R Z1418 u12 12) u26 26),Z5393,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2345,Z6318,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7111 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4753 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5568 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6580 u99 99),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R Z7234 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,Z7614,(R u65 Z32 65)⟩,⟨(R u24 Z989 24),(R (R Z4898 u72 72) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2028 u99 99),(R Z5870 u120 120),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u127 Z2846 127),Z6829,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,(R Z4036 u72 72),Z7731,Z290⟩,⟨(R u24 Z1186 24),(R (R Z5234 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2170,Z6166,Z2170,Z2170⟩,⟨Z3094,Z6988,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z602 76),Z4492,Z7839,(R u76 Z602 76)⟩,⟨Z1499,(R Z5415 u120 120),Z1499,Z1499⟩,⟨Z2375,(R Z6432 u108 108),Z2375,Z2375⟩,⟨(R u127 Z3261 127),(R Z7132 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4778 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1819 36),Z5638,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2540 113),Z6616,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R Z7261 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R (R Z7652 u92 92) u99 99),(R u65 Z66 65)⟩,⟨Z1051,Z5091,Z1051,Z1051⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6855 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4198 u26 26) u90 90),(R Z7754 u108 108),(R u79 Z346 79)⟩,⟨(R u24 Z1202 24),Z5296,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2193,Z6202,Z2193,Z2193⟩,⟨(R u127 Z3153 127),Z7018,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4638 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,(R Z5461 u120 120),Z1534,Z1534⟩,⟨Z2393,Z6506,Z2393,Z2393⟩,⟨(R u127 Z3294 127),Z7155,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1835 36),(R Z5744 u120 120),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2577 113),Z6660,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3587,(R (R Z7338 u92 92) u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R Z7674 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z1079 24),(R Z5145 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2119,Z6070,Z2119,Z2119⟩,⟨Z2994,Z6902,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),Z4308,(R Z7779 u99 99),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5333 u26 26) u90 90),Z1349,Z1349⟩,⟨(R u36 Z2256 36),(R Z6246 u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3202 u54 54),Z7057,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5530 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,Z6548,Z2477,Z2477⟩,⟨Z3372,(R Z7190 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z917,(R (R (R Z4824 u26 26) u72 72) u90 90),Z917,Z917⟩,⟨(R u102 Z1906 102),Z5830,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2695 u120 120),Z6716,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3652,(R Z7383 u108 108),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7485,(R u1 Z18 1)⟩,⟨Z974,(R Z4884 u72 72),Z974,Z974⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5853,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6772,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨Z244,(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7707 u108 108),Z244⟩,⟨(R u24 Z1130 24),Z5197,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2148,Z6132,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z6966 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R (R Z4404 u26 26) u90 90),Z7819,Z503⟩,⟨Z1469,(R Z5400 u120 120),Z1469,Z1469⟩,⟨Z2351,(R Z6330 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7118,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1726 36),(R (R Z5573 u26 26) u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2525 113),(R Z6586 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7239 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7629,(R u1 Z38 1)⟩,⟨Z1012,(R (R Z4902 u72 72) u120 120),Z1012,Z1012⟩,⟨(R u36 Z2036 36),Z5970,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2852 127),Z6835,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4048 u72 72),(R Z7737 u99 99),(R Z294 u72 72)⟩,⟨(R u24 Z1190 24),Z5260,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2180,Z6174,Z2180,Z2180⟩,⟨(R Z3118 u108 108),Z6995,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4504 u120 120),(R Z7847 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1504,(R (R Z5420 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2380,(R Z6456 u92 92),Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z7137 u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4783 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1823 36),(R Z5706 u120 120),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2549 49),Z6630,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,Z7272,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R (R Z7656 u92 92) u99 99),(R u65 Z71 65)⟩,⟨Z1058,(R (R Z5104 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2093,Z6038,Z2093,Z2093⟩,⟨(R u113 Z2955 113),Z6865,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4228,(R Z7759 u108 108),(R u24 Z367 24)⟩,⟨(R Z1260 u26 26),Z5308,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6208,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u127 Z3164 127),Z7026,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4653,Z671,Z671⟩,⟨Z1542,Z5489,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u120 120),Z7162,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4809 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1843 36),(R Z5750 u120 120),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2608 49),(R Z6674 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3602,Z7355,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3874,(R (R Z7681 u92 92) u108 108),(R u76 Z175 76)⟩,⟨(R u24 Z1087 24),(R Z5169 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨Z3005,(R Z6908 u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z449 65),Z4324,(R Z7786 u99 99),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z5338 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨(R u118 Z3211 118),(R Z7063 u108 108),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z716,(R Z4698 u120 120),Z716,Z716⟩,⟨(R u24 Z1617 24),(R (R Z5536 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2496,(R Z6552 u108 108),Z2496,Z2496⟩,⟨Z3378,(R Z7197 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z940,(R (R Z4835 u72 72) u120 120),Z940,Z940⟩,⟨(R u102 Z1952 102),Z5834,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6726 u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3663,(R (R Z7429 u92 92) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,Z7590,(R u65 Z22 65)⟩,⟨(R u24 Z981 24),(R Z4888 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1980,(R Z5857 u120 120),Z1980,Z1980⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6786,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4006 u72 72),Z7715,(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5219 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2152,Z6142,Z2152,Z2152⟩,⟨Z3071,(R Z6975 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4420 u26 26) u90 90),(R Z7826 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,(R Z5405 u120 120),Z1479,Z1479⟩,⟨Z2358,Z6408,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7122,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4767 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5581 u26 26) u90 90) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6599 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7248 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R Z7642 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5070 u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2040,(R Z5995 u99 99),Z2040,Z2040⟩,⟨(R Z2880 u54 54),Z6842,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z315 15),Z4160,Z7742,(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),Z5266,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2184 u108 108),(R Z6188 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7003 u99 99),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4538,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1515,Z1515⟩,⟨(R u102 Z2385 102),(R Z6472 u92 92),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3269 63),(R Z7141 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4788 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1827 36),Z5733,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2569 113),(R Z6636 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,Z7277,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,(R (R Z7662 u92 92) u108 108),(R u1 Z101 1)⟩,⟨Z1070,(R (R Z5110 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2105,(R Z6054 u92 92),Z2105,Z2105⟩,⟨Z2965,(R Z6875 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4256,Z7767,Z406⟩,⟨(R Z1282 u90 90),Z5316,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R Z6216 u108 108),Z2243,Z2243⟩,⟨Z3177,Z7031,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4660,Z688,Z688⟩,⟨(R Z1549 u90 90),(R Z5506 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6534 u99 99),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z7167,Z3324,Z3324⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1892 u38 38),Z5819,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6686 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3618,(R Z7363 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,Z7691,(R u1 Z200 1)⟩,⟨Z1107,(R Z5175 u120 120),Z1107,Z1107⟩,⟨Z2136,Z6090,Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6916,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z466,Z4344,(R Z7791 u99 99),Z466⟩,⟨(R Z1392 u92 92),Z5365,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2312,(R Z6274 u108 108),Z2312,Z2312⟩,⟨(R u118 Z3217 118),(R Z7077 u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z720,(R Z4712 u120 120),Z720,Z720⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5540 u26 26) u90 90),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2503 u108 108),Z6559,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3412,(R Z7218 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z950,(R Z4852 u72 72),Z950,Z950⟩,⟨(R u102 Z1957 102),Z5839,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2719 49),Z6742,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R Z7439 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7599 u99 99),(R u65 Z27 65)⟩,⟨Z985,(R Z4894 u72 72),Z985,Z985⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6813 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4024 u72 72),(R Z7723 u108 108),(R Z273 u38 38)⟩,⟨Z1181,(R (R Z5228 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2156,(R Z6150 u108 108),Z2156,Z2156⟩,⟨Z3086,Z6982,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4456,(R Z7833 u108 108),(R u79 Z550 79)⟩,⟨Z1494,Z5411,Z1494,Z1494⟩,⟨Z2367,Z6420,Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4771 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1773 36),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2533 113),Z6608,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7257 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R (R Z7647 u92 92) u108 108),(R u65 Z62 65)⟩,⟨Z1044,Z5084,Z1044,Z1044⟩,⟨Z2050,(R Z6010 u108 108),Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R Z6849 u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R Z7749 u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),Z5287,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2188 u108 108),Z6196,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3136 63),Z7009,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1526 u26 26),(R Z5451 u120 120),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u102 Z2389 102),Z6494,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4795 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1831 36),Z5738,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6644,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3561,(R Z7286 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7669 u92 92),(R u65 Z115 65)⟩,⟨Z1075,(R (R Z5114 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2110,Z6062,Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R Z6892 u99 99),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4296,(R Z7775 u99 99),(R u1 Z424 1)⟩,⟨Z1287,Z5326,Z1287,Z1287⟩,⟨Z2248,Z6224,Z2248,Z2248⟩,⟨(R Z3198 u54 54),(R Z7044 u99 99),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z694,Z4676,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5517 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z6540,Z2454,Z2454⟩,⟨Z3345,(R Z7179 u99 99),Z3345,Z3345⟩⟩,⟨⟨(R Z912 u90 90),(R (R (R Z4819 u26 26) u72 72) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R u36 Z2664 36),Z6692,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3637,Z7377,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,Z7696,(R u65 Z225 65)⟩,⟨(R u118 Z1111 118),Z5183,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2140,Z6102,Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R Z6934 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4364,(R Z7798 u108 108),(R Z484 u26 26)⟩,⟨Z1403,Z5369,Z1403,Z1403⟩,⟨Z2326,Z6290,Z2326,Z2326⟩,⟨Z3222,(R Z7102 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z4724 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6572 u99 99),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7230 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z964,(R (R Z4856 u72 72) u120 120),Z964,Z964⟩,⟨(R u102 Z1961 102),Z5845,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6753,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3684,(R Z7448 u108 108),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26136 ok26136)
