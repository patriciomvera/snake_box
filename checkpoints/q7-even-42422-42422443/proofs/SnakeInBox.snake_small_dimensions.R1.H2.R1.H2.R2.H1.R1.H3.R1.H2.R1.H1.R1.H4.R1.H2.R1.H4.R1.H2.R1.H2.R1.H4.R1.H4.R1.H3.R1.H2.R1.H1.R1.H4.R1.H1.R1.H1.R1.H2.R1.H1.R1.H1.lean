import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050873) (lf 1062947375842558002) (lf 57349)) (node (lf 3959644179) (lf 1135026965952036954) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 138550008840236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145191) (lf 14094426194) (lf 16175145191) (lf 16175145191))) (node (node (lf 9740061028098481635332) (lf 3162419) (lf 9002956974950468698186) (lf 9740061028098481635332)) (node (lf 1318945) (lf 131951059927056) (lf 1318945) (lf 1318945)) (node (lf 131405532717199) (lf 138546787385396) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 1099008066416705644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 129204361732267) (lf 963853889584152600) (lf 129204361732267) (lf 129204361732267)) (node (lf 2039961) (lf 14362083414) (lf 2039961) (lf 2039961)) (node (lf 112434528969722038816768052) (lf 127553281785876) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 107212584943640) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 774711498374479912) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1004384090159480844) (lf 876645) (lf 876645)) (node (lf 16846119099) (lf 120958225186866) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1044943977549987910) (lf 1204363)) (node (lf 33537051025421) (lf 702640713149677584) (lf 33537051025421) (lf 33537051025421)) (node (lf 125357547602052) (lf 837765194645454894) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1004417078058942514) (lf 1925227) (lf 1925227))) (node (node (lf 10268844169) (lf 3350935) (lf 10268844169) (lf 10268844169)) (node (lf 352291) (lf 9298122862643030704144) (lf 352291) (lf 352291)) (node (lf 132505178595473) (lf 113262180548666) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 127552476479496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 15906218155) (lf 783712100559470620) (lf 15906218155) (lf 15906218155)) (node (lf 121510733373595) (lf 113256140800078) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798647) (lf 1062930883168141332) (lf 7986798647) (lf 7986798647))) (node (node (lf 85772108734596) (lf 94562496806956) (lf 85772108734596) (lf 85772108734596)) (node (lf 101717040758936) (lf 837761895305265192) (lf 101717040758936) (lf 101717040758936)) (node (lf 1925315) (lf 1004410478975811604) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 13556596796) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1155205) (lf 3326229) (lf 1099005864776204392) (lf 1155205)) (node (lf 121506840682645) (lf 9664102416) (lf 121506840682645) (lf 121506840682645)) (node (lf 1908935) (lf 100062001020980) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234301610) (lf 122609640030268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3227975) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1089990970954113218) (lf 14630469696) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153054011731837136) (lf 108861046964236) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 1135039055815114836) (lf 51133398294557) (lf 51133398294557)) (node (lf 1693419988264583272) (lf 114360350015526) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1134999473396285480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 1004413778718703654) (lf 1941733) (lf 1941733)) (node (lf 1007735) (lf 114362497499206) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 1099008059235991612) (lf 13355786375)) (node (lf 86441664369572614215221262) (lf 8855274904083629555728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 688180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 1004423676470984774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997286160605194) (lf 3195219) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11342766217) (lf 837753100017549336) (lf 11342766217) (lf 11342766217)) (node (lf 12544308438262509764628) (lf 1117024657037197376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880275) (lf 990868890009960460) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (node (lf 133053122240658) (lf 119857237147676) (lf 133053122240658) (lf 133053122240658)) (node (lf 1826911) (lf 1004384089891045384) (lf 1826911) (lf 1826911)) (node (lf 16712016057) (lf 127554758180906) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393367) (lf 16913031292) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311901) (lf 9150422824656682041388) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 1099000916034355242) (lf 16577781959) (lf 16577781959)) (node (lf 2023615) (lf 120960372670546) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 107764488110140) (lf 548869)) (node (lf 10537361547) (lf 1117024662070427760) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 963864884700430380) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 15570108479) (lf 15638257833) (lf 15638257833))) (node (node (lf 92918464454791) (lf 3391797) (lf 9003056064037875679324) (lf 92918464454791)) (node (lf 6509830173) (lf 7896134284241535614992) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125265038) (lf 1080963973643763766) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 666607515668217864) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3490145) (lf 5301739535) (lf 5301739535)) (node (lf 837765199746654346) (lf 756690503600504860) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 67626206978131) (lf 14630518874) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104933028069) (lf 7674647256766074994708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980732527781374738436) (lf 85765396914204) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 783718697629237288) (lf 135802102669479) (lf 135802102669479)) (node (lf 843811) (lf 122607895674892) (lf 843811) (lf 843811)) (node (lf 68727732084797) (lf 1507388) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1089541) (lf 3195149) (lf 990902981044699210) (lf 1089541)) (node (lf 33537050976269) (lf 756683908678221840) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 963865983540789294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 12819300412) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 15369314437) (lf 1116971880478933008) (lf 15369314437) (lf 15369314437)) (node (lf 50033618231379) (lf 136351925076026) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242064) (lf 936849886690279432) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 783712103512260636) (lf 1433647) (lf 1433647)) (node (lf 138003407855771) (lf 1117005965339394126) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130775) (lf 9002893894868871446548) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 107214061436974) (lf 3691192343) (lf 3691192343)) (node (lf 136351858360472) (lf 92365419708456) (lf 136351858360472) (lf 136351858360472)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719069) (lf 15570108476) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1613957) (lf 3490073) (lf 1062957271447273532) (lf 1613957)) (node (lf 8117288054694580748428) (lf 1080943082922737680) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613961) (lf 102260219002932) (lf 1613961) (lf 1613961)) (node (lf 68726792478765) (lf 129757338239036) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476885643) (lf 3162443) (lf 11476885643) (lf 11476885643)) (node (lf 100616656707719) (lf 783709901536215064) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 16912449600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 30240126951443) (lf 9297996768450533867548) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725987057693) (lf 1117024657037197408) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130805) (lf 129753513033766) (lf 16712130805) (lf 16712130805))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 95669054717996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455)) (node (lf 115457138689183988937637950) (lf 129755660517446) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3506473) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 1564833) (lf 79170474868752) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 16643981364) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 1004418179181199434) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743115) (lf 3424597) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402121) (lf 83569326686232) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672326) (lf 117661569302606) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16309182643) (lf 8560280119092047478796) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 138548935098396) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 14966390792) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 909820588183748650) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 981897981551394894) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570745373) (lf 963864884029161516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1564856) (lf 1908841) (lf 1908841)) (node (lf 9445859000902036996286) (lf 127558113624156) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 120958627840060) (lf 77978150488493595035746308)) (node (lf 14698111123) (lf 684626313834856464) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 11677368366) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 15838576703) (lf 16712016101) (lf 16712016101))) (node (node (lf 11342520455) (lf 3424567) (lf 11342520455) (lf 11342520455)) (node (lf 4362346513) (lf 9298086833846011674640) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 100062001266742) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 12349145096) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3195235) (lf 5301985295) (lf 5301985295)) (node (lf 1053944579064422538) (lf 774704901304713244) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033349713947) (lf 16107044960) (lf 50033349713947) (lf 50033349713947)) (node (lf 136355885498596) (lf 936849887495585812) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83418980840616371656237060) (lf 981891931620196380) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 837761893560385576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 1099000914021089292) (lf 1892581) (lf 1892581)) (node (lf 68727329366109) (lf 13960151120) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 990906279579582544) (lf 1409392645)) (node (lf 85835946946058649289785356) (lf 774698306382430224) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893165191) (lf 11677630510) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 122609103994954) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 15302197380) (lf 6346382606463792283672) (lf 15302197380) (lf 15302197380)) (node (lf 50033618214931) (lf 1080966172667281466) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107217) (lf 1044909887320457224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44532435656713) (lf 3441009) (lf 44532435656713) (lf 44532435656713)) (node (lf 11142328850567594819598) (lf 927827290380206108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 117654187327572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 8560280123490093989908) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 13087719478) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 11275075624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 1004396186532397094) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609606975724) (lf 111063828348996) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 990902974870536252) (lf 2617319431)) (node (lf 990879889489035404) (lf 819734302656217104) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1044949476048404616) (lf 524340) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13429734148749317144620) (lf 1004413780731969604) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 1035927981531660455) (lf 10200973336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135158341) (lf 138546787287104) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 101164465487884) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155217544) (lf 3375485) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 92487031301390908245950482) (lf 963856087936139292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441811996) (lf 122604673818632) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283625) (lf 990883183661121574) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1261025489527685140) (lf 14362001443) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 33539064438813) (lf 94563637559340) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 122607895920682) (lf 7047274535) (lf 7047274535)) (node (lf 2105567) (lf 127556905664586) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 8560280149878373056580) (lf 13745036271623)) (node (lf 1564827) (lf 1080943082922835984) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 1080977167783411764) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1004418179583852624) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962468488) (lf 10201235480) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16577650899) (lf 136353267253326) (lf 16577650899) (lf 16577650899)) (node (lf 66528306159669) (lf 12349243412) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460931489842) (lf 1080949679992766492) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 70925010313297) (lf 122604673794056) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980599027) (lf 8560280135584721895466) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458905) (lf 117660831105108) (lf 12416458905) (lf 12416458905)) (node (lf 516151) (lf 1135001672419377196) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 1826876) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658067553) (lf 134155988795496) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 936856486981271620) (lf 1597573)) (node (lf 8043618171440365453450) (lf 702640711002193936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 819750793988456494) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803241) (lf 16376389748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325701) (lf 3391803) (lf 92919001325701) (lf 92919001325701)) (node (lf 10805813393) (lf 1080943082922999824) (lf 10805813393) (lf 10805813393)) (node (lf 1513271052884099088) (lf 102261024358458) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856946281) (lf 111059801817096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3178857) (lf 13892722831) (lf 13892722831)) (node (lf 59926403964941) (lf 774704903452196892) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 138554572243056) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147479) (lf 1098979474081218580) (lf 8121147479) (lf 8121147479))) (node (node (lf 702645114753925252) (lf 92364614205475) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107875993) (lf 92365419610152) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925351) (lf 14966489108) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672658419804) (lf 15839199340) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 1098993770148298834) (lf 10000343173)) (node (lf 86322065875085) (lf 9297933711458680799248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630405) (lf 927837187193028654) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 129757338861676) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3293509) (lf 5033385995) (lf 5033385995)) (node (lf 30239724199943) (lf 85772107743256) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020456222074355730) (lf 9298276008120105762874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347153) (lf 97865930522636) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10035389081661512728584) (lf 3539313) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 1134992876326256668) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555817045) (lf 131948912312404) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 12349390886) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 107214598307894) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 927833887852838952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241477) (lf 122607895887910) (lf 15638241477) (lf 15638241477)) (node (lf 1153060609204256988) (lf 127556503011396) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 1044956066809086012) (lf 4765048839)) (node (lf 221207) (lf 9297978747454954586128) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 6442975284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 1062972120760156228) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3539279) (lf 24740957921293) (lf 24740957921293)) (node (lf 1384489) (lf 1080947480969248792) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 119853210615872) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 936849886958714892) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 1134992876326354972) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 122609103093823) (lf 138553297944732) (lf 138553297944732)) (node (lf 136905641238713) (lf 108863060230186) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 1597536) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 819749696624312364) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257863) (lf 1004413778987139114) (lf 15638257863) (lf 15638257863)) (node (lf 2056415) (lf 120960238452816) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293829) (lf 3440943) (lf 9003074065242245660740) (lf 22541129293829)) (node (lf 1826967) (lf 9664364560) (lf 1826967) (lf 1826967)) (node (lf 100949364644899552838074382) (lf 138546787287092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 1062972121699680338) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 3490139) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 981868287690965016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 786516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 111060607123476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 83567178965016) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1080949679992864796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12987084341976450695200) (lf 1004413776705437704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315739) (lf 108863597101106) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 1080981571400237142) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 119858310889516) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 14966898758) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 8658034753) (lf 990893085037396018) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 90117) (lf 17249050865) (lf 7748515314347014651954) (lf 90117)) (node (lf 6107127819) (lf 131954482479200) (lf 6107127819) (lf 6107127819)) (node (lf 1441222253865320480) (lf 94564443127852) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 132506789404841) (lf 14966997074) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9740061028098951421958) (lf 3227955) (lf 9003002010946742485066) (lf 9740061028098951421958)) (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125297862) (lf 1135039055815114804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 76974940848136) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3408225) (lf 1140973579) (lf 1140973579)) (node (lf 102815948431499) (lf 981868288093667352) (lf 102815948431499) (lf 102815948431499)) (node (lf 16644751512) (lf 131955757547606) (lf 16644751512) (lf 16644751512)) (node (lf 112434676543674628493180980) (lf 129752305074196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 963877532842246168) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 774711499179786280) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 12818939916) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 127555295051826) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3293449) (lf 1098987173078532166) (lf 1597579)) (node (lf 18143888187405) (lf 9150287701274697891856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 11677466670) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1004418177570586674) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 3375425) (lf 11342585993) (lf 11342585993)) (node (lf 417827) (lf 981863890047156240) (lf 417827) (lf 417827)) (node (lf 16174948497) (lf 12482936890) (lf 16174948497) (lf 16174948497)) (node (lf 70926084186193) (lf 129751499767816) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892968591) (lf 3195245) (lf 13892968591) (lf 13892968591)) (node (lf 130303739125901) (lf 783712101364776988) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003542139035) (lf 1080977167783460942) (lf 138003542139035) (lf 138003542139035)) (node (lf 7986667575) (lf 7748515297854340235284) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 13087637548) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 9297996775047603634216) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990851) (lf 1004411578487455764) (lf 1990851) (lf 1990851)) (node (lf 139105067245789) (lf 13959299132) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221601413) (lf 3326231) (lf 936856480001851452) (lf 13221601413)) (node (lf 121506840682637) (lf 79170474770448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630345) (lf 1080963973643681844) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 120959097602108) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3260743) (lf 13624254603) (lf 13624254603)) (node (lf 100617059377319) (lf 9297915701458217795608) (lf 100617059377319) (lf 100617059377319)) (node (lf 981902380672499858) (lf 786496) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011731804368) (lf 114358605185036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114908697043081) (lf 3375481) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 837755299040804892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 1117010363385905238) (lf 68725718605853) (lf 68725718605853)) (node (lf 1693423836756623464) (lf 115459861659686) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14429905047) (lf 524323) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 963862685677174824) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 1004417077253636134) (lf 16443547845) (lf 16443547845)) (node (lf 974959) (lf 115462009143366) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 7453376426261984362564) (lf 11208351879)) (node (lf 1319067) (lf 9150422809263519252496) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 14630469684) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091565) (lf 1062972120894373958) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997285959254020) (lf 3277139) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637749927) (lf 9297996766251510611992) (lf 15637749927) (lf 15637749927)) (node (lf 1761367) (lf 1135039055815114816) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 7674728317161321299980) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3473791) (lf 5570453523) (lf 5570453523)) (node (lf 133053390676114) (lf 10469769244) (lf 133053390676114) (lf 133053390676114)) (node (lf 794719) (lf 1004393985495842824) (lf 794719) (lf 794719)) (node (lf 9445854497302812360888) (lf 129753781469226) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 113255335444515) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661785629) (lf 11543248940) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781927) (lf 12819251250) (lf 16577781927) (lf 16577781927)) (node (lf 1958111) (lf 127557442535506) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 111063023042620) (lf 90119)) (node (lf 12550643867) (lf 5756068777307456864272) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 1116987273641721900) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 15570821224) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731907719) (lf 3424565) (lf 9003074085033454960744) (lf 9731907719)) (node (lf 2214797329) (lf 8043708236831480463376) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 12214501430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 91268592222216) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3514795) (lf 5301723147) (lf 5301723147)) (node (lf 1053944579064430763) (lf 92369446043676) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51133398278171) (lf 131956025983066) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135043461982863588) (lf 8117369114535909539860) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840616371656237074) (lf 85766403686428) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 100617327796375) (lf 783718698434543656) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 68727732019293) (lf 13154844740) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 872488965) (lf 3244301) (lf 1044946176573243466) (lf 872488965)) (node (lf 51129237020685) (lf 6420241635954756255760) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 981880382318706734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 14966784060) (lf 7449960523) (lf 7449960523))) (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 11544100996) (lf 1134986279256850448) (lf 11544100996) (lf 11544100996)) (node (lf 47834460741651) (lf 138550948364346) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323209296) (lf 990893082218823688) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361898505) (lf 3211631) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 837755296490618908) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407790235) (lf 1135020364117311566) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130743) (lf 9002947938064399990804) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 1597492) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1134999473396121640) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1004423673115541524) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 15838576700) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3522841) (lf 909835981346619452) (lf 1105927)) (node (lf 990879889489084564) (lf 1134986279256490000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908945) (lf 102261024309300) (lf 1908945) (lf 1908945)) (node (lf 68727060930605) (lf 134153237332028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3195211) (lf 13624369291) (lf 13624369291)) (node (lf 127005875314855) (lf 783709902341521432) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 117653516222528) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 129751768203276) (lf 8255348851) (lf 8255348851))) (node (node (lf 936828446616682632) (lf 3539321) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 32439150206995) (lf 10469507100) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718556701) (lf 1135039055815114848) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775554745) (lf 134151559610406) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143619751945) (lf 688163) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504365) (lf 837764092583641132) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449944167) (lf 1099000915765919782) (lf 7449944167) (lf 7449944167)) (node (lf 2105595) (lf 134153707094086) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 9002947964452679057476) (lf 13356032135)) (node (lf 1826977) (lf 963849490866372624) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 16912449588) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399415980) (lf 1004423676739420234) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293049483) (lf 3359063) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416524425) (lf 1080947480969347096) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248672278) (lf 119860592590926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 91269397528596) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 7896134290838605381660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 1004400582565707784) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 990885382684377130) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876937) (lf 113262784675918) (lf 10268876937) (lf 10268876937)) (node (lf 95507501207548606221221916) (lf 94564442964012) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66528037642343) (lf 1827000) (lf 66528037642343) (lf 66528037642343)) (node (lf 2105473) (lf 129757136912476) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 127555697705020) (lf 1106053)) (node (lf 12550627467) (lf 684626314640162832) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 95663149187118) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 15839256684) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (node (lf 6509830161) (lf 963849490866536464) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 9150666024534118629430) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 9127297032) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3228003) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 67626072694811) (lf 16643981408) (lf 67626072694811) (lf 67626072694811)) (node (lf 138554908754148) (lf 945857086750343188) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321931657363) (lf 107212853477404) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 92363272126504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1004393986301149204) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 14094368850) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 1098992670636671056) (lf 4630618117)) (node (lf 85837127537679366701088780) (lf 7895981161854204739600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503909063) (lf 11677728814) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 114362028589136) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 15302230148) (lf 6420169582758764707864) (lf 15302230148) (lf 15302230148)) (node (lf 102158438020456222141603906) (lf 1135009369001033786) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192074449) (lf 81373255860236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 85767544537116) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 1117010363385823316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 927848737836482614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 131952670539816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 12819152934) (lf 7852564549) (lf 7852564549)) (node (lf 1153060609606975708) (lf 114362363281476) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 990906273405468732) (lf 4764803079)) (node (lf 270359) (lf 7896026197850478526480) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 5637668916) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 1004417079266902084) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 15944059559947) (lf 3359055) (lf 15944059559947) (lf 15944059559947)) (node (lf 1035923583082487942) (lf 927825091356950552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 117654187327552) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 882806691430170636) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 85768349941788) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 122605479125012) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018101) (lf 12349423658) (lf 17249018101) (lf 17249018101))) (node (node (lf 1261021641035644936) (lf 14362894422) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570860077) (lf 94564442865708) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 105014769451050) (lf 6912794663) (lf 6912794663)) (node (lf 2105535) (lf 129755928952906) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541129293831) (lf 3326251) (lf 9003002007648207601732) (lf 22541129293831)) (node (lf 1826971) (lf 1116971880478670864) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 1135020364117164084) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211051) (lf 1004423677142073424) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 3539287) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 10201333784) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 138552290541646) (lf 14430134423) (lf 14430134423)) (node (lf 68727329415221) (lf 9932603412) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 107212048171024) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 1116978477548601372) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332555735073) (lf 882810539452432392) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980599019) (lf 12349489202) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 13087014996) (lf 12416393353) (lf 12416393353)) (node (lf 516143) (lf 113261241024556) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 13153894463) (lf 66528037642281) (lf 66528037642281)) (node (lf 8658067521) (lf 134156257230956) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 945863686236028996) (lf 1138823)) (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 837765192497971246) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145129) (lf 122607895986226) (lf 16175145129) (lf 16175145129))) (node (node (lf 10268778629) (lf 3440955) (lf 10268778629) (lf 10268778629)) (node (lf 10805780625) (lf 1116971880478834704) (lf 10805780625) (lf 10805780625)) (node (lf 1513271053890756624) (lf 1080966172667019322) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129856946257) (lf 114358336749576) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723149) (lf 774704904257503260) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003542139091) (lf 138555109113976) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147447) (lf 882786895388966932) (lf 8121147447) (lf 8121147447))) (node (node (lf 85772108734610) (lf 107213658685480) (lf 85772108734610) (lf 85772108734610)) (node (lf 136901614297257) (lf 1134999473396023336) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 114852675792889672658419772) (lf 16376070260) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122437) (lf 3178773) (lf 1044956072177893468) (lf 1122437)) (node (lf 121506572230805) (lf 783705504295010320) (lf 121506572230805) (lf 121506572230805)) (node (lf 1712327) (lf 1135002771931168814) (lf 1712327) (lf 1712327)) (node (lf 16846250187) (lf 134155385372788) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3342661) (lf 5033517067) (lf 5033517067)) (node (lf 56628540203047) (lf 7600761203478323494936) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 13825065024) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 12349177868) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10035389081661512712200) (lf 3178869) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057755) (lf 136347495694420) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393833) (lf 11140562982) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 963862685006069800) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908965) (lf 122606687060006) (lf 1908965) (lf 1908965)) (node (lf 1056887) (lf 129755526299716) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 1062970465587003452) (lf 9597689991)) (node (lf 221199) (lf 837748699823554576) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 131948912050228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873069) (lf 1099000917779185732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 1134990677303001112) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045589) (lf 131948912312384) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 945857086213472268) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 3359103) (lf 3422740499) (lf 3422740499)) (node (lf 133603213598867) (lf 113260167282716) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553297944732) (lf 122610311200831) (lf 138553297944732) (lf 138553297944732)) (node (lf 16712114361) (lf 114360618450986) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094462613) (lf 16107724912) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311925) (lf 102266124582956) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257831) (lf 1004418177033715754) (lf 15638257831) (lf 15638257831)) (node (lf 2056383) (lf 127557308317776) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 9003002008747719229510) (lf 22541666230281)) (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 131405666967755) (lf 117654187327540) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 1099000918718709842) (lf 7449960527) (lf 7449960527))) (node (node (lf 774704907479523466) (lf 3539291) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90068884532266470469812234) (lf 83569326850072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040023) (lf 16107044948) (lf 2040023) (lf 2040023)) (node (lf 66528305913909) (lf 114359142055956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29138736029715) (lf 83567380529176) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578662) (lf 1116978477548699676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 106390194929471084095471648) (lf 1004418174752014344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16846315707) (lf 111062620389426) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1135024766928781398) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047702560) (lf 11543511084) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13282196226605860044840) (lf 14966931530) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 8657969249) (lf 1098979476094484530) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 8117504239017405317170) (lf 155653)) (node (lf 6107389979) (lf 136352529055840) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1080958476085788716) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 14765514844) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740061028098951421956) (lf 3309875) (lf 8117513262709334491216) (lf 9740061028098951421956)) (node (lf 2214830097) (lf 138548129792016) (lf 2214830097) (lf 2214830097)) (node (lf 8191291231262545068174) (lf 12214337590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 828739306377019400) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3440993) (lf 1140973575) (lf 1140973575)) (node (lf 129205167038635) (lf 756690502795198492) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794139) (lf 136353804124246) (lf 1794139) (lf 1794139)) (node (lf 112434676557187076642734132) (lf 134150351650836) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801187861) (lf 107212585041944) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 94569274638376) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 14966423564) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 129754318340146) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3326217) (lf 936859785516154954) (lf 1597587)) (node (lf 33537319477261) (lf 9297861653864642740240) (lf 33537319477261) (lf 33537319477261)) (node (lf 47834057990151) (lf 927837185984954414) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255283307) (lf 1062972119552196658) (lf 8255283307) (lf 8255283307))) (node (node (lf 11342651529) (lf 3408193) (lf 11342651529) (lf 11342651529)) (node (lf 11611218053) (lf 9298140877041540218896) (lf 11611218053) (lf 11611218053)) (node (lf 131955422773392) (lf 12483035194) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577380161132323242088) (lf 134149546344456) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906218125) (lf 7600842270470639566876) (lf 15906218125) (lf 15906218125)) (node (lf 138003407855819) (lf 963883576398102606) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130803) (lf 8117450179329202356244) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 13087653934) (lf 1677910035) (lf 1677910035)) (node (lf 136351858475160) (lf 11274813480) (lf 136351858475160) (lf 136351858475160)) (node (lf 1089999768121016514) (lf 1004413777510744084) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 139105067180253) (lf 14093533244) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1220741) (lf 3424537) (lf 990899676335603772) (lf 1220741)) (node (lf 121506572181645) (lf 963849490866274320) (lf 121506572181645) (lf 121506572181645)) (node (lf 1712325) (lf 102258876825652) (lf 1712325) (lf 1712325)) (node (lf 68727060930667) (lf 122610311200828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 96218610196615) (lf 774702702281457688) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089988771729391762) (lf 16107044928) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011597586640) (lf 115458116829196) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114909770817677) (lf 3424633) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 1135024762163822678) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693423836756607080) (lf 120957419880486) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 7896026202252887867526) (lf 548928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026797) (lf 9298122875837170237480) (lf 35738222026797) (lf 35738222026797)) (node (lf 2007269) (lf 1004418176765280294) (lf 2007269) (lf 2007269)) (node (lf 974943) (lf 120959567364166) (lf 974943) (lf 974943)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 1319063) (lf 9664200720) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 786484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127590573) (lf 1099000917913403462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997286160605188) (lf 3293523) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101716168335497) (lf 10201071640) (lf 101716168335497) (lf 101716168335497)) (node (lf 65426781003847) (lf 1135043453861691456) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315731) (lf 8117504218126684389388) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322962) (lf 131951865233436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 778331) (lf 1004396184519131144) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 113262784577614) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810925) (lf 927836086473326636) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 14966734898) (lf 15503777959) (lf 15503777959)) (node (lf 1958079) (lf 129756465823826) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 114361557975100) (lf 155655)) (node (lf 14698127515) (lf 684626311687372816) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1135001672419639340) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 15570108511) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001325703) (lf 3506485) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362346521) (lf 927820694518611984) (lf 4362346521) (lf 4362346521)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 93467615510536) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3539297) (lf 3154239495) (lf 3154239495)) (node (lf 1053937981860438154) (lf 756690504942682140) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 67626206978123) (lf 136354072559706) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135043461982863588) (lf 101165002358804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980840614172431630340) (lf 13087506460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 7600842277067709333544) (lf 135801968418983) (lf 135801968418983)) (node (lf 876579) (lf 1004410478438940684) (lf 876579) (lf 876579)) (node (lf 70926889558125) (lf 13289062470) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 1098989372101787722) (lf 1409359877)) (node (lf 51131384569877) (lf 774698305040252944) (lf 51131384569877) (lf 51131384569877)) (node (lf 14430101703) (lf 1080959575597252654) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 122608701341764) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3522881) (lf 1812045835) (lf 1812045835)) (node (lf 15302230184) (lf 9150666003643397701648) (lf 15302230184) (lf 15302230184)) (node (lf 63228026200147) (lf 102261024522298) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132188991568) (lf 1098979473275912200) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 18143082815497) (lf 3285391) (lf 18143082815497) (lf 18143082815497)) (node (lf 11142112669538808283150) (lf 85766202359836) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9224371956933029675210) (lf 9150666037728258162766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 8117513229723985657876) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 13087014964) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 113260972589096) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 1062972117538930708) (lf 7047258181) (lf 7047258181)) (node (lf 139104664527069) (lf 16375513148) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 990900775847247932) (lf 1006706695)) (node (lf 990879889489084556) (lf 819734301314039824) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712265) (lf 1080966172666970164) (lf 1712265) (lf 1712265)) (node (lf 13429788193594314408036) (lf 134155384815676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 100617059360903) (lf 837753097467363352) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 6443139136) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 134149814779916) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 3187075) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 63225878454323) (lf 927827290380304412) (lf 63225878454323) (lf 63225878454323)) (node (lf 12839492374438441861148) (lf 1135043453861691488) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712130793) (lf 101166210318374) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330320810210796666888) (lf 688195) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 94562295382060) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 12819185706) (lf 7986815079) (lf 7986815079)) (node (lf 2105591) (lf 114362765934666) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 8117513256112264724548) (lf 7305658333200028598407)) (node (lf 1269911) (lf 981863889644290064) (lf 1269911) (lf 1269911)) (node (lf 61028331806791) (lf 113255335444532) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930598572) (lf 1062972121162809418) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321394720901) (lf 3408215) (lf 86321394720901) (lf 86321394720901)) (node (lf 15637881001) (lf 1134990677303099416) (lf 15637881001) (lf 15637881001)) (node (lf 12618104422856248573974) (lf 13825212494) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 93468420816916) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 107212048072720) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 981870486714220572) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827031) (lf 122607895642120) (lf 1827031) (lf 1827031)) (node (lf 8255266907) (lf 7453367404769078444074) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416393365) (lf 1080977167783411747) (lf 12416393365) (lf 12416393365)) (node (lf 532543) (lf 1080958476085624876) (lf 532543) (lf 532543)) (node (lf 62129454243881) (lf 516156) (lf 62129454243881) (lf 62129454243881)) (node (lf 8658067577) (lf 134155183489116) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 129754720993340) (lf 1138821)) (node (lf 14698111115) (lf 702640710196887568) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 95663954493486) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 15839518828) (lf 15638241449) (lf 15638241449))) (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 6510092321) (lf 981863889644453904) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192721) (lf 12482773050) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 107761266884616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 33538124898317) (lf 774704902110019612) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 16912449632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138555110105316) (lf 990893083024130068) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 11274715176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 9932627988) (lf 1990885) (lf 1990885)) (node (lf 68727329235005) (lf 14765457500) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 990907379091210322) (lf 4630683653)) (node (lf 85837127663781805736280084) (lf 774698307187736592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430036103) (lf 131953073193006) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 122609506648144) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 3227973) (lf 5033287691) (lf 5033287691)) (node (lf 1368103) (lf 702645108243398680) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 9150666026733141884986) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 91268860657676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 85768349843484) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 119853210615892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 107214598209590) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 136350717116456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 14966636582) (lf 15906709733) (lf 15906709733)) (node (lf 1153060609606910172) (lf 115461874925636) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 1098992666072973372) (lf 4764852231)) (node (lf 270351) (lf 819734303461523472) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 117653516058676) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590572) (lf 1004418178778546244) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957888523) (lf 3457359) (lf 24740957888523) (lf 24740957888523)) (node (lf 1035927981128999046) (lf 83568521281560) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158293) (lf 1117010363385823296) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 891813890684928012) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 102816619585683) (lf 1080949679992602652) (lf 102816619585683) (lf 102816619585683)) (node (lf 16913244378) (lf 122606687084582) (lf 16913244378) (lf 16913244378)) (node (lf 141303956283577) (lf 11408998442) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1261025489527685128) (lf 14631329882) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723570860061) (lf 1135001672419278892) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 122606955495466) (lf 16040927463) (lf 16040927463)) (node (lf 2056439) (lf 134153975529546) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541666164743) (lf 3457325) (lf 8707908145663846449220) (lf 22541666164743)) (node (lf 1237135) (lf 1134986279256588304) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 6443139124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 1099000918584492112) (lf 7584211047) (lf 7584211047))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 131951596797976) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650887) (lf 14362001492) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867109) (lf 107762072190996) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 878297595049787416) (lf 14161436819) (lf 14161436819)) (node (lf 1387172460931489812) (lf 1134992876326518812) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 12987084341976450695248) (lf 1004410478170505224) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980599003) (lf 11945869362) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 131954482479188) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 11543412780) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 13154902084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8658034801) (lf 101167015624754) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 990899682509815876) (lf 1204359)) (node (lf 15944730714125) (lf 702640712344371216) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 102266258800686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016041) (lf 1004410480989077554) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520453) (lf 3506491) (lf 11342520453) (lf 11342520453)) (node (lf 88521156264080) (lf 1134986279256752144) (lf 88521156264080) (lf 88521156264080)) (node (lf 16174948559) (lf 1116994970222854202) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913489) (lf 115457848393736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 1351139265865949196) (lf 9150359765465805717532) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986896951) (lf 936830091722719252) (lf 7986896951) (lf 7986896951))) (node (node (lf 83572884127876) (lf 1134999473395925027) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 837761893963087912) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 105013293056020) (lf 1892547) (lf 1892547)) (node (lf 114852675792889672658288700) (lf 13153894460) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 1098999267706437724) (lf 13221568645)) (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638077639) (lf 837769590141796404) (lf 15638077639) (lf 15638077639)) (node (lf 16846250155) (lf 122608700391484) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 702645111196188696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605092909203) (lf 688192) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 9395732492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 819740899725983772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555816989) (lf 138546787385428) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122665) (lf 107763280150566) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 92365419872296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413)) (node (lf 1056879) (lf 134153572876356) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1098999263142838332) (lf 10134560903)) (node (lf 188431) (lf 102264245534736) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 138546787123252) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639725) (lf 1004413780866187334) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 162734700568614) (lf 819738701508034584) (lf 162734700568614) (lf 162734700568614)) (node (lf 64327135043605) (lf 136347495694400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1044936278015803404) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 102266796662930) (lf 10469670940) (lf 102266796662930) (lf 102266796662930)) (node (lf 138553297944732) (lf 860264503768612872) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018089) (lf 115460130095146) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893333) (lf 16644595832) (lf 10268893333) (lf 10268893333)) (node (lf 35738221912093) (lf 837764094328520748) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 1004423674591936554) (lf 16040911047) (lf 16040911047)) (node (lf 2023663) (lf 129756331606096) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9739988966106397196292) (lf 3506479) (lf 8117504252211544850506) (lf 9739988966106397196292)) (node (lf 1826959) (lf 119856431841296) (lf 1826959) (lf 1826959)) (node (lf 114912858300559) (lf 119853210615860) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 1062972122370768988) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907278172292) (lf 3277149) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816082665643) (lf 1080947480969510936) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761433) (lf 16643981396) (lf 1761433) (lf 1761433)) (node (lf 68727329169461) (lf 115458653700116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 9298239962830412316700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450596896) (lf 1062972116733624328) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16846250203) (lf 114361155321906) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 119859854442586) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320508) (lf 131952938975276) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282196226605860028456) (lf 13959299135) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 8657969217) (lf 936846584397135922) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 286725) (lf 141304157634800) (lf 9002947954557074407474) (lf 286725)) (node (lf 10537361555) (lf 138551552344160) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1135001672419541036) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 14967079004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 84122371432583) (lf 3326259) (lf 9003002015344788996178) (lf 84122371432583)) (node (lf 4362346525) (lf 927820693713305616) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297806) (lf 100062001102902) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 81372987424776) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3473761) (lf 3154255887) (lf 3154255887)) (node (lf 102816082649227) (lf 6862945485923151052828) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398278219) (lf 138552827412566) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028083) (lf 828760197903564820) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83417800140907063963435012) (lf 1080971123154092056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 774711501327269928) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 1004400582834143244) (lf 843843) (lf 843843)) (node (lf 68727732084845) (lf 134152364916786) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 873778601320824964) (lf 3178765) (lf 945866984770912330) (lf 873778601320824964)) (node (lf 51129505521677) (lf 92368640737296) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736550504854511682) (lf 95663149285422) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795))) (node (node (lf 6198790635083801870468) (lf 3440961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15369347241) (lf 1080943082923098128) (lf 15369347241) (lf 15369347241)) (node (lf 1728595) (lf 131953878499386) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 101164197052424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 129753983303820) (lf 783712102706954268) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410684874907) (lf 981897974907617358) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130791) (lf 8560172037099036901396) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910023) (lf 927848737299611694) (lf 1677910023) (lf 1677910023)) (node (lf 1116994424628641944) (lf 92364614402088) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1876069) (lf 1004417076045676564) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 14764703804) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 1044942872669356092) (lf 13221666949)) (node (lf 720662262378037388) (lf 79171280076816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1908933) (lf 12482723892) (lf 1908933) (lf 1908933)) (node (lf 62129722712109) (lf 127556167467068) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 127005338443943) (lf 774702704428941336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970752647314) (lf 16643981376) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1990771) (lf 120955675049996) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 3449251) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 9150422815860589019164) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555767837) (lf 9298239996915272777818) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554793) (lf 127554489745446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1597504) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 9298275998224501112872) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 1004423674323501094) (lf 1876165) (lf 1876165)) (node (lf 909375) (lf 127556637229126) (lf 909375) (lf 909375)))) (node (node (node (lf 11208417415) (lf 3375401) (lf 8117477227315245695044) (lf 11208417415)) (node (lf 1319055) (lf 927820693310537744) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 16107044916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 1004417079669555274) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3391829) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160359) (lf 83568521379864) (lf 128105521160359) (lf 128105521160359)) (node (lf 47834326425623) (lf 13825114190) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 9002956940865608237068) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 136349911810076) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 12818907144) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 1044936280029069354) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805780629) (lf 963883583041880142) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 94563637657644) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 1507391) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1827007) (lf 134154512400466) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 115461069619260) (lf 155659)) (node (lf 12550627475) (lf 684626312492679184) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 95661807009838) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 15571083368) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268778631) (lf 3359031) (lf 10268778631) (lf 10268778631)) (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 927841584434233398) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 97865662087176) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3162467) (lf 5301723143) (lf 5301723143)) (node (lf 1053944578930204810) (lf 9297915703657241051164) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 67626072694859) (lf 138553095848026) (lf 67626072694859) (lf 67626072694859)) (node (lf 138555110105330) (lf 882806691967041556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 83418980840616371454885892) (lf 107212853379100) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 819747494782468136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1004418175020449804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889492573) (lf 13557497930) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 945870283305795664) (lf 4630585349)) (node (lf 51131384569869) (lf 94567664025616) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503843527) (lf 1116988373153087534) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 122608835559494) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 125355869667460) (lf 9298239956233342550032) (lf 125355869667460) (lf 125355869667460)) (node (lf 63228026216531) (lf 1135009369000935482) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192107241) (lf 990866690986704904) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 3375473) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567594852366) (lf 10469408796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 9298239990318203011150) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 9002956945263654748180) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 131954482479156) (lf 5838659603) (lf 5838659603)) (node (lf 94902964506261946789871642) (lf 11274977320) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 1099000914557960212) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131228) (lf 108864805060676) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 1044943972181000252) (lf 1543577607)) (node (lf 990878240020267148) (lf 100065222246416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1908873) (lf 1135009369000722484) (lf 1908873) (lf 1908873)) (node (lf 110016824881924623630630956) (lf 1004411581708681284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 819750800968704134) (lf 83567179104280) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132995624981) (lf 136347495596096) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 828760197366693900) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 3219847) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 63225878437907) (lf 85767544635420) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492372788973043740) (lf 9298276037806919712880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712130745) (lf 891803990382575654) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 1597524) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860085) (lf 11543150636) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 14966669354) (lf 7047274567) (lf 7047274567)) (node (lf 2105583) (lf 120959835799626) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3244331) (lf 9002956971651933814852) (lf 1122313)) (node (lf 1269903) (lf 79171280175120) (lf 1269903) (lf 1269903)) (node (lf 44535523106831) (lf 113256140750900) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399366828) (lf 1099000918181838922) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637749897) (lf 113259898847256) (lf 15637749897) (lf 15637749897)) (node (lf 14430134471) (lf 131955220676686) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867123) (lf 97866467393556) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 1387141674136125460) (lf 85768350105628) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1827023) (lf 105012487749640) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 8117504234619358806058) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780617) (lf 1135020368882270286) (lf 10805780617) (lf 10805780617)) (node (lf 516155) (lf 1116987273641459756) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 1564732) (lf 66527500754985) (lf 66527500754985)) (node (lf 8658067569) (lf 129757942218856) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 134152767569980) (lf 1204357)) (node (lf 14698373275) (lf 6862891436130552741904) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139394) (lf 1135002771930906670) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712081641) (lf 16376127604) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731907717) (lf 3359035) (lf 9731907717) (lf 9731907717)) (node (lf 10805813401) (lf 79171280338960) (lf 10805813401) (lf 10805813401)) (node (lf 1513262256791076880) (lf 102260219052090) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1974385) (lf 108860778528776) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 59927477723179) (lf 94568469331996) (lf 59927477723179) (lf 59927477723179)) (node (lf 104576584825608357357895706) (lf 136355548954736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147507) (lf 1044936278552674324) (lf 8121147507) (lf 8121147507))) (node (node (lf 702645114753925252) (lf 13087604776) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 92364614303784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 12819005460) (lf 1876163) (lf 1876163)) (node (lf 68726792364093) (lf 15570763880) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 1044950574619754578) (lf 9463472261)) (node (lf 85837127663781805736280076) (lf 9150359758868735950864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 136351119769646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 122609640865874) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3260741) (lf 2885902347) (lf 2885902347)) (node (lf 30239724216359) (lf 702645109048705048) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 9298239979323086733370) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057856721) (lf 93467883945996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389081661512728588) (lf 3506545) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810525) (lf 1117012562409111636) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 93469628776486) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 963877534855512118) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 138549740404776) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 1004400584578973734) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054703836) (lf 120959433146436) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 990907372917112892) (lf 4764917767)) (node (lf 778273) (lf 9150404794865009737744) (lf 778273) (lf 778273)) (node (lf 58829979607051) (lf 119852807749684) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314358828) (lf 1004423676336767044) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559941) (lf 3490127) (lf 15944059559941) (lf 15944059559941)) (node (lf 1035927981531652230) (lf 83569326587928) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045637) (lf 1135024762163740736) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 909828289194442764) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 1116978477548437532) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832844956) (lf 122608834625599) (lf 14832844956) (lf 14832844956)) (node (lf 16712114409) (lf 107763548586026) (lf 16712114409) (lf 16712114409))) (node (node (lf 1261025489527668744) (lf 786467) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738221977645) (lf 100067101294636) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577798375) (lf 1004410480452206634) (lf 16577798375) (lf 16577798375)) (node (lf 2056431) (lf 115462680232016) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271621) (lf 3359023) (lf 9003056050843736145988) (lf 13745036271621)) (node (lf 1564823) (lf 113259361976336) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929432590) (lf 131948912214068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 1004423677276291154) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3391835) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32438747488267) (lf 138548666662936) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430036119) (lf 14630469716) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867093) (lf 108861583835156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 963856088607408156) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600452128) (lf 1004411577682149384) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980598971) (lf 107764085456946) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 117660831187030) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 117659287601196) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 14966882372) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 8658034785) (lf 936849889508851762) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1098986073566904388) (lf 1597575)) (node (lf 33537051025429) (lf 8043483056850111528976) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940565910645915652) (lf 837765193840148526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 1004411580500721714) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 92919001391241) (lf 3178813) (lf 92919001391241) (lf 92919001391241)) (node (lf 319523) (lf 9150548910053085855760) (lf 319523) (lf 319523)) (node (lf 14027448465) (lf 1135009369000771642) (lf 14027448465) (lf 14027448465)) (node (lf 70926084186217) (lf 120955406614536) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 11611234445) (lf 9297933718055750565916) (lf 11611234445) (lf 11611234445)) (node (lf 138003542139083) (lf 981897974504915022) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986798679) (lf 990873288056471572) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 94562295316515) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614182553) (lf 102265856147496) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990891) (lf 122605479100436) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672121417788) (lf 13288128572) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 1062977067757174888) (lf 10000375941)) (node (lf 88521223348365) (lf 79169132593168) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027382921) (lf 100059853537332) (lf 14027382921) (lf 14027382921)) (node (lf 15772246187) (lf 122608834625596) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3211591) (lf 10403029131) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 8855139800492854706200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361344659) (lf 14362001472) (lf 133605361344659) (lf 133605361344659)) (node (lf 1085498367919587536) (lf 107761535320076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697059469) (lf 3309941) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 837755296893321244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718605909) (lf 1117024657037197396) (lf 68725718605909) (lf 68725718605909)) (node (lf 1693423836756623476) (lf 108862791794726) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12282159239) (lf 13087752250) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 1116985074618368040) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 1004411579695415334) (lf 15906676933) (lf 15906676933)) (node (lf 1056863) (lf 111063962566726) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 1062977062656868412) (lf 11208302727)) (node (lf 778263) (lf 837748701165731856) (lf 778263) (lf 778263)) (node (lf 1053962173398212802) (lf 13825065012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 1004418178912763974) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 3162451) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416524455) (lf 837753097870065688) (lf 12416524455) (lf 12416524455)) (node (lf 12544308438262509879316) (lf 138546787385408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 1098979473544347660) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (node (lf 133053390700723) (lf 117658213859356) (lf 133053390700723) (lf 133053390700723)) (node (lf 16913244316) (lf 1004379691844468744) (lf 16913244316) (lf 16913244316)) (node (lf 17249018041) (lf 120957688315946) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 16912449571) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 837764095133827116) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 1062972119015325738) (lf 16040911015) (lf 16040911015)) (node (lf 2023647) (lf 134154378182736) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061023700435124228) (lf 3522863) (lf 8117513259410799607882) (lf 9740061023700435124228)) (node (lf 8191210140627507527822) (lf 9664462864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967695) (lf 131948912312372) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 1099000919389798492) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907479523460) (lf 3318163) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96218878664843) (lf 1134990677303263256) (lf 96218878664843) (lf 96218878664843)) (node (lf 16711868569) (lf 16912449620) (lf 16711868569) (lf 16711868569)) (node (lf 112434676557187077582389332) (lf 120956211920916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190542357) (lf 927848735823216664) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503480342) (lf 9298275991627431346204) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843877) (lf 1099000913752653832) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 115460666966066) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 136350985551916) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 13960208464) (lf 136905372803303) (lf 136905372803303)) (node (lf 8657838145) (lf 990889780730888242) (lf 8657838145) (lf 8657838145)))))))
set_option maxRecDepth 524288 in
private def p35481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41aa8d4c5db05a124be3558877925e21da8d3c10706610efe1fa83bea34b0fd43bb83bea347082c12651a18c7e0334187519f8fda1be43ce519d853203c40a6434187f20d028cdc5c505653ade75b8ebd062e3b2a8ccc29f00a20b028cbc5ad0bf1465619e91938d221a342d24419880a10628c8c2a1015e0bea8bfc31922fd463e2d6841ca31b0b7c1c982d6a3173a440978ebaa31301140cb51879e7a0b6c7dc50d7881218b486b9180a30b00cc20f518387ea1b6c36f83baa3030a8405d82fa883f16c420f517f8b6218a420282a1015e00cc17d886b083d22e647f88b8a2fb171c02482b0a2f71714386483f91fe20fa8bcc041055545de02082b2a2eb101411590f1223245ce45d884191422102857c049055d21be2c985950f0521862f290ae906f061411a41f7892a0a4c3fd85630cf20fcc08383ab1202241c4ae893510aa21dc4ad8837126645c4198813702721aa435582f30ba20144057802b0c5216a417d887110de23fc4a0881512262184008858f057e06b438e82610f9207dc3b283bea2e319e41f98107065d10063f883ed052a0f7c20043ff8fe60ffa8b7c5630ff612542bd47b981e203ac3dc8063004d45b620285b1083545ae0579108a2d316bc3c98654a2cf44f440087e8a2cb103c2b7856d086d458e05d82f891032534440415197f6192c68a414b82a2099c0a55161808a0ac28afc119029145760ba84c886fb0fc41be515b805e106c03e9159903e22ca771c02f00563b8a8abc5bb055d44961f69124a2ab00bc20d5153881e01940918436a2a30e04857514f804e42dc1ac8392a29b0104157514b818611828a4c20d041211828a3c56d0cde009c103827e94ef12542478a76a28b228c8a1c95d10ed45062b1857b0466240c426c955109944fe355892f11a544f63b987710b4903fe08b814e81f703ec00a80fea277030c23151398c76117c3bc85a4a26f16dc3ac861ea26b1dd42a987b4a26719e435551318cf20adc19844878ade048c243512f81861192896c5530f6d44ae2b18295224a15ec894c8ab1213242c484512787e2449614a8402a2471dbc10283b2a2430fd43bf911f8d061fa288ec56b07ea1e043f4511b8dd205d41b042518db216943938710849f093c1318250a20b163c8828654a2330dac26e8157031d445e2e980590855207e4a7881ea22b1a24360511384361572888c5050f0a1572887c7770fd1443640187aea2171e4432a5109805604bc06f51078b1e4416490894d121d440e3138650a20318a418c8650a1ff1e4c32950fd883643ee32a90f9916a24964a08924a1eb1e4c381486ba1ea21aa409c813127a1c0a87bc73503860e4a464c8c921eb253445850f383c6076413f50f18b6600d426e841ea1df1ad435787e8a1db13540ac818ea1d30a24130857910aa2574480483d925a20f23a8c7470ea21fa2873c8491216252286cc6870d81434e3448340a18f1dd429841a18b760ab20cdc1a1002e066a3aec0c101e91d363a6875d0fd1233e20888cea127176c17386c5870e195e03382d48ca7195c2c086528d7f1afc3e786c49edb189c32a48cf8c7e033423148bf8efe0eea436c5a50d2a1b6c3f4486582ce059413f407985be0aaa003c12b000e436403c8865064a11147ee4865805222f203cc02f005201e47dd885f8b820aca42ed0e710b901e61928fba800f041c09580790212049c080800721b1121e3498486902f0fe419f480f8ade1a4c24547b9847208fc075827f02ca203a3dbc7b70f961ee2407c0f7004e08e411f9092800f001c870802f005a3bd4017802910ca0c4c18f8df51bee3d5c467886d101e217c45f90e921be3cf440b8faf047208fc075840f00d609fc0b2802690cb00a415985a9005e17147b6481b8ade121a003d0e1005e3ee47d990c7000e434a004c81b10c9001e00480070002174c15e842921c7218c462c8ff11893db601480f90182030c7b68f9d21c63d5a86ad0d510d524be4ae892ea1d7253446448bd8b8e0aca405c80b117943a600380010ba20af2873c94d1231433620690cca1cb253443550cba1b6232a467c007000618a417c4817805e00a4003800321960c4c192831f1f763d5c31482f910e2205c46780f70012000c06184591f61438e004800700060c5c17c886b10e2202c40b8921119e195422c879320d13db631486271ed9436686c90e18b8e1034014842091c7204c47150df8012000486ec5cf0851246e407891aa18f00bc86380291f723cf417182b0a1b7203c45f50d9805e00ac75f50d788b2432443850d5929a2482869c43d1f5d434632a86510fde1aaa867c94f10bd43362e1842086770fe419d50cb805203fa864c817119d431e2dd85c71f7143164a6885ca187220c860c94110dd42fe2e885f8a17b05ac0cf50bb920e42e649a88368cdf06f40e080268cd719bc2c9866aa16f06fc0dd8026a16b06dc0da8026a1671dd41068530a163041c09c50af80d60b524a8c89712ba2542856c3ed08011c560b483608113022404a80268e1f1c542ca870ea1570f2c64b50a982d2429e36f8360a14b0994136824ca14708241068464a1431f4c3e8823b048209fa7fbd00d1fee0da4819509f84ce09bc126509d89ae132c81c509b9f561a847d450999f0a1a847c150978fa61f4484ac0632127019c13f509180861082847c03f033d423618d83171d6d) (ReplayFast.packedGroup 6 0x134477a515b89461afa8aac6890679453e0ba86e906c54506009801d033d44e642281d4a25703440a541f787ea07da3dcc03f0f71449e1fc920290e70a84439511f8826473a88cd18d05a5442e1fb914ea1d3158c87450fd880a43f286ec71923d9435e1fc9194a1630a248a04967880a456a2bcc7f70af125962d7910a92c70fb4895496187ea4872102c5650409257e017918e92bb1dcc88f495b8176435a210c411084125561f991a692a70fe48dd43ff87da0ffa20fc405083d253e2029154929b00d48ba49478c5a458a4a0c31922d524d620390dc92171ffc89348ff882244e247cc0352231100e1f68402865f0fcc19742fb85420bea17cc2a105f122be14890b08af7158c2bd4427880e109a215c40708550dfe1f8837e857f0a7c15f42bd853e0af2160c29f05810cc61f98330865b0fcc1964459881211621bdc3f106f50de61f8837887630fbc1d8435385460d4a1fec3ed07f90fee1f683fa8837101420d4417880a105a25ac40b096910a620384288967102c25944b9881612e228bc5650a2d11d62b4847490ab22bc42a48ad915e22b244ac8af112921fe457887e909722bc425426192160982428c90b10a1235e48588d69143242c47c4839921620e2424c90b109106ce45081b2802322840084831914220c2412c8a11049221e4508886902b23fc40a482f91fe20ba472c8ff11c924ce49a893291ab24d446a487b926a21ea43ac93510e923a64a388e89117251c44548ef928e23ba49ec95512a523de4aa88f691cf2554473489992aa2262444c955111124464ae89109033257440c48f592ba23d2475c95d11d5234e4ae88d2912f257444b488f92ba223a496c92d127923f649688fc91bb250446e48cd92822332415c94110551a064a7868091b7253c46d485b929a216a404c94d1011237e4a688de8f93258c3e4492b92ce1f2248bc95f0f9124564b287c8922725843e4491192b61f22340c92b0d01163e489858e921f24442c7485b921e163a42cc9170b1d215e48a858e84c32164130485590b60982421c85704c1206642a82608367210c0d940119032004240ac815002120464088010901b2034008480990120042920c04724750ebe1f783ae87670fbc1d943b587de0ed228ac5650a2913a62b384e889d7159c27544ed8ace13b223cc56908f111de2b4847688b7102422d44b7881612da91fc5630af115d62b185748aef158c2bb5207881a481a8fdc29523f547be17191eea3d30fd48f450c78ad6431a8e8c2e123a142462069090a39710348e551b387ea46ca8e4c413239145462f29150a2df0a4c8b751258ffe44928c0c62d230145262089148a29710448a5515d8dd24572897c411225d43c620290f0a2470fbc891513b882244ea88bc407222d434e1fc90d2917f0fd445f50b38aa642ca03cc04500f10cf61fc833c86870fe41a1448b8ade122a91ec411212114b62b5852ca477103421044678822119a230c41108c1117e208845e890b15bc24244838ade120a244c56f09110e461fb8390872b0fdc1ca439787ee0e5a260c41309810f061fa83c087770fd41dd43b987ea0ee2264c4130991130e20984c289f315b427c438f87ee0e3a1c9c3f7072510de207843688c71044231446588221192263c413098d14d62b585348a6315ac298452f8ad614ba299c56b0a65428e20890a2a403103c90051d58b8247528dfc413237d48e62e29160a1ef0fdc87b5237808e433291ac5b70e1948ce34486c2a463053c03182d2a45f0744916c905108b251c422433f859e0b542ef833ea45700d420e5229831e489e8b9841ca44b16dc30f859b0e19488e44988f1921623c2448c94711214886031827ea43f1a2435e521d85fa0ee290dc07b1d21486614d814ea42f082c1235215859e0b4400985910561484e3809211883a483e45c893ea41b055c0c6520b80c647fc16952098bc6176c3b152078b7e1082902c6590cbe1692901c7e9067209fa900c06b0bca10da8ffc11f0236009a20ec405083947f62ce801f05a547ee2b187ff0af147e677f8fa704523b1a8fbc7750aa61eca262c413098947d61ee91f38a8e46da8f8c3f9022e434a8f7c5db22ae004c16a506d89aa41b28f6c7f70ace081425488f511ee25744aa890111da15e412984ea90a722bc42951b7852a46da102c2050ede12a428a51eb853607d28f4c777077515f62b1857ca3cf1a1434185a4a3cb24144a2c9471289478e2b182890a8e15e28f0c5db0c3d42be2e390aea0e722044584be19e6641cc2699086831b101401a818d22e61072262c6e909892c765f08b57168e0f1458e51df841203ac12351dd9006198c3d851db9b5e39ec2698e5aa3b33ef478284d31fcd13160ba84c4a3af151c68951b78ac61ffc2bc912921592f868db8bef078e2f828eac041064a0aba1dec3f50779474e131826d03e9474601d805f014d473e27e84c090e718a4057858f05f2245c4508872a39b09ac13c81f4a397012421051c982d6131a8e3c019003e029a8e2c01d014d470e2b68502a383017c16a51bf8ad615b426051bd8bc6177c3f451bb85fa0eea1a8c2a306a146e614b81f4a36f0f441ee8c9ca36b104c0b584c4a3671ddc1de51b1998e2d9c1e38ca8a35f18a415083172209447e401911ea35b104c26251ab8b9e014c2fc808120d72474411c8ff10454196832906908d6)) (q (ReplayFast.packedGroup 6 0x4d7601391ff26b94efe40b834106020b1c2d253bd82224bf29ddc7cd0fba1af29dcc719035613b29bac53b0ece1fc414492e707ce4dd29bdc29302124dec2be53b780a200bc040915908314ed610b87810a614dde3f89376a767044c08a8026a763024c0438026a4fb49f420153af8ed20eca84bc7cf212e0d0298ec29309224c721bfc72303620dfa9d6c1ab0e3213aa9d5c89111354ea644c8916846f0f5411b53a78afa4e8c44a890ca74b030407e53a383521c6c1bf415182a23442931c5f324c54e860e184f8a73f0a3c0ea539d8e321cfa9cdc1a926954e66103824682df05cc0b7827ea6db09348d18209061d4d2e3fb92d1851e4b42998c013003603f2992c3db07fd4b4e1fa820b04fd49ee0908687264934b610583be9a5306c439192d3114d0ba693d8d1305d22ab62478cf085d30ba468b4a8f951e352455684911a592a3e5478495092634a2547caa9091e2a3a96ec6930246122295cd20f0dfd4a7e0d8936ca5374d2c20d527b85d212349c98299257130de31a830c85d31234401929f26620a64401848d05d24b7494d865927324c246548d1319e230dc6638bff052a19fc08882f5078a49ec8a2832ea7330c3406280c102994e5e14a927aa663200c2468d131506124494f8cf0a5bb1234998848d25ba4e4e9c98a82a72b082c8d953939a26125468b53918dbe1c429c7c29122e21ff49c6d1431146100a980c285092a1fec2a39300a71742ec09b489383621c8c130889306f94b3614992cd027149262b181ab249215f29bed37d04220d729c4c5bd0e194e1e02882bea6df1a4c9b7538584ea0e5a9bed11b26fa0d7a9c1c43b09154e06689854916cd4dfe3ea872f0e6a46d4298537d8dce14c29bdc47511ab23544835123868e448a9bcc16906b94dde91f9375a4b21e729b9d1ff06814dc620984110a5d4dbe0918340a6db1c8c1be536b803a065a9b4c6fd030a3cca46cc85511b14d9e108827ea6cb1f2c3e7853304de206a429c7cd0f9e4d6211bc1fd0ed2214c11b5363908a210a9b0c1ed03354d7e2d6841aa48701442e89242a6bb0bfc40b535b9236243a9abc2c3067a0cec3ee9356a6b30b0c1a0935784ea0e529aac20107654346413882f10b6249c33a90d10b9a244292ec12324b94d4e06f9351906222ea9a7c2fb00a24d3640a8870a69717e49a4c91b11654d1e03782b50bd20bc29a2c7db0f694b169628402a687010c90352fb87ea4bea9a0c039248a009a99fd245014d4cf692c923ea67709bc0a75339908a229c20153378cc61b0299ac27b103549d614a9274a667044c0a653318cc64a62997c5930b3e1c42996c5c505594cae15582ad002a164c186531186064c42994c03b10bd4c9e4778904a64b10c42445323852e0932990c07b02714c7e42888aaa63b042409b531b9006198c88a531982f2091a98bc7d712b14c5647589010af94c4e166931186aa009a987c2070412022296fc1fd25bd4c361038209004d4b7e1ea92dea61706a40ea483583aa20d409c530984164692983c5c30e214bd633c81071202241c8a190b9126645c497a8136a60b1f343ea87b4a60720c44945301a5c645ba97fc72d0fd14bf633f8474a5f71dec1de92f98dc61fa297bc67f065d4bd618c86a8a5e7011415952f18066038a977c63d06214bb63bf83bea5d7186c90f52e9820e04da973c5490fe215ea972c2fd0f961f3c1df826f12b14b8e4838933217224048a181070cf244cc4aa82db02714b863eb83bea5bf1da41da42e98d12045c36182e9029d4b76078929ca5b71e7c96cc93d11494b5e0ca8193004d0ba617490d2a5ab235c48a52d391de13b2968c57d245a0752967c33b06821a341874835908a20d2966d0bb0af920ce8b8914310654b2e04f829b25624b2613a81f4a58f0c043204095812a03bc0a552c5a4ca0752961d0b707294b060888476a57f1e0429a52bd8d124aee30d86c2a573028c94b52b78cc2169295ac0ef01d2009a959c723036213b2958c09f255f0a6c0a352ad83720e4a939c67724e54aae2ca8360a55300fc07b52a7a15a49f409b52a38ef64a8a952c115029d4a8e107835b07814a8608b895985fa205a429c79f10a6256294fc61b23194a76051814aa537123494cc61b0d7d4a5e08c814e909f08dc4278136a52b06e41ca529381424862948c05f05a54a3e2ed82d2a51b06ac0ea528b8b820ab2944c20d0a654a1e33b8474a50b09bc0a4451783fe150c3b3851691f7110c0a7484ba4ce1aa23dec2170f0214ca356c84b11f51a9e35687bd0d4d49fe143927ea50749ec940c8ab121215f293fc7fd215949f641c88aa90eb045c40b431da15a0c7443a88a8a4f71ffc856527980760ac293bc90910f949d63ff90ad225215ea939c10908e949c649986aaa4df030c07e526d8eea14ca49cc8ad127149ae40488b0a4d300ec9255267a4c215f2932c849115514562548514a4c719dc3555261921224da92fc689102d49763498816a4b719fc198484fa172213a92cc93d1205495e8b79255a17604e2929c1ab22714946455890923f5493e45c8856a49b0114925c5bb0561492640c8900a48f10dc228524580b6017413f5243902a215a90ec5b50c3d480e1308914a3db1a1c24451cf8036029a8ddc5b32425469e2da91e0a32b1a1c35d518f821204e28c6c6870d8545d601d82aaa2d71fc42a4923ea2c7) (q (ReplayFast.packedGroup 6 0x1aa2728d4cd01a239a47358e5109962db613582730ad633dc67c853d049a2d7250fd4cd01a209f413582730ad636ac6d282491b52141ca938b6d099636849ee8d61088a369c0a4812f143d549e6d28dab299a36a428387d9295215aca92c5471a11548e2839466aa4317248b28e60aa3f1b7ca8ec16906c5546e1759278aa331714a8bc03b056554569fd9351083d544e2b5856f229554462b5856f19d5543e4a2891288db0a3c42a846ca9bb537403f457184522cca236c46d0ae224aaa86c0590ba610a2021c043240e5412a85c4c3237e00742cd9164951315b42b5856f151212a45455509a3ca1d0a421c8ef1085541e0309164aa0b1f643e8856b0f621552409c813116d510e2c89442aa0704bc2358a8aaa031eb4a7b54ff8b7e4902a7ec26b04e615aca6554fb8fb252a24b2c31912c913262b6856b0ade118422f80210b3e1322a7cc32729c553de2b58554a9eb15ac2b780cd0c7e119aa79c6df06c5537e01881590816134ca6f9184a9e30564a77d227031153b62b5856f08c2117c00a859324752bd62478af4821f042c0878808a5b325143a1479ba5b21e6aa75c5c522ed53a62b6856b298d539e1cb83a4808f011c0ce54e58fb21f443da52f782224bdaa71c04523355386a6c857aa9bf45cc0c454dd90562082938c7fd0cee0a4424992710805536e3fd849522de536693086aaa7531dbc9d49122a4e349c445454d782d61322a6ac5c122c1534e2b6856b299153460b49188a99f13742698d911b1e533636e91bea997091c2ab54c982d6130aa3ac6cf02ae107445888bb116e22044209474a98f104c8ae54c58b8249e2a61c5c125e553062b5856f297f18cc22f54bd8f02085c1df54578b62515aa5dc49d091152e62b185450dee15e48f2873ea21f200c88754b7882e52d69a485f6a96705bc8d6528584c64a12a58c059057951560589454885712d4006842aa95f441ca4654a9894e14dca5454ad86da08a487654ab8eea14b2a54c52d294f141c67b54a58c6a19a2a51c63308c5528622286bea93f18fc232549d825e0392a4dc0b101bd52660568808a92f07c40f0827ea92b1554106855ea92715542af9491841a14d2a47c627291b1a84328445981621162889c785222524d62e78053085111663138458918712dc4618934a91718a418c9190a9130e0416a54878eee1ec2a42c5d1270d520e867880ca9030e041b053a18e6a4e82a3fc30304260ee2a3ec03f28f7067ca3cc02101f951de28c91c8a8eb24b4a39c35311f251c61ea8702a8df1fe485690f50e7d51b648889430e8551ae01080f8a8d322dc20e546782c61b5c25b54658b7a1c4aa31c0a9062151860078352a8bf18a432a541d8eb61c42a03c75b0e1d43d6456894a910f0d4c4438858913f0d4c440889e9c8f16c401a90fc9c531fe46e9c73f1b07252c45684029adf1fe4201470d8b261c32004c009117520ee404883a927f517c70b94631b2e0fd41fb835d06be167c1fc802106221b1c0a993db1b06517ca3094071bea380426e84050c8636cc14f87db0fa61ec449f8e291ba60bac17686291ade391c4af85d1249d24fe26e803507ea0db43c990f5189e317449f83c72839517e1fa83f728bd360e6c18e12a7d70c7c9f54d83a7fe360aa31c3f507ee4de2a30d4610b6637d2a30c3f507ee385ca2fc6df06bd51763148650a8b7006c07c5459802e008407b5457883a43e432850f589aa1b3487a46ad8d5a07524b2c62912c95156283845aa8a7173c35085f6a80301fc6c5d06b0bed35ce1d694009abb3574017802b1b1535766b980331ab9432e2e785f690e3432c22c482f90e220bc9fd54518dba46b2a27c3f707f20b8c8d4544da2b2107290ac02f083a456403f4db39b66485416f8de8a42b0fdc1fc9214a897071c0c65449918a215a435c86b0835511e1fb83f900260a9416754459176106aa21c5990cd951064488842a87f1664333543d82c62022a1dc5bd0e16167c33350e7a1ce0742a1cc5bd0f5a1c2a906c4dd241950de02980808e1b167c38653e9838e4fa2a1ad35127f550ce0099431803a06729e9c3f727a550be00e82d6a85b02bc06f542b9162106aa14c8b90835509e2aa851909f150960e387390a05508e31f80cd062150862e391caa6b74d6c2fc541f8c52216aa0ec83f031d506e3168458a8330b7c8b048e1896a17e448d88e091c7188489d48c391c6230aa0bc3f707f250562f2806b05ad504e319912ea823006c07b45b98b724902a07c0b12211503605880e2a817170c848484990920742a04c6dd0e15501e1fa83f7280b05d43748364a80718cc33354018006001417d90c306a54fae1fa83f927d54ffe2e0832522ed4ff61e38c4ea7f702bc07153f98b6243f29fbc3f703da4fd63ad83a4a7e716dc38853f1848a423a9f7c7ad0e1d4fb6911837e96572cb459583c916714fae0608308a7d31ce41d253e78b9e4f96029842aa7c713bc8da53e18dae058c25a53df82d606729eec5c300794f6e1fa83f706be0d749ecc59527af005c15853d3a7a60e8a01ec03d24754f5636e91c8a7a71f4c1fb87e10ec607b41d053d180764f3e2e282b0a79b0fdc1fc93cb80be0b3a8f6c6790d51128625091eca7930fbc3b48910a78f223c45153c58ffa4a9e14892a6897b12f427c53c3900a186435e52f98dce4be29e0c71b068e0dea3cfc7690f3d) (ReplayFast.packedGroup 6 0x1344a7c8e808ae70a842b9831325e511be2b6856f0ba2173c23745738816439442d91910dae1b341d58e252a3e3a02273c62921ca216ca4586d70d9a0eac70e951f1cb500f601e90e1006637da01ec4e71c2a366401e8313298500f66cc94ff007a37dca698e0f0b5615ca2c6c46b2a1915ce6fd8e0301621b34268841d1be222c445d88b721ca20c449680e329860c846e79181079a51c2287c41d26a2038a01ec4e7007a3854a808e1889cf366401e8e0f09ce16a46fd8e1929c60114189857309d2106c6fb44e7807a139c2878dfa8ae7171c91d450f8c4e143c418892922d237c2287c0b10ad6038c286c21b0aad13a631380b1096715ac45d88b5106212ca273c31b1be112ce49280e322261952258c039238a067223cc5d100a20b6c15e446f9cc648046e444258e3624420aec635061d015e14a87ff24a2100a02ac2470ab100f6707842500aa36ac6d2803d1b5e36ac6d080d104d609cc12480571b5e36ac6d084d70ad633da02bc42b09ae16ac019841d116e24b4458880b0812354c2b685610ad6141c2868da9082645746cd82a30d9e057439d873d10b618ac22a891511e211bc27484eb00ae10a2237c56d0ade349429e8b6a885715b42b785d10b9e364c9008da282bb1b3c37f87951b3d00f6707803d1b52141c2228da701a209f4135856b0ade10e42248da31ac20524a81403d881a02c4204856d0ad645746cd91bf09860a8c2cd859502a6007401e9165088a35846d18da7005611ac029880d21b624d202ac42501a209f4135856b0ade381c02a94d302ba111421c8449029210ac7388e5f1af611ac0978a87151a14e4545442b884a381c02a815d088a10ac2668e7501a209f41358439089239940a48d7f08d604bc544442b884a381c02a94fb02bb05742158e3108db07b48e1442b9cde534c73484cd1ab2034413e87d10ada09ac2b087df0ad615bc3b1844503da399c21c84491cba35e40a4812f150e284454b8a95152611bc0d5876d0a161394236415da9a639a473786cd1c1e16ac266840b044e1f643e884451396215c462882302ba16fc3d78e6d0f2233fa0aece671ab2034413e856d04d615842b5803d087235e40a48e5d005604bc5498053126a139c272846f00fa2a5c54a850b0a1211b202ace07084a383c3ec87d129a637dc20285ad006601540ae8e691cde132c366841d1162089c42d82a11bb2143c3d78e6d0f22277a113c56d0ade17442e78dc1240239720aece0f0b5a534c701803309965154464841c80ab0154a698e0280ab162c2c18e07084a37dc0198e0f0b5a15b42b0856f0996107445888bb11be20c44248d591cde01546bc842b28ce12cc25b800f001a05740b095110cf611e46e092010962089c2b9812901be0c4c03c8e308ae7236423a42278066089c09680dc8963123422844799162431401982db290a0af45b68111112510ae6ac80330b5a132c20e88b3123622c4862880b0b0615b42b0856f0eda142c21589351cba48046e0805105b6521415e93b70bf248542fb871b0cf206a439e8129025a480a215cd590996158467c867b0a161db401985ad0996107445b892d117620c445888df1016162c29d86ff0e761cf448889151202235c2b984790962139c215457384aa042c57c857c8963235c130857308e9015621288491cde35647038df70066383c2d684cb083a22dc49688b111be202c2c6858b0b0610142b08ceb0eda142c2218e5d00aa19ec21584b109ca139c0878cf90a761bfc39e8915089a09842b98e668857162c2c1842a95f300cc29e8af880ab110c72e81eb00de35642b0856f084e10a42738055089a399c6768aef0ae64d8c0e74ceb806616b4265841d117620c445888df0ad615bc25b800f02a633ac0f580390ad6113473381971a12086c57cc49101b9212621286270c5a2124740850f1bc122362488109259921267038df70996162c0198e0f0b5a107445888df0a0e12cc25b81af2a4622dc47e892d0ad6341c90986ff0f2a342c57c8d3506de0a3c424888c9ab701ec06e4d0b8a0234da683c62d0c4e341c0f68e390a1e3742683c58b0a0e12dc0a9856b2312086c2a786f918c533a62b6856f0ba2173c6de92011c9d2db6113812d29ba037250fc56d0ade372c9008e6493a315b42b594d68f33049c34b84a48a1f170419092f2895b15b42b785d10b9e371c9008e60884b383c50f92371ca22db472b80331c1e16b4a668e77016210242b6856b0ade12b467a8cf719ce272c20e84af09621154458880910b6012c2129520895b549c0198e0f0b5a533473b80b10fc61f442b687991cfa33a428784a9095a34044e88d070d7a340a683c6271ab610242b0856f0d2e1a843fd8e730aea12944808907024e24cc868949a99d3189c2d6845b21d650aa3ccd4cd1cee549ca5486ed01a209ac139856b0c8633a43cc8d0f18c6093472283e716c11e662b6826b04e6143c2548d011a0e1fc43cc89571212478c1268b5e99d3533473b827d04d615ac2b7866319d212a46848ceb2a52342a674c27d0ada09ac2b78d0119d2340ca94c48f1ce611340a384a4a95315b42b58bf909522fda5b6ce51016252a42d6803316da106c45d88312a4a038ca93c31329c554962b585412a492db60688b6ca953533406887d904d609cc2b58e550a0e52a46848547049a2d82a22c03301c620c4a224e6ba4c2)))) (q (q (ReplayFast.packedGroup 6 0x133c26a8dbd1cb6395c2e28e2d0eb60b7c2c4870f0562166c36f87ad1c7a004c02082d31c3a0d9c6c68247243e31a41148b050be62cda2c4c5c52839161e8e58595237e170c2c385bf2a09161e2c38e7f09aa39da2c3c4db099e39ea2c2c2470f621562289c7d10ada1f7c8e687630a0514462b6856b2a1512b639c91c288df15b42b78df9240236d2215c169033d089e1c083a28217134c20e404f8bd217242e885cf009e2744a8387e70ba2173c02789d1021636fc05a8a89143d02d617093d0809f17a43f385cf0ba210ac50f896519d200bc0858c6d0b9a15fc2c285610ad613741b5841d116222ec45b88df1082209449685ed29d22a3405a8159096a062425b821b03fe013c2f786ff0f0a150c2ad84ac816b17442e7842b143e042c1b585ed29d22a344b28ce9005e15fc26e841d1162237c2c2817b096e072c2e785d112ca33a42158a1f02160db426e817b016a31b40e485610b9a1614017857f083a22c446f836b0bda53a454684b509da23cc42a88ef1166246c2e585870b12080c28885131012089c48994c100ea1cf4237869f0bf917b62b6856f16d502d6017857f083a22c42c38589009a202405980b5044e53d46ea442b8b9e174457c846d08561d6c4b28ce9005e31b42e6857f0b0a160c2b68561299a1c3c2818a8d0f0a071c2698159083a22c445d88b511be21044128925096a12dc0c481ff009e0b642f685ef1a7e171415683130cc6193c237404f810a0204142804f009a210c27649658b9e174454589649a0f170c8e54a8b951610e408585cf0ba2341c50f875b0b861c4436f8e1f06ce38fa683c10b0b9e2a261b68e3e8f131d6c281410b8b9e042c67484391bf10dee16f917c8217173c2e88a8b021613742698a1f299a2a32085ca8b006a173c2e88af918da17342bf85850b0e16242e4856d0ac215bc1bd8a1f0eb6107445888bb11be21043c4920122ca110c02589d11a0e36dca748a8d02b212dc25a818d031e20240ff81ab09da072c544810b10851e2654580350afe2be42e785d106f6287c3ad841d116222042c285c91b7e1e246838e1f0dbe0d8400e82df05a9341e2b68157031a2e3e0e385028f130ddc1c08e1f02ae0d421bdca8b006a173c2e88af90b9a172c2bf858524261cf42f78db5006a107445b892d0e06484c636856d0ac215bc90082df0f12244c4488ceb1c3e0dec1c08b8e99d700d420e88b11102055c1a893a303191e262b7856d24021e2471f4c6d8ada15bc6ab92011aa92db645a89250c992dae70f92011b6d2be62e885cf12c92a362b6856f1b8a480472f4a8b8bd21f9a544c56f18d9277e17091c093a315b42b78d772402358a06dc17901b525962b6856f1c5e48046dc48f18b3e165433648d981820c32236c75b08d9212626594a690470e041af47e79b32036e06d87e7048a15ac2ab47e7807a36123ccc62710b519ee0f591c287570a842d4941e81b71f643e880db0f6a036c1d58e151c0e1e5c6f844b382d24aac97943ab9b32036c01e8e0f09660eaa273c1d10993499485644b3862615ac2b78d851c2a381c18f85a91be2373c259914b1bf512ce3148f6d0176248487290eb2302116c1d685071bca53a470143aba5e6164c2ca89d11c0e15ac2b7845f0ad637ec1d58e0281b700f406d43ab8a0e343a06dd3ff1b0900f601e94c11b32383c264803d29da0eaca6994f501b6139c33d84b31bb519eea7a86cd0fce12cc6f044e7a9a61f641398e550d9a1b5c72d8e1d077e547a06dd4d30b5253d42b5856f0cf6375c6748e55054202bc18c86290816139ca5788271242394c22685550aae35d43c2821b0056193c3cc80da8cf753d4259867b0e72470c0f68dd08fcf0344a7c44b3806616a420d8629063202bc01984b28cf716a4068867b29f237823c7d349232d19eea698ddb080a13448c288b7125a1bfc3c98dd4875753b470785a929ea19ec1d58ddd1bae1014a698ddb0996461445b88b3125a246c3c786cd0f151e3ea7a8e0f1bc21f9c91c82d9232d1e2e3c886fe8e2f4d2420d43aba9da37dc70794ed29a61c5c3f38629063216a420280330f161e3c36388231cf6132c36b917f1c4e0eaca8e48238b8a539438947e7a9ea383c3f387e304fa09e43ef856b0ade17242e885cf143e1714a7287130b3e1b7c233801b22ca36fc40b91188f1f00cc202862906320a842c7885b220a20ac45893fb0a9646123c5c2a1008a383c2b5856f095a39fc2e294e50e261b1c2cf858f08ce20ac01093fb0436067a38bc629054216a438b8405109212b473b84d10d9a493c8c247178c520c6415085a91caa33a43c58e568cf753b470785a929ea1ce4a6987170cf6375c72a8ce91cae396c15083190c521e2e20587910d9a441233dd4f508a619ec6e74717a9ca1c3a33dc033063223644118629063202bc01985a90ac215ac2b790fd0cf6106c3c7878b0e2e22c445d88b521ca20c4492948b05f24feca16948d0ca20fbc2a18549020e1a6469392d525f9208e4118e7e91b30c6401994d3109239dc366867a9093101426b896521f24612411c6290e7216a487e867b0f0a1b1c8bd467b8c520a842d48405083622c445a885b124a17ac328462b8df635022b9c02b2355132601e8e0f099216b4a768e588993383c01e8dad099239e4a7a8ddf08de03442b5856f08be18842c994ed1cb200cc2b988b1083a) (ReplayFast.packedGroup 6 0x34dc0e8836b0e7d3cd640e807e9e4f3c9c6478f34a30b060437d8374a2ff1fb437c873ea2cb1c6c0d49202a2bb1fdc147857ca29743e420f48c590c6231488b513182fa0dd2889d3a3278e42b2887d2d9114d442e0be90fda45e15f2870c1d104b208c286dc5d10bed425e14a9096a1a321940cb50b384ea051a84bc7ff250541ae835807e9edb014c73b4f318d26129273fc49f029d2c6608c814681cb060458c40e18e361d0a001c0e50006038273bc02f1ced39f692790f09cef01fc739d159129d39b68f2857c9cd3082c1de4e67822e0cea731c1171cc30a640a740c1818203e272fcc0117b60f245f14e5d84c609bc0a34e59877e34b410980fc9caf0a641234e5588f644ea729c6cf02ae0d4a728d4b50835393e31393f89c8b01141554e3f8532051a718c15708ad38be2ca85910702522400e83649c5b081c0bb4e1fa99a52ca70ed193277d224e2b388929bbf0a3c9244873863221ca6eec5a32215342e1488d0a8f1716bc3c5410b806a042a6edc7ed29713766015949c9baf12449bd4dc98a964da268fc5d51a3d287e1498a1e9b8f16b49154dc587ea443a6e1c03129593706019841c9b7f16a4a294dbd8b623db26ddc5a9291d36e608f90968af3158c2bc4db787e644c268ec1bf1a3936d61ee927e8087502c0214db185b65212396c687297512f639684bc9b570a249734da9880a46124afc40512bd251e15089469b4b0bbc93444a1823212826cdc49d24f5364e2b590b29b0f098c137814c9adb16b44a74d63975a12445d84d598a3211926abd2cf06113556432819e9aa714e48fd4d51807207ac0ce4d3f8baa175c3f44d378e360df269ac5bb05e134ce06080bd102d11de2bd88d508ed349e10685309a4b1f743eb86eb23cd348e31b84669a3f18bc2da85a480cb019413f4d1d85920e52685c3fb228a2552674c299022a09fa647c4d709ba3cc2636c5d105792eee97c8362977315bc08c827e96d70a340e84af983621c8c1a384eb24464a7a573c40f0bca44f24c1c9830b492a6654c8af918a605f45734af9830a05fc5674a99956e2cb40c08b4e951b0f0c1e38b34951718fc066855308c92a2634585a4943f041c24a938b22dd258e3ff896293c70424249867708ed277e065852108c92666060830e918f15ac9b34843852e4b2c04f80ed01ce42d40fa476d8fee4e722b0ce6f29ea378222bc6cf06a1089e3fb828f262a4eb205ac5010e2100f622b803d06f637aa01ec5e90fce13a405a803d08ae38b43f3858705be01046c6817904d609cc71e824704522c3205ac03d1bee0b648be403d918e37ac2368d9902b213a43ad803d05b2210c22b8227006a16b420e88bb10820b641d481c7031a06246f8822906ce361a01ec84308de16b422b85e9007a1f9c05a84e9006a357c20e88bb1166209448d89de807b115c2f4803d09d215843b680b51ad91db602785ad0bd200f4018841d1166246c2fc873902f201bc8e691c28ac311bc02785ad0bd200f401884e9083a22cc48d85f90bee22ec41288b1118e05643768457080e02d416f89df1aa21db43fa856d0ac215bc5dc8bbb0cee1394a87939c8edb237c36984b70eda266442d49df809e17e439c9437038e470a4e8d39d11e723ac4a148c7a99a380a2c3c5c50b0d210e22b8deb0bdb1714020858785be0ac2257cd231a72124454c44578bd21f9c4798dcb08ae1b1c25787390b8a1c42257c4e908ae23cc6e588431b8a15b42b589df1a6612bc69b445791e6372c27484571b7a16b42f6858713c606322c3c4e908ae36f42f485870b5a107445888df0bda210c6e284b7117621042b58a1f0312086c4e888c70ab2371a50fc8f31b96278e0e391c313bf1d6c6dc48c78f0a13a422b8dbd0bd2161c2d6841d1162237c2f688431b8a12dc4798dcb116a24944e88dc7118e1eb46e08dbb1b920f8c7b649d189d214f467c48f389d2115c6de85e90b0e16b420e88b7125a210c6e285ed0d9a23cc0c6870112cb071c25648f386da36ea463c46f080e013ca7a94c11b620eac6e44457908637142f684e902f211bc2b5856f11e64f742228d631b8600b4a768dc108d6115c68f85a90a0e37246e3934329f9115e0298407009e15b42b5856f08d6278c68e8d1f126a12bc46390db0022115c48748f390863714274846f080e013c2b78dcb0b561b342228dc329da370423589e30892358c47989350c425122479c02d08de014c4218dc50d9a16ac2f684e9080e013c2b5856f13c624d468f88c721b6004448780a908ae119c6e0484389d211bc13c856d0fbe15ac2b78413094e45741cb88431b7a11146e191bf0986167c01084671b8211ac68e8c8f0e4606c49f684ea908715b42b5841322ba36dc2f684e90bd216b42c394cd237e372c363836b242650940c645ed8ada15ac0ac81571b8a531c6db4587806a1f9a289c56d0eb607cc28144e98b0e17a42f684e902f215b42b5851311e613748ed88431b9523ce2b6856b1b7a3954421c2df09864f648df45ef8b2a0ac2289c17904f215b43ef856b0bde36f42898e548bdf05e413c856d0fbe15ac26e91db1b96144e209915d237e144c1c9859b13bd13a62f68587299a39546e285ad1c6e533426c8e770b8a00d42b5856f0eb60b7c2c4870f05620ab42cf87ad002a01041898e7908ce533c73484e9083517b62c381790fa209ac13985e909a6)) (q (ReplayFast.packedGroup 6 0x1feca70468b8d1644bcaa75545866a55128acc94f005e45628ddc03509ba46eaabfc05300a23cfa374c6e92afd568ead18b52ab333d5418c8faaa11b0c548468f62956f566455b55a58ff65362ad1cc9907a22faaaabc53d19ed2ade55b9556a1eb1fe487a8402ab430f4464a559f82de130aacecf2d09a23c92930c7fd08051aa63fe86a8a2c7458c77e46a7a5ce49843535281a5024492425c7fb10952f7e735857696372f7c5a183c516351a963fe86a497bf0f741e38bde9ba71fe438d8dd2a9f747a4a7d91b2ab37099413a8148ab332adc14682871579565e2ca8362997305ac3754b7f878632e2556caad1a2d2d1e5bf83c907c22d1a5bfcb7f078e32e2967c5dd259d45fe8bf93249cdb1fdc736876cab2b18dc23d845eaac31f943f1863906225584062827e876734dc12c83b2a6ef1bdc2a29376ab270f3c64a55918976140a87ad0f50e8145fe87a917eab1f29d41f38a3ea5bf453c9d0405980b20afa4a8c95125bd56361e683cf16b1285e1ec83c3142d562e1ed83cf193955d63fc9574987304240838c38ab131be43f68291264a561e87a939cab0b250c8bf55838c5e199aa12c2932849560633285a4aae355c401352218fca1f8cab1922105ad54263fb9508a68f51649a3557f82ea131aabec495198955ee37c86fb153955e64849510944b28941ed83e11429289651283d914954386141817d21c155de218806ca823004ca08500da0663c441b6900caaeb1fb466f533d8a924cf2ab9c5bd0ccd55c63f287e302da4a0a172c39305ca0e5aab0c0c92ac14e069c08d1aaadf05ac0cc556d8b7e11421bcc1a906f155ae2778450aad3177421b554f8232121264dd54f18b6326c1e68b54aacf1fdc3fc8cdaaacb0454036556380ce54fa55bc29505120a3c55b55618c720c42aafc29901e2051a859c265216555462c89550aabb006c00982c9216e01b27fdc3671ff5338e6718b5507aa326aaadd0171e1a0dac7fa488991122292aaccd1d1bb92d261e183d907b62d22a7cc26529f1555e574828316a5555619383bd0621548e0b49522aaa73314661848f197555462c98694aa4755449d9531f8b6239da118c28707b2548c98f8230aaa3168c1b0554faa9e2cdc1e38c4caa9f0f641e18b44aa7f1f943eb87e30f9e54faaa6c63708c5552e36f917aaa9302fc05e827e9ac7358c51355478026005409248fb817e23eaaa2c6390619550e1a3929eaa83114427e8436aa7f46f416b553d80260aca874c1b121d154ee11c80fcaa73128c94c5537957a061456b533b84c64ceaa9ac637227554ce0108198a3cb09948f2495192a21e7a73fc119014639faa98c53b18c543a629e81ff21d154be31c830aa1cf1c640d590e70e8554b61a28e68aa57192c635475d80821d72a94c28f0fee46441eb88a7272d46460d4871b23215426a1287192a11549e15b837eaa470a1c1ec90acaa431eb43365511852612442be550fa97a155aa85c44f02950ffe2cd859f0d2908d60bf828d07c2152c1ff88a7115621144288234a85706a438d942aaa0b1f5c3e787b2aa0712ec6c94bcba29a0abc01d814a96272c4c58883c717952c4e1ec83c3162506fe1c98391037e0b4aa80d0f70a0553ee109830ca9771fc40be94baa9f309d40a751e584ea0532558c28f284a479455854ed8df21db2558c7f71561539621d84f8a33f1fb4144919e906f07f41e68836a45b48b491f54dd851e376aa5dc5492975535e31c88d8a33f0f9c8cf54bb850648fc4828903108a213411ac23503a1467e2a486f9233e48fa2eac5d50c3d52ce317866895131a3c54441cf8a8e05fc2bb922d039d070e0e194b327412c561f38b1489cf0a3427354b983021beca1554b38dd20e5a9cdc2c500d9442e0d4828f2215139e0be83d909cd4d1e01f8198a62b1f5c3e787b0958f0cd41784ab1a62a4e6c9a380e091f708f407e47bb887623ea072c0e5158a2b1c0c28ab08e8b12ec2ab47418e8a1eec3a054b18e321d0aa57c20d098d52b6092827ea95302840a554a78df61be45e0519f920a240c4a2893d0e7e1f048cf549d818a0c32a47cd1b0df631aaa46c18102fe2c82917c28f035248baa42c6fd18d151c637c86f7172d51563b483b0a67b4cf43cf5231a52248c2a29c553251150ae873873ea75315949d454258fee15f2a0fc021003a0492917d22f0aed50760e18396a5ab028496a53ed836213aa9ecd3ed27b22cda9f6c17d02fe31da9ecc18116e103969ec80e516214f660be817f17a14ea61f893a8a78f02c4a4153bf80c212129d3c4a909d54e8e14c8bb8a71715241f091b6a6f707cc3b15369835234da9b3c81f10194d8e299852d042246b29a4c7f726294d0e9328b6aa62b0a3c9d352fd8ff615f2973c7fb0ae941ae029906b21954b663f287e30fba0e5c1db827ea5ab046424f9218a59f10b434a52ab8ffe4b42264c28d02fa0f6426481d2a50705c413f527f842e083c263527b83860e52934c7d70f9e1ed2129c5d32961075e0be81cc83a7075c12981d2846b096411a5153a402454c19d5197a32e4d2420b4c7198e229242488c7ea4a3030c07c524985d645d2915ccfb0c9633fa911c64b19910f0610b83c0a42701ac1695159a2b202128e6c0511ced472e2e8847910bb21742fb51138ff20a34889462b8df218aa8e0c28f0e3606a43fb857d120a46464228891128a) (q (ReplayFast.packedGroup 6 0x1c8638e872110e50ebe0fe83ae8f874e541de877b0e2509567a98f73075a3e2209dc299049504d609a825502751d0e3fa88a71152251449987c30e852bd61f881a910a92bbe5798af515dd239e91f84e111ce240ab4fc72f07520e52b4ed0af08a143a63fb90e8ad371c3c7d656998b5a4852b4bc5910b361c4a1d9c3cf076544de3eb87e30f9e34fc89b54d98cf21fecb09849529b15a563fd9613092a4bd2b16c51b09813c3eadd8f0ea8e351c45cd548fac5a5214a4756938dd24e824bec97d004d5a460e99339851a4ce21a8c16306a15a3e3198464ac330a34b0c568da6a20372b45d68b18020f245ed568b87be0f14655508b8b6216b42d9908aad1316d433396878b32164c30f528387ee06ec941872b07255a169868246ad07479c35e5483a9060af2b40c0310452038a879c865007235540ce823b21e5284e1468291142559feac087b0acfb56cc759822d1d7959ee5ae8cff0a9233e2b3cc04522ad59de15080af10114d4e9a9894e89ab056426a95858d9a12da1d9c3470e361da4ac2888f112e0ecab3ad61322524982b39c53f040959c69ca820b2346092c47bc03f2c9523b647b88ecacdf060414781d08d230fe434887e8acdb0a64078824cacb7479c3614215842a596ab24c0372c9159ae3a98806acd305f463a56678db61b746935661842e4afc2629660accb157c9da5663842e59863c083bcacbf0994123565d8c2e1b0ab2dc211004d457e14c915ea5b74b6c8565659890612143ee827509f14afe10b92be8efb1de43be85a4acaf1a1c40d565582321222b29c0cb08c954ce00a9532aca3200c3d8564f8ac633e2b26c5990cd1232e46d88caac9705a40ce50ff863643fab24c0c3004d591e40593e68403439405b82fb040220221a8c6d706a1591600e82c906b9590e1908c36ac83189c22d563f805601fa45ec04911794c9e97e932709d958f63fd857a8c9f1e4c2d7864ea52349e42c89290ac7712542498c6eac731c1c3848a88ac6f0fdc39587e8a56f196c95b56358c6a19b2a4fc0cd293d58ce3948762a8d7005ca355095a12a0b5ab18d2f906bd521637b9484ac5f1b9437087e8ac5b33fc63086f919f958ae08d8816ac53176c16a449b8936237646e88b4ac4f1b6c36c87e8ab0f0a4492dc7f92b0e100a461c5c50e251b4e897877f0c7e0efa34ec11124b5024e14d809301de5742284c7ff052a100c45389450e321d0c45589090afa58640d592650e321ffc14a856307da123c34e80570806229c451884511de24445b593b9275a1b4c284815900a6230ab12c7270e4a1692b11c7ff05264ce40e855818cba5602b10c805240a1c943838762a6af0c849ab561d852258721cec39d2529587e148807b2c3b49f409c434986920df2b0dc07b24cb4e7c9329124ac3306ac38c87f90806229c42288ef128a2dac9d684d50e7d585e9329260ac2b1814b0a56138ff6584a6c1c7f71b061db2b0ac611227936de21692dc90ef17cc3fa8107226621dc6db47c38f861aaab09c293092a15f2042c6532606000a041c4bf0a69000604280010105529e2f087e8977f529c5df56119f2a3e643c88f9aac1f06540c983f923fe09fc10492d6977f31a45df86fd178d4e6e046939aac1b0f3c1ed8c96ac170a448565609856a342ab03d27d026d58160dc81f4ac070a4487a50ab8dba13025eed0ab2c062f441e18bdcac070f5c1e28c48a1572f9c8558c52ac03575c7db8fed09ba3bfaaffc4d91f6957f67f18fb909a63c02887d10f080557ee7db8fe109a63bfaafcc63b08bd57de3eb87cb0d7957d63eb87cb0c061af2af9c6010c1a44f2af8d09b1f454a0614a9280abdf1f5c3e586c08c17182c2ff913c8c1f06e41d446038c06183c89e403d807a383aaf6c61903232014361418b832200140c554e18ff60a24a70500382b2055c8014b0787922c1aaf5d4951cae157aad9c22b045e3bca5cecb0917560f545ce4b7d87922df2613c335184d437629c90dcaaeb0914ad955678fee55d2a29c7f52acd070e39a81c2a58319fc960527b8eea514a909c73524f539562f29212897b18dc72a41bd837a12f2443c2a3110d5696ad292fcabd343e420b55e780765762af2c44f0d7d578e02b8be2abc32fcc5fd848f17f92e7e5858b9f078e2e924ffc9f913fe12a44fa55df8c6e117aaeecb1317c556b62da8668a42349941fd4c2780be56fa10cc0cb0a4e086260fcc1f184e0f1c59351d9997a0f745ae47058b6600d426e92110e09458ead6916323b1576e19095d98b820abaaebd5d71e0a135c77a55d789b613647de55d58946052a494c8311252194aae9c5f316cd39ae3fd8e6b25cd574608b8146ab9f177c16846a58d4a49825efc7fb17bd573631c83268d531aa493055cba742140a5d6cbad176557267488f9705b63ce2ad1cba512c62ec25d6cbb1091e2eb258dcea71e9a0b6c80949399636568a352c9390d49571eaa894b28d5324e4354541b8176506aae2c5bf2965570e67d8cf9091e339a789d0b523d53c3e7878f1909a23c4aae0c15909a60632adfc5df05a556f67f984dd1e0556eeadd84dd09a640e2addd01f09aa406aadcc6a11d450036006807cab6f014416d931eab6b13e428155b3807e55baad8c8b121d6116aad6d5ad23b156be77c8eff1dea212477e55ad89aa13747da5479802e51e2ad5c057174956a63668702ab4f) (ReplayFast.packedGroup 6 0x277438c89d90fee273c4a289ab0df61cfa255c9d91356277425589cf12fe15144b8890d115a5c944e3497f92fe273c25583ef13ba104420989c1257e280429c8971120a25144d3497f93ba49644e746f587de104420989bf257e2752275c6f50dde39f2255c9cf12fe41a44ee925912fe168c2cb870b0956104c4d2908689570fbc208841309d612acb8e49a59392168c2cb870b099626924bfc9d913de278497389f120ce12342d185970e16277420784110826151483d908708d625fc4ca954f2cb227fc24a896a92ff25fc25489e893df420c2aa497f93de27acb8f89e726ee13f44bf49c987de1044209907f13ba496424685a30b2e1c2c206840f0822104c832906f13aa12a44e4965913a541a61f7841108264ff44df50678b46165c38589dd081a1044833925920d1419e1f78411082641fc2d185970e16104497384132102132c2aa9066a6ef1c6ca6e52e793ba496637b89e0a1070fbc208841320ff4afc4df5067881a1044209906720fe134484150dd8e361cfa82bc44d2371269620684131fda3f842688fb6934741142689056931f1f543d94837ade249648fd43ef93ba0fbc4e789d9138e1da414a93768acb264c476967287df27841f784131b2615944c6476fa6ce02022b2c3ef131e14dc4ee89cf13b21fdc14491e31206213441b89aa884b0a3493043ef93aa10944ec89c7137a1dbc2b2880307de27742078413139e43744e993a113621c6c4d291b70cc60f144d149bd8a72273a4d2c7f723f6241448089451222038433889bc932712a49f64569881a103ca55442593260fbc4ee840f082615a44e789d913b626944ea896b21ba158c29c876f22de10944e94569932227242b4899307de27742078413139e27644ed89a513aa437429c848f0ede274c9738425a742240421289b0ae5b0a3c87e572b8b5a371c2e7924eae530a6407895d0ae4f112c360569585265a52b92c3db272d5c8eb23895e9b0f395c72e844d1b0d5c864bf81ab13cd4606084810723015c7e207841313664e844f3571da57e27024d3c7f7081e104c39f876d0e36269ab8dd1fb138d232636b88c8ae171ff4355518193d65c2c4d4479d8ece1fcc3ce50c384e61fa2464c163075a0d4c861918088b311acb6c88c908b15c6610583b8a7fb4afc2ae4b49a7fa2d220fbc1f7092a4b8ab8bc2e305a95c562e7878eac8f591c45857138b62253a4d2c6790cee2694b8589c8ad8f16c418c865121f2253a739ce73010101662e9805893f71f543d849bd8bd21af2457c2930ffe5c4c2be8907217222ba4d3c9bd274227ea457d7130526103c206861b08a201bc45789952e2a5b1c8c789a6ae2b463c4f75713891a12444ca89c89323103c2088990ae230a4c09b4995881e10449b84991893e553a275c4eb13222652a55c0a308a14c8608b919daabe11348ce4a0985164c82503d0b9120e15ea1c4c38905a928161498bde93fb1f7419e49718fee15d24b4c5470a7225a44f889709327264c50287fb1411264e3fa87f714052646503853d1401263e20884132955152e33b884a89d713ac2a1854913f913ae4c9853b132112ae255854b0a9227ca255c98f0a8a264a0d7c1af095613aab87c29302725c3685c89072c255c2e349840f0822048c245570984da099412557078f6a1f5c35e57058946185c22853718d0e120a4f8c20d26e126d62078413035206ac4da480f8246203a4dac9b5274227c2b81d4f3229e05c486345ff8b22166c2ff9682ae031b9426056f3ade62ec2b7fc86126dd5bf614b92d2a7fb0f845954b4996562d249fe56fb8a962d8a9bbc3c926ed31366268c5b19060f2493a56f98fd21494b7a56f78f561e943f4495187aa254246ec8dd09315bd6b1784c6ade72c2c9c58bb6ade30f243cf56ef8a361e0a6e4cbaf176e2e546e48b0aaddb18bc31887e8add706a49cf54adaa9252b2a1fc591287d5b1e34496c6add316f4b73c6dd0e25338e8c985a50c6a205a65bd3d9157e061456c414da61a0a6413f814d01ce42da5bec62f0c6a21d25a2cce316fa2d141f08cb696fb0f1c5be56e3a6de5534b7156e5892211dab71c8cf06795b8645a89250ca55b7e38387090b492bb657683cf15bd5b769b788ce993f0f9c64f56db861a0c2431e83bc882f105c2e894b4adb300cc20d56d785d64f42b69c0392da55b56af48652ada707a40ce56d1900a596a0aec63502b95b3e01a841aad9b04640898462ad9700ccb64c5ad0ba23942b63c8030d855b160759532ad870c7c46c421f843e05540c756c18f9a1f743615461875a518417d415d82ba0c2c06283408b0300cc05780df104e20c487288bb05f2160420d4eff822e0d024ccc19b1dfd0c8e31a8323133148ce25188050c2e48ca913c803243d195e0dc86568317489c0c5508da11a3adaa0ec73528391e3e3c78d6cad7f1464374482f905e522ab5ec49f2ca94eae7f98ecd06323d92891c3cf068e448c9d5929ead77527c92e8460ad73031c23e8460ad6f147cafc56b58a4208ec2ab56b385aa46a40318816ad63237c25b56af88d224d2b56c2c306815aae82e84dd20890e76395839cad53151c4b15441835251049b4492f925e45c286ac3170caa43548c056a7a5be43dab52c5930b3e1c4a595cb2b1692563459f4dc189ae3702b51c3471fe95a8601e9626a5ff15b497f4365a5f20d92439c5950ccd))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4a83dc0192ae141a600c9310a0cf0064987506580325572544c0191511210e00c88429a4b00646924d1f8032347a796c01926b93c9600c93b29c3b006470e4e7d80324b5a739c0192325399e00c93129c3f00649a04ddd80324ad26e0c01924152dd600c9204955b00648f34a138032435a3dcc0190f71280e00c9166940300648a34251803209424ffc019227921b600c886c93f3006485b49f7803242d2337c0190cdd022600c8088804f006401345a5803216924fac8cf2d76577cb1549f383564aaa4f8c0332d1a10724c2c80513091d0e2f9874293df16c44b349eb8fae1b0a4f4c271218520de3f98836938f0a244e3479d87c21e724bec3df12f9279e33c970a88b316c422c49e59b665a824f0c7e5226d0d2614a9674835b06b41a449dd823e4e6a4edc6e52c59276634496ac93ab16cc6e049d3852a284a108c2e12521020e1088082939f00648ff49c987e245924e3c7f12679073e14181ce8d171a2cb2a49bf8e5e55624dec3e7297526ee36e8e1e91270fc444949b98e5e37724dbc3c32b1926d62ef922093670484abb49b18ff203824d7d25d22a526b67d284cb1f3926a608c881a934f154cb36499ba28625524cbd397228a0cc24cac3c32d45264601993fa931b1fc42be476da2ba24144a2876d03560dacb9648ed82125872102c8ed040915963918564930f05f403d81d2930b185c8ca479d8a861e720e6c28b00f607324c1c7f92c39260600c829b032a4b5c9d980e70291021e00c829b1302021c9d892b52665260600c814b2432045495a497d8fe60ff24bbc17f03022cba4bad6dd1ccd25ce00c809f1e2525be349954c92db2ab4689496ba852218a4b4c3bd077218f446c48f3a96223cc9dc496195b2192c56d49598e921d4c3f4490b848a030c95448af8b062db2423c6b10d72589a41ac4d909a640d22d1c03529dd168663a84951485167624a8a2e8b2f1c9c2f34569806a53c227fc26704de092a209c49d0d0e20143b086c2881f0f6c5b4440d805e4fe21f7d67d23f10ade1448287050a29ba0d8c5350a5e1dd42af4025804a0f6c1ec8b74804b31e41f08b328033271c0d883ef131a0adc03789bd13b20a3c0e38019081a103c20989c1224a0094246848f114e2644228884513ca5c843ab95bb16d506c61f782b700de2764206840f0ec206c422842b7938e26f44ec828f003227048929675091e229c4c69253056d12ae146961716d5009600c80572cea14dc01244a18b66107215bc9e7132225ba0d8c48d12d5068e22686f4803f201490f401987de14044c688af003226ec4fc8987135e06c44ca89c68033007c1f785010032271c25583ef0c3a103420789c100ae123429b845100de15a4012c96912d9006600c8025033a0fbc2068413130a27cc4d6916303021d6c778402392b209bc4b0401f906a265c01188af108e271c4c6801f0b3a0b5420784ff094247c44d88597137226a415b81a28b2f0a5489288a7108a22442cb89b7251a25da2cbc5a30b2e16842ce930b1306549c4ba44ff87de185c206840f1362471c228848d138225ca0d1c3ef081e104c4f5869d10f22114448837f13ee13fc39484f9130a068c14681d4908f22bc4dd8023131a26c44fc8987140606c49cf8845114e211a41ac127106a26c48e348479216271a41ac023108e20d442383ef0a0226344cb89f91406261c0d8961b138d20d61f78501131a1034207861708a212344b5918113ee26140d8828b106925ae4e089c6908f0fbc280898d004622bc206840f137626dc4dc89770c2e06ac149939f08a2211c246849d2172463c4d9402387de140403789970046269c4ed4023804a007c011801912fa01ec4b548af915e0fbc4da806f0eb60e6c4d889bf134e27244cd898093930064012819d139126d61f788af0eb600644d889c7004a06744e48981136a49944f949c9881a104c8b149c18ffe4a024cdc99b00f625b24dfc9c71362103c20993a1130e27e44d781ab132b27d4501818126864492457c9db137e26c41f7872b07ee168c2cb8805115e265420882b523fa1a2430b8763243e00f44e087e8932b09e41f788050e560fdc2d18597132a1fa430b87630d7a27063d08712932b471c34491fd1e72103c7c685d31d2210347c583ef0e72185c7cb82db0f1d22be1f789bf2466185c25191fd0d7e10448ea91e4895712ac1f74569932a0a443ff88af0ad2015c2a289e4937f26c44df8987081e104c9d089f90356271c14689c100de07544228a03114e44924e0c9b1137e261c2078413274227e40d589c7051a0fbc2068a030ffe1874228848d13ea43f40c089ae937f0fbc39589bf13820fbc4d586190b46165c22686bf0cc61c4a4e0c40d1f160fbc30c82d907de1ce42078e911f2e5c547c649bf87de1cac4d580192335264e3918992937b0fbc012801f00460064280897c936314041f749ab900a18643b149a787de10342079704931b13ec1f746f58c3a0bc22b4c10909224954a8844ab8c32128c2b444118e560e521f7c411131a0fbc25593950dea071c2d18025081e104cae5836087df0fbc4df441187de26fc01286f5038e006410d819913b20a3c4ee87f7081a103c2088413257e273c2ab817f0a8e3cb4792850309a24e84a1589b0934b1becac3497f805e39ca37ac01f00320094011897d09fa274c4ec86f5137a25fc482971a92ff) (ReplayFast.packedGroup 6 0x15bc2748d611ad6015422f4585a6ba381c3ec87d104d609cc2b5858480ab4ff49ae8e070fb21f4413582730ad616642c9859f055e454c02a4d6b8ad615bc00a84609ac315ac2b793cf0b1200542cf846689d309e43f38e0f27fa010c13582731ac213a4a66803d1b1e091c720850d85b608a458244e984f2383c23787e7006a101428684e9299e137414f8e6f237e35b4058926a8a1b09e470787e71ac215b42b5850d02a6130c701450d92be22ec420803500864d74703856b0a19358601a804326ba381c2b5815909a6257c45d88410a1b14340c749938d9a0eaa4c8d3fd23aa4d74a7e8e0692cf47841cb47df8b66483213ec59b0e2109e613585bb056201049fe8273048e09f400b81a122fa1f6413c856d0fbe15ac3b083a90746071c1cb94c712ce0d8c1df83211be236646fb8e151b0a380c11494de92cf4d7470387d90ad6166c36f861f23ba156213ec27d0b760ac400981a10fc61f44947881706421d84b9391e0901b16a4027885b1162371c6fb42038ada15ac6b594c71af5036e10188928087036c4b38043299a53a471340438086036c6f2404392ce37ac9fe87d904e637c440683bf0086369417685bb22fa0684158942b0626004c00b8041282653cc7328daf1cf636446f08d7f1cb6101c0298159045259dc413899080871f64139880d077e37c44b3804301a2264c0248d811179264e3f38031045235847078deb27fa264c73d8de11afe396c8ed840b02b20a84057846f24d6257a6b0cdeb27fa0bacb6b917d22ea53146f08e5b23b60c4ca8a8e808087259c6f580432dae3862021c7d904e620341df89671ac2012445e804328163606903832680874d7470380431b213586707804f1bd64ff44c98e7b1b2237846bf8e5b23b6102c02093ff12be260474088b11b9643141d582db270e1b1c1bb835e932737ac36f85c51ac120366f889671bd64ff44c98d811c321b7cb6b85c5007a367c6c28deb2dae0b644068d68821716b4085480d807a383c02787e729ea11bc6fd80b1081200c414f86df1c0605644068809219e209c9c3837706c2005c8cd83132d01367e14f87e71c1e53d48be82b12856005c1b083771ad2380c6c28dfb08de36c42058159278d36064b38e191bd61b7c3ac93f29ac353cc1af801705620e6c9c84993808237ac3f1827d063e0acc8bc859305be0d04b6149678f320db46f847999bd64ff46cc446d8f3222c206dc99306ce0da406d846d1bd5036e6d78e3b01b511b69ae8e070fce1d642db844f08da11048e18d6127de368c0e3844708960bb46d680531b42369c15885b10082259c0978d8093270d1415187d904e6367c0ab836b1c560ef472694cd2dae39046b886d7005a518c707803d2dae35c402882db009e4d7470394cd1c82102c3ad91c30b124fbc0e3859f1c92020440e83ab13263752a31d35d1c0e17140bc826b04e615ac17682b10082532a9b5c01326d538ee8fe8e3a9b3f38ac6cf91fd0fcd518600982d29c3753a470d520d86d64832a2dc5bb05c64582a24c07b000550aea158035005e3582a15cda1005a35d2a09c56d0ade504aa14c5db2e2d504e2ec8436a7fb47f406d418b806a062a20cc035031e45cc20c4e79825e4d4a712c56d0ad63894a638e78a7671c0c2c591689a7310ec2f34d219a7234828dfc56d0ad6054c0ac84c31cf5388e36386cd0d9e46fc711517f852a1c648bf4aa5920e42e4b884a95952a1514552535da6ba14dc13582730fb21f449d987b527fe09329f6ccc10a7633229d9c56b27632d846848d150a7e33e25b0cb610a8a14e46874b6199fe14ec67b454383565cb229ec53d1a2a34242a18b628a7b14f45b4853b16c114f629e85491a1d4c369868c6aa6bb15ac9ae939ba736151caab539b96c214e45ae53778b3e165433445bf8b7e19a2237c05100a611ba9b9c01328b54d765b1952519f11c9e39387250fba41fc9e1534386c60e5a99bc803266d34e624884931a714d0601b933e873b4e440b490a9073a06728fec5bb23f94cf636785af0f2618a4381893b21ca2204a3053338b8e4bca989c15909a612d2988c2170f0252f41de9265261f446c95f530daa623192307c60f072d4c2e343849d25754b9e41393faa523246c6d8837725214b5ea0e83a4a5871a1c24e95eca56f2014b2e52b591564aae4849612a52317e49f48080a51b06a40d585fa80d355e443e406580d20192308c6110c0a1692940c2170f024ed426283bca4cb033431f830ca4b3504c232863b0f69495e14b91d3048d495624f89a8a4a70484013523381da395a910c29704da091c905c0e701da27da902c0f301d619ba8ffc4950526495a8fec2ed22c147e6a248428a3e3056425b51e78eea1ec28e3c0bf2a75438e35e8e2f8fba1f3c3b1498185be38bc15848c5832626022fec18103564d0c1fd45fb918a01622bfc5fd0afe17ea2eec5dd294d264e8628c6d10120ca4a314253a1c6094a102c2051325006600c96d099c70064671414d803205328c9c0192dbd460600c95808bff00642ff516780324dca8b2c0192c91454e00c967e8efb00643be514780325a0a10ac0190429451600c9684a27b0064b2d5137803257d287ec0192619180e00c8602a1af0064b0a460b8032182a861c0192c4142de00c9624a16b0064b07508780324b0a841c0192c71420600c95f2a0ff006495b4f138032)) (q (ReplayFast.packedGroup 6 0x4cfe8c98e2e950f2a1c2478a96a663010406052fb90da4be60b791aca5c31704a5247338e661cbc2d252d3842a14ca27ac4f524014b2631d846ea5071d2c3aa846ea4d7057419e52458c6a1692906ca77148d476e0bb89cea3872eec1d291bf8e9e1d7c23751bd8b8219b28b9d4b30681454e134827b029d44a614b8246a24f1f4c3f286bca24319b43b885a4a1e742dc3b150ef83ba079c13f50ed8bce27fa86fcd5f19d219b269ccd3913fd435672e8e56a1a311442778502a17f112c0a54e5b8ba2396a85ac0cb2945412e20384092095425640190810f613cce71793c29e5f164416a43898bc60e22794c2b51b661ee41c68d5f0b493c8e2c891769d0306c42ab4e7b856a36cc13f89f9101939e640087b096fb17045be4e7585aa43f44fc827e9ce316c446e894e9cdf1f543e587629ccf090c11e827e8fa31f4488e85549bd7045c1fc80ed04164e543cc8e671b3219bc4fb8dea8b43168463b4e6589de480272dc0351c55394692e84a49c9b2a0c53c86f715093926b5788ce9c8316f4a904e158cbe200c42387a11c2938f62e78e2a86b70d6c2d24e3b8f4e219271cca8b1c6f122c2524b7d96fa19a271ac8650b4938c622084829c5716b47284e278b5a52d4b6c4e25802e3752711c4fb086d388602885d12801387e2b782d69c37257407c4e198b5a11ac86f841a9c2b15bc2d24e0fa1fa09fa703c169004d380e3c887971f5937ee02d93be942328446fd8a0d030a282a6fdc17f03022852508ca11148605f450e4df9842a14c26fbc77d0a5937c63e687dd0d8137ae0b681c49bcb166418844b78fb614ca233c18f0b16188425b850508cd3786a169677104d37563dc83608a5314a44f44dd18c5243526cfc77d0a65078e8a787bd298d076601f81d903c625746cf80f7047219ea6e7c7e32661372e1ee8c5c82933c940a44dc584ce4b226ddc3f7037209fa6d7c8050c32487a6d6d15d225244926d3d4bd0dd1368e14d811704fd3686183821325c2205a6cfc95d007e39f407b4d9980ce018c13f4d91863e53aa6c7c6cd262536360178e789b1316ac85f4d8586d638c247cc4dd11f245cc2504d81804206726bfc7e71afb08e413f4d7b807235926bccd791af63cbc26b8f229af7132c2668f289af356747994d778eee1eca6bac0c904fd075e14381d680cb118c230863b0a6100f601e80649ae300f499f4d6b807a4d022eec03d0bb9211e01e884692b300f44ac4d69807a58c26b2c03d21a1358601e94ac9abf00f4b764d55807a5be269fc03d2de933c601e96fc99d300f4b7b414d807a05323a6c03d0e992eee01e949686cb00f41b24691807a1a425c7c03d21e5280e01e928293db00f4acf4991807a2eea4b2c03d2169257601e954890db00f4b174865807a589a406c03d21291fa601e96368fcf00f46aa47e3807a33a23ecc03d1a7d1f4601e8dc48f7300f497c4799807a4b4a0b7c03d02dd1d4601e8e1e8d5b00f497d467b807a4912326c03d224d161601e895c8adf00f48de456d807a1ee22b5c03d1405158601e87508a2700f487744eb807a4482274c03d10d912b601e886488df00f43f4427f807a09fa13cc20d0aa64c8a10ec03d047243420c7c00f000a037a085c155043a063a01ec79909d200f2021c58b0e0500f608580351c1e4d7c45a892508de114ca7a94c12a2600f426e8042807b042c2d68279007a12b4275804f1d025b5c71c44eb807a3624b6b8d90895b00f42b096d71ba1013e35091008087042c01e84eb008612b40e381f30fbe386c71b404388de530413c810b006a383c9af88b3123616b402780430bea46ec35086cf1c4913ae2378453021600d4707935f116e24b445d88411162237c2d6803d00de010c0ac86cd21da5614ad495c126260a0c28b81ab0d5911be6fd8513007a00ec3f187d104f2123435d810b006a383c9af88b5124a22cc48d85ad009e11bc16c84050ade38543508dbb0c4e19342fa8313055e16442e295071c3237e4275846b13d9144e08580351c1e4d7c45d883108de0b6401e8dfb23aa579c6c2831301625a046f8446f821600d423784e926be383a237c4e91166246c2378df904f2383c6df88b121d6385401e803b04f215ac2b794bf1bf637ac23582eb2836576c6e7446f888600f213cc10b007a010c22682790e72144c73894cd29a653a473a846f1b4d144e01e844d0ada39d42898e348adb09e439c803d089e042c02186cd23761f9a13cc10b007a113c70785ad089a15b433d8da7171e09e2288ccf115061244689450d8ba6216a274c44f007911be71191ba84f3010cae08e71299a53a473a87df1c4109ce36b835284d7165430f403d9bd600f416c82ed0fce042c70785ad006a013c6b4846f04d6386426e84a1117622cc412891b010225942fc426b808653343ad8e0323860564269944a821750846fb4055863e23642c99176807b13a4085805504f21f9c70793fd008609ac139917d007a091c6c68e3d0a1a35d2274c10b13224ff42c2410b9322042a02ac99100aa042e02093cf0fa21f643d8810a84070c7c8bc410ba6ba53dc7034055882a10144c882790fce383c02a8d7d1abe042c6bc94f51ac235946bf82a10c52137410186cd1019042e01a80430c4e080c0ac84d3021622ec420818f045235c2101c4051af6080ca6694e90a220a8c6bf8e231aee1374b9540558ad6) (q (ReplayFast.packedGroup 6 0x20ab41c09d0122009a2b7c2b50add520e14f9482a6a700bc9a9567f8c525b1aa20c3f128811f0e10587c2acfb19e4354420185420802931c7f524c520be18c882e9b070a546c151cb85b6472ab3aca651536330ab39cd1519860f246524d6b848608f46b5565d8cc241fc55685e6938f31ac6238c65138e2cbab2dccc719921bdc65e55e5a98a57928e7c015239d5966092827e86b7083c1ad561b99f2339c2488a78aa2b0fbc5ae44599d763e447c58f8d1f3211647c750e987e233e467a8b5d19ee43a467e5043a0aa410c26e8f1ca77f406478884dd2065456e36f961aa0df33242a48b4a8fe3559c3f88ce4872727e41c94d259cfa44a24deccf915e22d744de8cfe8bdf17bca8e4b1f899e4efc83744a38946349458f80ef2a2a18341584d259a4a456a251c4a31a4a57940a550618d5e1ad42ed90609a4b349458f86612a2a128c93c814aaca733441f38b4eac93110c0a54619a36a14d22ffc6190cc617fa7e7d09718a10d6e1ad83be9c4b3f3c13f4de182e209fa5dbccc70df233225d1c1631bc12e7671282b0972b20143b14b43972a0f6c5db4b07973a2c1a546cb43151a31641e68c98951b2a341ec8c4a96872d4c5468b42973b2e741f083c717452c1e5878b07161158e63b083a2846b2bcc11a8cc2a5b70a1c96d563798b22b5c6408c4b051a0f2496d42359a2a2d8c11a8cf8a5b71fcc96d56318f6e58be8f3855686b70c141ad83bc9a4b0c9458f4c9f8fca34924dbc9b7193d58b6567922f187d37de4368df6ac570c7c8c188c2aa0f2ab4a8356278a8a33229afc28f15c941b6305875923b90326064831097c32f849af906d1af1555e0b78d3e97ab59ec2a2854716d12c7e5ea8b1e8c07180c23752ff8cbe200c5ba89ff25fd3cce30c8f330bfe58acaab45ff9006449c2ff4f3390061b0cb1386be8bff4eec2ff8f330b0a464ab15c2b51b66200c32f86591c2a43cab13c6852185583e556846e803323c400c5557a6520bc2398c73108dd53de40285fe97ab186ca7b4b1197aa2c445e64b8393822e0a58fc4a32aad2c5658f8b1517e1555e35f9557014653dea7b960f1709589632b829b1b32368c169562190061ed2b0dc6dd02ed573e34495ceac33366416956178c1a1692b0ac0e701da009ab07c2d90946583c3068bcaac1f128c16c915b0b822f2aafac86527e557ce72a845096230f8458855e98eee5942962c9c1181542b60d592c4963f0f6c1ec8b1e8f371e6c85643fd8ff20ff2af3cbfb212e2f8aaefc7350a05576e2d895e90ca1566e0fa920b2b35147e28f8554a76b4ed426283c085a30ad4168856f9b6615ba275c5990b3e1cdc27545fd851a17f2a7bc3132a2a53dc2e084a3179557562d58e20ab77085429744b784e212da59ccb59165a0f7c59c55a987a22cb21e2c3c507ba2d02acfc3bf041e37541dd559d8f0241ea9cdc3f713f2009c13f8171072d3f3e10a96529e8b0084a514d099e8a3f647af8fcf01763f1238bc5ad0e2e17d200cc8052d8200642de8762978f33e402b8cbc978b32f484b8cf88f771144aa081150f752f069cd8d0919f215045b14b0b9616151c5d745dd88a21774aa04ac3978e2b0c5d58bc12c322f12385c8650e1541ee8d685349a4b41ec013816f1a495666b798ba4ab1b33fc65e8b5d271633e2ac2c3f504fd56067a98f911e723e3c05d8f8ca9ef128ca7b86bea8c3464c3d8541b807e1f9a42ec2db0ba221746d851eb9c8a47aa24dc49b2db1388616d8e2091bb014c4f748cb855a0aac2c89460893323748b6446b88d61264465941a86a341cc1a854f7a9ee0c4ca8a94f4817718b405d846b10e21632abcc63d06153d3e02980511e9d41861fb85a50e661ee40df504998ca015c62850019762425c5d24f21a0c2412479087df200155de15682ab0b260054231557198a2425c6324ac195822ec45da8dad174955767d48e9305b63cea846cebb1f320c6c7c44eb7a11a566475b553980264a3aa8ad51527fe54e21e9c3132d1632541e98cc8aab33b2418d8feeaaaf4ffc0a555499ab2458a6e5c3e91b952d661eb83e307ca2d62a9dc6590cbe27fca3155319006197c89e55279eae3afc18c8fba9b17362c00055258b5a16a47dd55218dbe200c8a35515814657527b6cf6d1f19544e67c8963197954463998392aa171ccc95653858b6a19b2550d38521a5291652286f91541541e32085a4a9fb09a413b81f4a9ef128ca8552a581164a92a7ac5bb22995236a468ab3030a2b22a79c0c3091553c62dd92f2a9df0774a6654e99abe19a2a6fd497238f00fc8e354dd8faa5372904d2090ec61cac16b54dd8c821cca1e0c7810781534e40186bca99f16f44238712a99b257407e54cb90da46b2a56d4ad1ba9438e40290e2a98309a413d814693d71f2c4f553d986120c2c00a859305652bf69ec8cb715f952ee432917aa96b008409254b19b320b3aa56c38d070a0bc2a55c0452a45529e02290bd1d01525e0a2813f04fd518e399846ea8972b04585817d172939d60768e74a857114427d9568a82720043f44f2f85560ab40098f2ea8031a241fc8805216e11ba9fec56f05a94f1e237856f0e660b529dfc4d91af14d7e6bc84dd17c14d76318877b0b491cc697f87310b492a7650e8a69152e4e2c54e4a9b892232ea54aca9d14862a6c52883b314bd14ee54a85390a762a729a0c28f141d) (ReplayFast.packedGroup 6 0xdcb9280e9273501863508f0280bb1134af2804f006e029c02d8061238a01740cc8d710fca122453b8dfe80bb0d4402e844d09f61124af291c50da65144b8a970b1f211b4e0278037014e016c0308e2f091212c653b8f9080bb11341a884fb0892017c0278037014e50440278037014e01741d083f70eb657948e28d6b24f227cc2ca820b25021b4c2584a039bea365c70b88f91bc527ce39583972b2e49e2345cfa31fbe3df47ad933d1fb9017e1a8804f006e017c053813d02825c946ee844909f6110c3458a0313e51a2e027803700be029c0a0813d279a3774078814300de1d6c34589f3863e4f2a345c16f095a128c1c388c70aae1a2c58f89f286a311241a843538fba53721a8c04f239e04f40a0808b06a20e9c6f48f971f1616b4b9280f11af63bc401a8f891bba054c0b7816d2e2a3e4c7b9841d0dae0d9c458888106a6080c12a51cf889a0d441d38f8b2bca3e5c2d6804f006e029c02f8f3900c23e346f491cf01ee35c46b58ef11f2a00d426c841d1162202cb518d4b88d25432697d6930a0526461b183ff13210d46b9283f706ee013cb4f808b028204f40788d7b07523e5c7c58ef10b5a00d47c48ddd02de05b4b8a8f931ee610741b38350955f2abc6a584911a5d5d0e7798fad06d63dd2ba0cefb06da3f7ab4fc04f006e029c02f91cf13f247141d4969f071e421c1b187d52822013c1018d2cae4b45e40275229806a48a26f0c66f088613e20b6c16d1bc15bc63508f989ae300dc11c823f1ae135e67798f9d1f5a23e47ba4be1895a067258fcbe11af2136c58f568b9726425c5cc563b8c6e117aaabcb9313822e6277ecef509963bf2294c5292aad58be7808ff106d63e0a3dec7bd229d56160b8816d2b0a0d7a027c44d009d553e31b8464a0e33bc47cd836b1ee5013e224804e9e4f58bc2af445990021d8a027c04f1f663b0c22c8f9107521ce401d924b22ea531493c96d71fb60c4c7ee95250b2a3f7c79384dd09ae134477d8fd928ee3f5a793d6d71fbe00cc20e88b7116a24b44928fa322d21e4c2c586fe809f1124227804e991f3c9c6479070812f1b7c389404faa9e049c04b94c50886013aaa7c0970886553c2348f8b1d763e5c7c680330b5a106c458880b2a1a474479c554fad1629da964c713245b0ffc43246378c6e4b22906cb71143a12545b74bc78b265b3253bca772e49276e906960091ff0d641cb463baa9a23fa04bc449012d053663a805718a5025e22c83a907420fdc31d89db012e022cb45814d0eb60fdc31d806f178d18ee31b863b237d05369b096cd02992f1e1fb96cd029a2f1cb008cbd15e233ec6308b5d0ffa13225e3c5370aae2f1c906c51922c5276e1d4968b238a276a8f2cef71f960db47cf4dfb8a32130a677d6f1006a00cc7594c718eb650ea53bca771502124467749f198be319c2478c6493b7112427d875b1aa25c2c8b192790b2a46b23f4cc712c7648322c0c299242d074e0e9828f2459126626e8c6088b35314b45806f0892110c22c83a907421d3c3af84fb0eb60fdc24c803b22ea49e418985950962049c8f2954f13e658048b195d7098a276c82483970fd2084419489f11d863ecc2c08f5a93e32bbc0c089f0896301bc8e280a7235a37ec8b189f289335a2c037817909623544aa7816b13e612644f8d55315de5a443ff87fd1a2108ae11589f0a7fb5a94ab946c58d221b143264c27a8260e823f4c05f184e1fa49fe573f890a120c96e826704ea55820e6c84503995cf631e863925055ceeb4395ac980b301451853bd98ce290424a8c64a1e72d349de8b22a11319948794c8f9e4e323c26c9088ae732004879573790021ecab9ac489119d518e1fb9462ae6719c443a56e3adc65c82b98d663293d5cbe467832691ff23fc23756ffadfe4b72839d0731b095cb62a9824eae5749748d0880e89333ecc7ef84d11fad013e7cc8ebb1f163e447cb8459006645b435088b5093224940278469119e3d4a042c797045e0212b51cf912d463e5ab93cf991f221a847cb572594fe33b42498d108b3b2ff42ce8bfa980b300c24a8c04ae43527cb319422ae3f1f743eb86eb15115c767d68ef309ba3e72b8dc3ef2ba509ae2cd826aae2f3e6c77884dd1f155c567c58ef109a63e4ab85ccf914f2125467d49f3ab8627cab82c175280a0c0c01356fd84d2091ab7ccc3119f632f4a958af0adef5b7c7d156f595121222b79ce7306815bc675f80311de95bb65d98a27092a2ec2b6fcec31df608a4b6356a3a726358cb5185f319de124468856dd96ca2d6c2478b62ada317cc7cb5071a0ee136c838538b96ca3314688938b1a31574eae98b64a9d316f43d394e8ad8f3ecc7be8fdf11f23beab57ccfd175e17cc67d56ad8abe5802b26c5912c994f2e9e6805f2796045c19f48738b3e21ca8e2c01723895a8e54085f3150546c68d88c9b0be62e7ab50ce552d1b17944d7568b889a5792b42c6272bb527ce65e8cf919ea27cc57851f987021ee4b2e462d8c5a47e25bec4a316f9013e2d4804ea68706e49a1533d86d24cf22b4c4d30ad11db63fb876caa570a34b3e4965852e25925acd52b179d2c4e1e28b12962b2d6458a48f9806a23e2085c031021543763fc90dc8bdf01142f7475d863e1d72998c31f266145ae144916a9b43046c6d04da387f2368a8f1c7f723c549ce249927293bb06dc4ee40838ef2)))) (q (q (ReplayFast.packedGroup 6 0x2b86b558f1e8bfb329468083c30bf92b7656e8b0315c208145804d47892a351aac2d58519f15dae4e08cbcaebb1ddc6b4558599f62ef665e834914f12e9e5de89c1174d50d6a1a86e890ef483443b5435a97a453a9bed4bd26f908660b98218a80b31ac59783d5188d389601994349b4f1f543ee87e10e612dceac28360967b369ca024b0d8c6611f4712487796e62dc459e8b27143a21dc586574f892a3502511ca63078e288a166c2cd037225948dc57079cfa46e2a38c23f1c354f2e121823d1ac14dd6bae865096372d746308cff19ee4dd467c46bba1fa43ba157c77d0a69021604286bb27960abc1789707032a2c6c33082b096375c1c9e582af05e248e458d95f723b92c6e15782f10d2e57245a18b1a977f2efca388c68ae0f4f2c35d80852df75dac92b53cb855e4f2c1788e44ab432f8c4e08bfaa7971aec0429257055e4f2a5fbcbd717ee2f6c1028bf8a7970bc48bc4d31ab1234c28cac193032a08ec4e790ee96372c6cba743c5878a56845a54a258526286235dc2af0d762892893ca7f01b22d8a583c49d23291d765ea96fb1a291aee35d82af05e2475235dc085055e449c35d82af0eba200cb83475d810a474c15782f109461a5c3ae95f7077e5724583974e9ed318a43138f688d77021425180fb055e1aec9e5912789464aa405e80bf224e43bab59c0bd21dd1aee04282af279a1aec9e5c6630abd1aee9e580c30abe200c35d84bd0d794f2e251945923a613f42af85571006479c3ba94510a690abe22582aea11f516484746ad8d5a5acc9e55643818a43ba744c035005e3a2294ac9ff0f610abe30d82ae8acb35ac65f8cc9192a32142b28cc0a0fb3af47d1812f1d250abeb5180850946565c157907d0cc6493492b88e31f1141f604296a3055e4a54925924d002a005c8e98dc529fa434c92b95ef1be2565c2518f8911c616148ee90a72aa90abeacb85bb010a071c157907d002a00a46e290d31f163a4479c8ebb00a227bc8e78f991042590c4158f531f120c54a165295a52a1cbc2eb907f1be15db63999294945f2f3c5ff8a2f17ee2f8c4d28bf4a297452c329576b81e603ac4fb91b8aed3151c02b4d75818a35d29e5c6ad27955d9e5b08cf89aab13c46aa558f955a1b02042d58f010a1ce47cb8f8b1d223ce4ae49004aecb11f413f57638d061a1499f569f9992270468a479b8fe61e6a5c3d6630aa92e0e5c18b86ab1f185c04254f39f5a3eac3c88fa6974702f4a7943199d6604bc77d415d9e063bb418c8eb2810b02140ae8a25ab921a5c7c58e911e723e5c75d802b2d91057604282f11449021604286b70d5e1ad4300815d2b1e5a7c1898ba320fd5a7e04286b72b1e18040ae84a32d3e5b8e75d8f53062a3e22ac7c61b144b4754042415d810a1ad42da86af0c6a1694190815c84270334b71415d82ba1ab4137821321a630da2c6c2452551021604286bf091a57241788ac0810b112c2c695972ec60c4c25186971f12299453f8f991d76021402b458d88961632129c2532a19238e512958f14311636bb183130d2e11047c58e911e723e647c88f8d0b6200bcabf916d0ba622c445a880b124a10a42c6865108d2238c7c7576388965d842519597211a28babb0c61b29e9421e3ea9086a8af00cca2b575f818e1192baed0f908352d0e5a18ba4aeb74bdc93b915caeb3093cbabd4e30f6d57e669694bd2bf12fce5fd8bf3092228babaac59505653c1e1b4836d1e0d5d4e1e98e5eaea31f542f3574fa0263a9c8048f4d005e5b22457c41b115e38aaba6cba700ae2ef25b6c5b116da45b25d1cf8b1bd23a4479c8f911d763d4c202886d0f7200bc028918b1f262e8c7b943e587ca0f5c66450bb84de01b25c6c57721765c4498e810717195d2e07980eb210d5d264ae80f6ae8f2d7465e83c719455d160978edeae4b21b426056f190ca48d2b59c3050b495a8e020924aad3f3e448c58a2eacbf2d7406c8a78aca715bcb0c55e58df639b271bc43d1c6d576e2448121251d565e8c58f90ab2749d45f155818fb21692a6ec5b123990d0e3498342a79b128c07d434382460d0a9e5d2ed0b494b6e2ed96b2a50301ec53f52558e660e42911cfbb1f3a0c6c75f51cf805e01f28e2c5c5229940fe2d685b1207d42169118cc4a0fb011415750058ba21e3a6dbc49f1b6d37fe54492549a9319e44254d2b822e527266cc171077d2d1e0b68362968b2a2424146d3960e2d145a385f30da532b65b78ccd078e32b2669d2610806514c6a44cabab26332264ec3c307b632aa369c6d3193a0f546724025804a594c6294be99cda2fa2659c3c307b6015c6594b47960e2d142f98b46955f329c66283c91a311aee35d91952a992a465578a911556124c6954a91891e12545484c99a61a4122643cc8719b2334c1028c989af72f9c4b18c028a97123c2a54b258cf219dc5924d71a10a3dbc83e88c9200935ae65e8cff07b631824f9c18503022ae2207c40f18a22cbc1f08c6a90df160caed454998a6312463c8c7516662d243b4854925b5103e2078cc907ce2d2a207c3d9081d1b4e5a38b5686a31e9c3d0946283331a4cab44141a93e121a053c26d2cbd022eb788f9680bf21bcaa891be809f113c027405d842a14d2027c08b06a20174027814300be5c9422193d1063e49e471785932caa44ecac0408b86a20e84395805d009e04f40a0808b00be) (ReplayFast.packedGroup 6 0x3cec16d97829b3f2c048b14d0da6a235b2064c24d23460322644cfb51f7a13347db4c2fa4ba527c4074c21abf6133caff428186420a025c5cc67148231441a48c64964b527c9c14281864a0a0256ec0eb01e6009a512d163175d269e916871091ff2c0c57044999cd61a9c33c8c2f0be62e2a140c2811cba126447f977321aa1704093866725da26dc9a948ff89320a040a58e5d03da34342af85c1091a140427e93fd287e21ccac18a25100e1ab426089b7163e2f1224cc5c10502052c8598e5d2982127c24c875b0b121e9c9168da311fd1266140814b087639748d285c1091a5304321849921aa269cb3697291a1a05e48b0804528323c6c0ce85370f4a3234557816b237e13ec3388b252eea32249178add190e0a346104c89938239ac6444b259f5a3e74bba84d11f491266140814b1cba469424686430932367c5924c8d8a063d3c64683a49b3f326c5468ab72eee5ccc4254b258502049c9a94499a6c20a040a5849f1cba469432e848d2166049c32192af1b465b346cf85370aae06c4a1a8b250931325e6298c97079a2d3a592cc9b151a5d9473582891649367e9b091a526a62a34b00976a944b1704a1f94030abe367a4d6c7330c1d0a0614085bd0eb64e44321870f27de1c4432e87a10f4e1b748c189ad144a093cbc383ef142e54ac5464a2583da50647a749ad891a129492e978d05be3d3c0f6824f07de5614afd89ad2eca2a3414a8a24ab7f121424181212b7d4cd6629909718e94546a0a8450a00f36641c39658935f5a844d75005ac025632795c2df22a13c6e0f68f09808a592a66dccdb1e120db48034cdb86ce0da479549af9426166c4d74aaf87320e6c7a74a7d804a26dc5808b1e943b135c78d4281a66a0a04a1a91632b0918b612783ef2c0200946bc4281a66a1704140862d0cce22fcac297872bae2abcb6f462d8502114499a86430f0a47a431687390e9e13ec280904b2dbe287416c82df0736285c10d824f2e5a5dec29b9585200a29f250ec3a12d420e5c136826504ea091c19d97808c5b47a432e85c10c5a0a9416f8f4f143a336c10d8a772d8d336e24c8a172dbd28760f8925d08625e4c8a28a17093118b61d483a303c213f439983972d1a57ca140d3350b820a0433394032b0622fc9c189fd0abe26dc1f78d788503129492e843b091a4cd42e086430f0a19748f48a1d0f4a1eacbca87390e9e13ec280862d05be336c82597812e5a130c1409398a0975d0c7d68ef30e0a3e72316d1e9094a497423483a10562518c0098017151211ecadf86eb0986154cbc0904b0c595e562e0978d054a0b7c7a797938c8607840f889b3228a12645469791aeca2704bc7c2b714491266ba18fad1de612647ce578d85620e8c009873328c656fc3074a1d849e0fbcb008c61143a35e299ac5c103da4584022941905b2067400e816902d63d3c3af874f266940160978eb51d92401475f578b9f663f6c74d90051e814cd627d873919b61144bc5943f0cce500cac18437266a357abc5d7890b9210bc53b8fb31fb61e3c74d5789a30227fc3754cdb894a10ec66d86672806560c6af92d784f64e0a66dccdb0f4a1bac8c08a890b2d3d3e96b85028c5b3eb47d48e931eaa3dd479d8f9f1f4216ac7a782a10d9e17443165787a0fa4d4a839cfad1de63ea47ce8f750b5641cc20e5785a8fe5dbabc1cfa91d263e748028f3a955f2abc9de5383a7061292bc0ca172eed5d06ba08fa2801300246d8577fa9a246240b28396aefb0b5c1cd82d2aee71704022819b033a59b40b597730aa94d4e1898ebd1f523a4c7aa8f9d015e16b49a9577b9d0e3a5474788f91d495de65768deea3b70cec137827523b559f667189fd84de099c12348ff87520e9415282df13fa23fa65cc33d14260cec3ee87d7139e05a465c557d939e205aa02cf25255d394606394a2969332a40ce89f902d20e5a47fca13067609d447f89ce96574974595829b09492caeae88e5095db0fd44db4ae395da0f0c1ed8ae2936f50145958b49136d2a46abe8a64951f2a4437c8a8e955f59cc5578cb32cf9494e08e9252938f50144e34c9598a22d2c1e68c94acfb12545324a17a77a2a3464d8495142e2992140c2812cfa30846585777956e5d92af9d1e12be50d960b68364acfb33146118d49198530861e189c1184132c64e0977698433084b3e8cb0aeef31fcb3e8c14aecb326c54689c1109619e46078c1b079a2c8a4c7c7cd131d5896b12860f8c1e0e8a7a2c4c1235a3d149b156ef8ade460295cc9df2ec936062af94951a1b07b48944c1f81060d7250ecc1f193619e450e4d05894216cc95c4a5f848208ec13f4a1d943a297c1ec83cd192d32a600a8d80991b50d49d046e58f4a1b94b774b71995234146868205191929f65278a5d14fa081453d4a5f96e22d3c14886a8943b29a450e83c714bd5dd6bb58cf8aee750fca0182aeaee31f6490e4c139486314c6098c77052259f256acad518a636b463a562d90e613ec8da552b93822d2a373c6e71a5948be62c8c1515ae54ac63f50ed938258b266dc66521d9330666185391981322666d8aeb245e3222bb7c9f9072d5c962779724a1db1ecc3eb90ecad571dd4b80560d803a522282ec86d2369259e39989669347268c82e4cafac1a33441e18caea4ff318c29c8c64960352f43748b00960731942a38b2e96030eec1dc86e524fd)) (q (ReplayFast.packedGroup 6 0x5041a1438f999e270469d431d8932530c24c928b09320c7461f8b8b014a4ddc3358643071e0e642e082df0cd252945098383117e285cba1438fa6ee19ac6e291d30b820acc33494b3294a005c31991a527060d8c353431d89320c74945438386c20d7c0b891a4863b126461f80fb117a0e0c18e83a50ae10c763218499187e22f41c1831d0b820acc00b964d0cd627fca5294b326ee2adc9de8aaf071e0b7c19e8ffe955f50d41b1950f163d0e0e24c85c10cd20acc00b94a5187e4ddc1c183a506c2556c45f8b1d17ba2c4c37d96d287070a742e094a5117a03ec9bb866b2d120b7c55794350706458ca8a438fa77a2adc3218fff05860e3c13a917294872c4c62295a917990c765998bd1148631dc629965f050a1ff41ee831c890303645e74383870a0e0c1fb85570f5633a4b2c8c43286a52f41b18b47004205c40d8848108c5310e1fb8c4125b22d1a620c337293930fe9ff8c42840b081493f8bdd266908160a68c3f1382312c63e8c7b040a3102658c3992c093136a8e8715037233c2621c4992986310a562cac517a636b45e64c43843612649bb866b2e5a170415988bd294a005c98489b1898e0d8c397d16317ba35e22efc59b0e5e06fa24ccc5509320c842ef85c10cce18c4696832510e626c4a8e96df171526c6439943f0c86093c4fe853719c65a249de89b12ce63e222b6c2b51b6615b2607c3f9232928166cc82d49363258c6268c0f136228fa4eacc6b18a20f2462349b18cf228122efcc550bbe0c8492e84b08e670a5cb7d91df2732026c04780268bbf177c9c98733277926be3e68da68e673e6c37d95848bbf508424c832126120c94332865d04360c4c3218733054a310c2ef80a509fa495c13c89af2a1627544d845df98d232c40ce93df15aa05a46c9927f0bbe3e52658cc692e2e2b52621c4990e660a941909309064a197462180a524ae064c0ee89af1fee1294225925305e20ad46d98a5f21de5414851938298875a240ce81692dbd304e7ca89d59ea63aec7cd8f8b1c4a2752399d4d52d122e2a2efc1790c8614dc3d587a50aa6177c876922e8bbf199432e873321ee518c1c894c90bbe5e224d8cc13187e258c6588291148d26be0c98195052e54749bc89bf07ee08241268dbb0f5604744c846a7903657ca24ccc550d4e1704192832122fa5314a6a89af2d12190c63293bd093126be92e89b1094a11444d784fd2d4126c68f0826b1425126658180570932316a353cc5513621a9c0cd968896571ccc2d28a890c120b2c21785e6961b560ca0193831035285e5468a172f211a9e19084fd13623154353968907ee3154a7f81e722820a9c15287e7217a067c137802102d226e4956950b07721f5432e8633136e18642af930f1782268a4e3d35d077d26c64d88ab718aa1a9c9ab93bd0c863ffa4d8c32118aa1a9c15382a5136213f4630923b2c02458c2af84c50cba542a4d8c2a5054e190c0cf816902ce542c1dc865d138d25c608394408d4f1a9c0cd8c5512e11a9e62a86a712e30c94a10968c8d4f13f40528c55228253fc84781dd03ce0a9c19082a5033e05a40b383b912e21a9c4d884a508960bc415a82d72a7e36cca1f85e319d22c349368bc11ff240f41b4901093633fdc50b8f888d4f45043218b030d4e17a417882b505ae54fc6d9943f0bc633a47ca49719656497465c920128b61142258c4a509611a9e6348c65277a25c448289450d4e310c4d88c5a804b26dc0128b011e1d5cce02287e6adbf3e247cd83691ee55b4e54c8f18ad43066cb46c5712d133e247cd836d1de115c67c48f9b1d763bc47c584dd0ae141360b6835c9bef22449b441cd8ffa100cb0f88a704ba073205dd04d20a23dac05d8f50819f082406744b78b3612dc6fb565987ee0e146af55ff8abe155459e9490aa1f34b4a874c87990e3332af9ca77154556fe16d8eeaaac3009483e8a9c98af121c72a95be93a31c640d589d109d93156a108280987f311462b8c3f040a3152a5ace9f025e3b1a66dc2c519b514fe1628f2c8a7714ec29f48c99f0e3f9c7b288c91fa9288e5118a72a91321cca018b4514ed26b64d683a2a907005ca40859b29114f5eab0848a943b136c50e4a8f951e1fa29cdc0b12905465e2d6919683d307a401c96d327be05a437552df874a2abc96f85028913494c244536187ea0d7210ac215055d4d4e17f8f1ca6a33ee47808ff10fbe3e0a987c025291e3eb2476c7ed11d94bb62cb856a971f2e3c1235165a4a64594242428185024abe0f982eb009d4a8e0f9804e8147028c90ec0a1009d460650992a31e394196832939aa0ab4c3c1af4ffd86ae5e120e1c50303860e92140d05505021d847fe9688a0ab41541408ffd0ec247f4192824f0f4a1eac8c051a78026492a8c0c5b5243a17542eb87d913d25bf2697c3a51a5e3d3a82ac2810ec23ff482a877707ea0a042da921d0baa175c3ec8ce90f4e47f419296012a2941567fe82810ec216d48d3921d04d60ea41d185d727ae4d0a7fec2ed05011ef69d087bd1a5d2c0e5818c609e3b273c19d4cdb866a3cb261ecf411fb60b6c74d4aa399b63c7482a836b1ff914fe54b8aab0a7e2a8a566cc3d159a4d246254fffa55e319278fd1810dba1b64ada4aa5954a15d2785cfff1fda3c7c1b48f0a9fff3fb41b6836b1ffd4abe6338d491821468e8a087e7296a067a735ce931f52) (q (ReplayFast.packedGroup 6 0x5b2c7a641e980461d6c0f44661848e5de22b8d70921fa03ac0bb968283d31c3c011c1e90046198c18e4133852249f409945498a6237e429680cb1b36118a1acd0f72a16140a11acbd504690b964fc82e506b241fc165965c8867314493a8c64804b14dc8244023a842008c3f4866124f2008c0128571086607b48ea85488ae3009427e80230fd219840f486b90d6210cc0f683a307ee0c848ea82b11b020cfc00b8a7d18bd10ce01284332df6157c1908a7d0ae110ce01194d4823b064c2b64023a8420c9401287e90c360294011811d086615266c0833f2c025582219d6fb06420c942af8a7d2f0d0476052861b08a213f4b6081ed03ba0a941789417240201ac2f2832124ba41fc353911913720d6408e86bb033d008e3f486b10d72009430d84450876008c1cc81ed08660c8416f97790a921ee4b2e87d5160515262af8a7d0a920eec3ea877b2cb915262af8643086a2b8450e8fac886b157c2a4967b1e1510ce192833f83da033e6c0824e8047111401284fd0fd2127435886b9014a186c32d866103d20bc41908325019e008c39991d30abe29f419f937d0fa10cfe2af8a7d0c860ee4aad88ff106d008e17880cf056a36cc1928321054a0c4c0f381dd067e067c8d181690046284a19fc2b51b66417460986e7056a36cc52f8e512dbe523c39340cfaa160b2c7944025804a07a41d487e90c360094330951b284207a419082df067e11444f596c1064a0a943218503086610d4277842d20fe1bac78d83a51ffa0d6401380cf0abe2c7cab040cf849e033c29b85550dca1de4ba046e593b620da19fc43b191900963f481e9155e013c32d866106424754a1082b122c202140099447004a238c4fe833f24be41846a840258d721ac421d8503135e1cc437280251f112abe3f4861b03d20a94190832528422e54226844305c25b04b2e84430a062abc0de968319320094a4790169933093c0539427019d2e563f4865b0cc207a4321808519325b044f584510bca41fc5ca855f1cea5e1a5cacd2d0a0613bc375964b049e14dc5ca4c99810a0ad46d986b90d6210ec28189af0e62285c372855f1cea3e223e8cbc120211b9612780a70fa21b9427c4a17833a4f7c50b4aaf99524f7c6f047e983d20c72393c8c91f590c567f084d11fd907a60f483150acb198c62a41e9a84207a43938661100a185c280804f155e15943f481e90e4e201428084fb062a1ac433083a107ee0c848ea82b1049e005c73a8c5fa9962c7c586d67b1f4d15963938661100a185c0f48501009e1594557c6c30d0e50ac00982b08acb1c9c32d8661100a185c28081e9062a0e841fb83770a6e1fa485b86430d6210ec3e8946323f21d943728565056200a48b18caf20e520de3088b0c8fd307a4a6a472798aa0c520f4d421064a07a2308cc6518c2151463541e983d20c5462a865b0cc21874402930b07360b6439c832105be546c30895ed13d650ac00d84630e4e093c20797828e4f14dca8795ff0e4e2a8c3bcd67519665e1a393d6f71482317c2488c648c230c5462a82df03d2187440287270d6210ecb2e8611049e5de43dc862c8c231554a4a855f0ef2091c13491be8acb58dc8b1883683d30c5462a86610c3a201439384fb073e0e6c39c94ff0aca1c9c402930b073e1874af6913d13d607a4a1582a52861159662a930b0cb632a4231819b29fe0b64246843b089a0a9419082df1e360674b2e971901065a7cbc18c9907b6159218acaaf062a3b9432e86110c3a111c22587e90d8e1ce4b4493bd1df63ecc8dd8fde8fd319948b04315862a1fa4280832128420c941278e750ae10c56a6a8d1f0a0213ec30e8e2f1cde1fa45578ca9033621cc8da8d272d1e0a941908325033a427c0b4881b14ee3fdc18a4d1f8a02066c654861d1c5e39bc3f48aaf064a427c71247e9955e1fa25cad1632d122c3641b8c74955f198432d8617216e2e523f4c5550fd216d4a1f877d10e6347c22584410e9a522471947e99e1a1fa42af94950aaa21cc7378e2f09f641eca488017098a481c79993ff0b8227f45868aae9e674e0c19289fc9e1b157ca4a8555287e21cc3f48f0d0b6a13ec30c4f0d9cde13ec8da94908fd31704a014315a61a1fa418a4ee59cde3854b9b4d5188a239540424b9197222e6c1e48b92819f27f40674d479aa206f438845398a7215146a34e75833629f2712d62d2706349cb474e158cba1eac844483798f2312441b8c529bd758aca754cd987ee33626e7c6591c2936ee6e79372843b09c410e4da7919e57e22ffc5ff1e65310618b933c8dcb18c4372458181e2160231cc639188135fe14c8e7483ef1fec0fb4d718f9a52b230cc77d0c3134860738dea909f0a144274b9da7b62e7266cc8032a75330601f8d7e843b098c10e4cb981864962625c80128c1311610b959c971754c435f4a8790024dea33accc119790c568298ee51ede0c546b846738ce619d442d44af895e2e2c5434c438b6a18242d24aafad122aba61fc44323a2179a244c4310911304e7c48ebb1f2a08bc6094bcd868249ac13791b2971712546904b3fa1fa093258ec3e316260f2c59f4b0386c233641af4aaf8fd25bda3dec7bd0a05238eacb8a1111c63c3250bc16509f1284e4db8f888dcf05a437348bfa13a407a373c7150dce0d72353d15105e115c6b448b031f4d12661e295dc868730bcb31972a8283) (ReplayFast.packedGroup 6 0x28be5fd8bc917fa2c5c5ff8bd717b62fe433c87fb0e360f349d44a1da0b23abc16d8f5093cb31645e983dd1669204e2d98812932b417c8238eb111ba413a25bd43b26ee12da4adcb1d148523fe62d896318fd238e3ed87b08da70fd46f786d31c1521de4db947f1629211e6ee81468323274c0c844b193a612c41458a6e906f3eec7f98f8511f23c0a3f4cfbd1eae3ddc6208fba8fa309d40bb92528f973e9c7f68feb1f0231047af468b9fba3e8c7ad83170d151f0e29a90bb00b91e9e84095f68ef7598ca5e835506ae233c622472780820ac235dc2db1fe1198664e8caa8cb73a3c74387df1d4912c64e9819115d110d6532805714fd0e1e3d8975125290e161498b8c867f3a347498ea518823a3a115c7ad0639009625882eb067e0e1c25884350c3a114421184fb0736009401185c105be530c8bb82b3002a005c3c2875b0ebe1ce4393822b2a0a1ecc1c2877709d508ae3ad853722c608ac0a6907d2e822f742578c0526de0f8c61b9309241910d60118025086a18162de86ba8b2f0b0c9b7452d9b962ce225bd64d0e6e53a21c3c4b70b7a0094011875b0d75070e0e18503074a0e1c27c44b7886a1d3c19f80250b8212da275d16317ba412a25bc0232c9a19a4a59856b0c664b5a21ac02506390f167598ecd06d63ae219fc0250ae109a665e9627198506461499340804b008c2588025100a4c2c30d82690cbe0f1419f8190878b008c258802504d21d3c3ad861b08761ac432f87850e720b7ca61917725da165c6ae8df50d8e385c6cb84dd1a090cfea9e942a84d3009425888050c36008c478826908761812134c023004a12c4402861b08a21ac42e0874f0cda18c46af89e904d2530c8bb86608457196c5344025896208ac401930b0cbe186c34b82d9004600943eb86b108a20cfc1e294c322ee0acc6778013002a55a4a5184ef0a5a56bc21a8c212c3510d67a08fb32d923f6a19fc4b10c360094358845108461a14338822b10064c2c32f80230a6e4fbca6182b300265504ab484ef22c633e46738a7919fa2bc414787f702125b92012c4b10456200c985865f0c36008c3618025078a0cfca61917705660054a5187b30b12211c25b824f178238121e2c2df09610096258822b1006197c32c802327de1e94a3182df29860acc00b83a509fa0e145e694fb004a5d0c5ee9163145e0f148fb84c2870b4d846ea433f8faa1f5c69c89ea8457008c258861b067e1f2c35c845111e24e242e094c322ee19b41598633002e0e14a478ea51f7a3f7c7828ff11faa3b347f696010b5a02c4097822a870b1554a4a949309de41ea19fc02311e212c430d86050046530c01188f1271210ec35894430962190c2e082df22ee19b492282b3002e0e141cc84fd09d60d848d68d81067e2c7c21a4385a5be0e941c28d2e8ef303ec01f94708e67019429745978d62165c5ba4727a6ee46b237ac4d709963f9a375ca3f00ae291a35dd3770e211ad674a812f1d7d1a468b1814c8cb72a5c5288a931a524492302c5c12279049605e81248bbf3a949db8f4a8ae3008c33544cf85b63d0a1e0ce8305b63ad21c2c3c1070a4472258c0232515122612783ef093235e21fcc013003a12221a8c405080e418a172c4cf2035074e1c987d500b902462688fb28047008c04882e50b7a19743d087a703a60d441fc86630e2238ec34984b086a3464c85b8690842b00fc0ce41d383a61404011809105ca074c2ef8351014a1e9c33185bd06260c8419294210e221b7c8c185710dbe0bc435382b5094a2794234847b0429177e3d387a10cba16f4a85976d0dbe5bba1a8c0910cc60b9401187ad064a48e412783ef1f2a3bc4a10887709b23e2a16bc56f05ad074e0118d0701220b940e980230f4e1e8432e86630f5a16f432183510c3a464c38390b709f615bc37a81a3187e420c7a28a772df240c480c84cb205d0d4604882e503a60c9419080230cba16f41a88c4305de0b8c36f918324aa15c622595971482293c532899514b915267b98f8906ce3bc21a8c1d3004602441728351088616f438886dd0cc6140cac28d472e290d463d387a10cba16f417882b51b660944388846f0dbe54043d087a705e215bca0a95631e3d0b9601180910cc6341c14041d3864a0c84048865d0cc6008c2de923905ca0ac4009801722fa1eb41f7824f009e1e9c3d085bd0a92464c38386050ade13ec8d681d306a2420c252942a83a7013c85391e903a515266f497711de23e5cae9944a85cb45f414042159f1e3d4c12a895a842300841ad831083d314043874091804602449fe41d3ab920954b8a8ba08123008c0f480910c36185c35a86af2de250841fc83f7235202ee2278084812307a432d8697004616f42ef82d92dd21c3ca32969704a2201428086db0dbe4c2ca0080bb246e066c65486eb0f865a0c2318091013a1134221831105ca085416b8555064a34245b096730d7502ee01185bd0cb61c3ca3286db280207a42ef880526161b7c28096e905b21a5c190832528420a948c186eb00de1134221821103a615242b8845f0a7a26dc05d905283a7190c29b86bb2ce6074cb8a883683a72b8c657818103a63c443ff96748dd71c3c402930b09f60bc415a92011b66533c22845df83d2196c01185bd0e1e519440285010db61b7c02794010bbe0b44372d421010915c60488571049d1aee80990091da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c5d69000812b02840a5806581fa0004280806501274f3c0498a2e80cb0a6c27e815300ca04fc00087270b2a4be424f8593227603f418f81e1292e128c140848d03da0254165831f0a46543c8b18bd2812b0a6c27e80010e4e165497c84a301fa0a040f680950f6e2c7cac6409583da0284744829b00021c9c2ca80fd063e128c1408313038e157c291950f0f0a2d1c7908f6927f1019607e84a305020c9c050829b028e044c72e95d10876112c24681ed000214040e3812700ca02544ca971b2001054e25180fd050207840f6800109fa0a6c0a9813f292e1c9c18f859525f23e7410882cb8f6e29f2108c5370a46543c546805722c6325a0a9c4a301fa0a04050829b1cba051c19381131f3a025607e80a105365744251828100ca1edc20740658a0200041d1849f119e13f42ab855f03621dec8f384c506221f342cc96248003508405080fd053639fc00092a501fe01940a9861508824a4c04a8dc5085642f499d814b0a02128c18f82e3042207a49f989a70b3e1ea4b66852f0f5d08462518f912dbe27c20a9c6a72a820b2c178406581fa128c62a800100ca054c20a81ed01fa028414d814b254a39fc16c84fd0a02071c09382ed063e550413e87b714fa2f345ea8c0482a70194000855f05da10541cc81ed01fa028414d814b254a39fc16c8501038e049caa0859b04fa0c7c1c1908b22b2196a032c00105da50841cc81ed01fa028414d814b254a4a4c73f85012a8216642cd827d063e5b3403287b714fa3e72032c5370aae41547ce8a932091000607e829b02a60a9400080e9027e506c4b9400181fa112c0a982a50142111414d8e7f05b20c4c0e3812725964ac472e90bd00ca394419094a703622f0480e8eab005e00048ac88210b5a20ac774942d1ee1019607e844b02a60a9405092b102264b2c21590bd228242cc72e829b2ba20bc42228e7f05b214040e381271792084403281b11782304c0f4827d260a4462609d08b22b23a7a5e4c0fd2562044c05082a5259642f472e829b1cfe084403281b117823eda108c0a101fa4b2c72e829b1cfe5cbca53415381fa0a6c0508153022e574416f831f0675054e07e81e1014210ec0a982111bba1cde16f9564842307840a99497027e11140f6848d053613f4280820f118e155c5e08c0517921cdcba3415381fa02840a982a52809054e07e80a11cba128c222844b05020e640f6848d053639fc16c84fd0a02071c09382a702a630145e4840f064e233c108908b0f6e45642ab81b1097e415432d42118b1209f42cf86db0421301667c8d131a022d8c6618c650e321bec1438e2897933f3c84b8cbd198e32fc5e48b4a82a70b7c07e81530142128c222828103da10ec14d8e7f05b2071c0938327119e3a546778ebf1f5e3cf47d880012afe101c14f80b126cd27a672584dd1b3914ae23d80cb0a5627a25fcc7ad1c292f4e65689c1192d2c6e3bb8e78949f3c04adf8e868a47148c2ab4a2fa79e16242e2827d0026167c36f82d31359268e058964090ef18a452840fd814203f225bcef31f4a134c7ce41d3ad2643da07ec50103a612dc8a685950b26010443b84fd25aa51e407e913b235a02fc0d8855717823e5243bc1d30536078443b91530082533243bc1e1096e074c14d84a3089601048ea91c5299a1b4e3e987db0f621b4a39bd601137657ea25bc1d3053612dc39b814f28fa37123ddc03f29dd12de17684b68f5f2f046844737889612de14d84b705e213f473f92010e6e22f4228473783a612dc020829b05e20ad46d994cd03ba04fc24684fd008203f4061829b056a36cca6681b904da53ac8bb85910b2a203497c8da103625a24102462d9f4a3e9c7ce88491f4112de0e9829b03c20e6402088bd27fe53ac8bb85910b26165427e8e7f0f760a6c246813f16e651e4a6680fd227646b413887d307ea1f6c0d88557178208143d888771c8512261ec8bd083a714040e990b323d607b4251814b03a6112c14d81471cba22f415582ad265a005c2c9859509fa46b4b6681b10aae2f0458f96af1fd1074e14d8147022e074ca4e859309120a6c85992f303e9122614d814703a6045ca4e85930b3e044c9328309020207b41cc8711117a0acc00b84fd188a46b42ab8bd283a713f414d8147022e0454089814b091a42cc72e94c1088a112c24481f505e20114a6194e325e6381c85e85910b26446440696cd0f9a1f540e994a70f5e2f0429689a3163512260a584450536051c08c81170226040472e94c1094607b41cc862d0cd64ddcb2684b70b82469439b8383296633a4244462d829611142468e5d2982128c75b862d0b121c3c36e922d23061ea4517462d9cba18b42628a4f17b70d741af8bd7802e5d52527ca4f17ad18b675b8e5d07722f6c3db862c97b714dc5fd8be3093246da517c0650a5e28bc1024bd7a76a2f4e58f90e919152f3682d90451d5e16c48ac46958d2a15aa5e4c2892bc92e862c89540972b407441a8f14971b47645e24b398196118a58ec2b51b6658148e9880c8a5714ac2324b1ba91e2c6a13ec59104f92c563ba9362949f4c448d28558935f26bc27c47e98fd2293c19fc33f1d452c468458b0320ee16bc83a4b038b5216ac83c4ae39d263cec0288f9d1d265a647d44aaf8fa64d12549cef506ce3dda528c5af0caa43e4878452d962a14b2527d1cf005e5132296c52d1621) (ReplayFast.packedGroup 6 0xe6c3bd80650f020a64ae8848d0f5e0004654855526220c2475b870a8f5f1dec3c082991cba09323c0c77b0532021c000813f095a0852032c77b0e5e0e6c043800101e2557cb948e5d0226046415383272cda233c02294ab27be024c03283110aaa1dcc73c477b8c2a021a0d8c1b115ae0a3462c47378b264bca397c087000232a4a1982df008a381c0008f4e8e17397caf346d3861a0c2431e8e688d4f18f4186435386a60e5a34ac2df1e9d196e07886158002066a043c2ed010d17767d98fcd1fbe3bec7ee862714a1169e40093152eba39e22aec6690c6637fa297cc650a47270462844eb85324a1412342118d4238820d8c28f052a2b3a0a4d2c517dd04ee68d864b1a2d02865628c68810f021c9ff808705be0b64050933b02921edc09d8211117a06c2108d33b02761edc0008127063e508473a84ea82930284043804105be0b640a48211117a0acc2c981b101ce398c18685232ea6367c6b54523824e148c821909b1f523bcc79d8e931f5a00b4aea41b185b214b40d84211824e03c418f855d284252f44db8f9d1de62b8c26e8fac82930284043804105be0b6498a8eff029222f415985930b2a5b0c99d91a5262a53e410882430aa62ee42978bdd22c655ac260452f8002128c291904315de27c40c08ef28423128c93789a9036224e4589895b1936290c5f2848f2e8106c600084a30a46410c84d8cb71de5052616f80a12676021c16c80f1063e4694a1094f9267600042ab8f270f9a20041d28397286a06c40a489db2e8d052609389db15c50286043942104221edc05081488a47049c571414980820acc2ca8593029204ec8518207041a082c2638b1f17ba18b20a4c001029102863db9421000203c418f8a7d014113aeb008ae28423021c10884eb008223eca4b82b30b2a50840a2813f0abe155410d80e70cde27e497c8b732cc61cba275c0f10abd084604380410a460acc2ca813f028a23ec16f93151dfe164cb6191a5168e525c3c294210002084425f873909d5148e043831f01e20b7c00085571e4e52f44008210897f13cc97c44338f2a380c7f942cb9fd61e4c7f642bf805600c4743429b8b5e16a47f8427b8ba20afa13bc0591d2d021e72e8e57010d084621d92de836f33a42ab84f1036105de31b96cc813f4c541c3408782960004251849f0876021c04f874f0ebe05dc5be866b2c9a17046af869482ef3c9c3db81498a5a028611a8fa6813f052c24680010a06138c16f82d91e9e0e946468377119e1ef429b904923ca17ec77589f32a25021e0a59421091a00042518281010e1d7c79387b7046a103c2198ae11379021e0a584a328420a0419382a521660b7c21d956500023d3c1d2906925bd0006050808724720002025c75702a5000604380010142065492580870142012c9e98de8810f027c02582771b660ad400080a10326021cb0a9565029210f48a94149813e012c6d982b505e207b40504087813e021a050c001009609c489480f104360344a1094eb127e280a025c04b014200040a480e701da0a6c90597071e260454660404b809605dc000814901e253d20bbc2ed009505260a494a882a709ac9f941498896012e050804a81fb0b7c8bc4093a72a2e1a025c0010536024c0a4804a8127000414d804b010e482c07e404b8536012c000922103e9012e025809302a6486408c8115000203c4a108ba11795054e025814a81fb04fc660404b83da012a043c0011c7e397408981151a49012e2228087027e000427e849f01260a6c21d81e1177633c47338207041a45244f696150096559400080f101ce03b40e38127238a47548a68981163e169c2c9830f0fd218b2049c0010536024c07e8153029306540c988c5029206dc3f180f1238d054e000829b2b3503f60498001108601140c980fd280a06dcb0a40938126000414d814b254a39fc07894211e46550207ec0010326065407e94df280903f600080f12809024e0f081ed0876000404380ed292e1cdc87e4087a1aa0002032d6631bca0aba000c0a10002454c0008db3056a140405080fd0946112c03294fd05e2530419292390da5019607e84a3088a0a040f68065000237d43ed87d30a021ed4576870f1c8627a4b3d4065800237a42af8557000211143e9850101fa128c14080650126479a032c4a3088a112c14081ed014209dc6d982b5087655943f087e50bce09ec3e98271256203446ee82a7127e05dc25f858925290006a10806501fa021c000815301de02840748f1305364b549529161249a2e820a9c0fd00ca028414d808701d203bc09f87e71e25021e04380650002028414d81471b8a48e4a6a87b7012b103c7c4408780ca0004050829b1cba051c6e29161178e529a032d42102a6128c00085012d0e019404396cd2525021e000815300ca0254251850104d603f414081e103da13f405085bb01264cec04382112009054e03280a12676054a108c7b7162a4e44855817682a7078414d80fd0a0213f4000806517720284228803d2a821644ab48da31caa025425181ed02a6201c3859599271656342ee8c8f163e5c043c091b12ba617cc8eb8a1c82a7128c14080930f6d025603280a1267603f404a80ef0002492c0f0829b04fe04545dc85570abe1dd403284a303da000427e85010142071c22895410bba48042cc87a92d9a14d426291b302a64d448d8955c82a7)) (q (ReplayFast.packedGroup 6 0x13be25386dd14024f8cb9a435f8c4e06c4277854f049e13a4265835f140349ec9ea90268a9f2a2c7c744ef891a0b84a8944e9849e40a41afd49f142e364a170c0c90c0e40fc0d894210a6e4c149348aaf214a093c17093d5293e021c28a89590eee2742170c785043614146c9854f14064f7a0e9c5b10d425b520e0c0b11b7a4c0c97841b1836203c46c381b10c0e03243a384590a060b843e987b70382285c078850309f2021cb2441c184ea13a4aaf41b18c0e03243a384590a060b8440187d30f6e50843c2835f09de06c4043826504ea07043048b47008a28020d8c1d32236285c83881b095ab3c1c7fd8f1883630b8440180c92842181c98a87b70e8e11643f587d30a061e141af84ef09e6285c246853703622b540688e6702021bac47f8137154a42e462c88a924c12b564fe8e39064d285e02293de89df114427484f909de31a49de8ad5277e00e49ef44ef8076285cb4444e984da099413a9205171d0d7e21d842d088613bc53b902f20323aa481986cd005e13446828ad5201a3c247fb41d38192181c3a384590a060b84401912d28421e1487b81d30dd210ec216844306be29dc81790191d5240cc366802f09a2341456a8f0920190d7e078814a85c3181c98a87b10eee1dcc170835f0c0e1ec43b8877301921d1c22c87b70a6e4c5435e8b7d16e60a9c2748b2b09492df630387b10ee21ddcb6f951d2d112dce63493bd11fe3e5c2f99556959b31a412a8acc86bf181c3d887770ee20d7c3db85372dbe4122170c29901e22d1c19383112ba23bfc170804e968f32a48ef49fb94ee3fda4f6ca771625238e22182f08f5f1dcc9634613a4ee45c2304d205014d181e01180f11b0e008c051802301e2181c3d589fa8c0f50cc011972901e20a64331942101920a0432e8665028e42cca60909f0f4a01148b0964b05e2544470f45dd8f6e297c85088e289d727b414b850285df4c54a69415385ce3d3a064c44b02a613ac06487b705de091407887af05da16e6b4484e9a77a3e421cac8010c0e184c94a42ef89d603243db832715164c543d782ef13fa467471b84eb01924c5417789fd0f6e0c9c545881b0f5e29dc189878528421772177c4eb01921edc0a9832715164c543d782ef089638c2177c785089616e418982ef02961822064c4e9168e429484f824f09d649a49828153064e187417182ed06820e548549395265e03225a3c15309d613a41938553293e0a9486681530c3a16dc38886df272a13a427587af06261e141778327089611040a5973f0c1329dc74d8fdd1f663f347718e4e89d318240a9861d0a06054c27584e9260a187490285b70e221b7422084f8963b2a4466146098b6e054c30480eb01e618743d78297014a27dc38886dd0dbe2c540138b4705ce15b41628b1c968f03ac07989f7162a009c07880a51366129453b82ed1f212c560c98e2c8fa3274c20144e982a6091411e87a901d603cc304861d0b6e1ebc17182ed1b221c4499782510dba1b7c8ed8de909d21f44733920513ee140a4fdd09f2abd13ae01180f1014642fa0a9c15301e2008c0a989fb09d52c4e7d98fdd1df63f3401a8e4e93f716dc39347478f9a27ea275c1530f6e09143d780f1108644b4b43912f262a111c1898785089611042418a770bb9054e2dd844f249a029c4fe87af02a60a5c8dc8cf127321d8430f91e104d6175c9a183a282a749343d7924b002e054c58985d90c3e27fc21e880109d5054e0a982712df9054e3d781530e8e093c3d187a90f5a11bc3ec95cd23252c4e589880121ae112c2754b13814e5cb43d7861f04d6175c26395b495db1ea43d188652b0113ae27580230f612b8e079923a8f5f508457188032102477430686010c36185c57685a50dbe492cb5192790026029c58989ad289e4a3c3d7931a9627544416a808495db1a0c225933695c742048ee861b24712b86af79650959f49343bdc2ed0ef52b1680394b081930324188829719512a4e13e85c51c6929f63db87b504fa17144ff49d1997a328c1e18c608deb1fd44e8431599121bd418a4a43a4a643ba517d4c100bd1f963ee87e52a0a53a49344a1d81625112501c8fd005251a24f4c75b272119ce9fd930328bd11560ac802d0b9e202c46f867310b624d48f88455021e11d24dec2f5188d26a61ec83d7162d269e2ca85912c1a52024cac8030b6e1e8432c86af1c7656024c9c6a126e9212620589928a2b402c8079011109240220ffc1ff0a2926067ca8ef11d763e2c7b9894d1f3525ce12e92cc92d306a4b37495b851a496a247c7fb091e499c931493980024a7447dc04f02952316000804f029d210e86b8e7885f718a417d47e98fd2330c1468af28fd30a549af47bd81464a5a3d7c6b30ac257d23c0c6bd0d0653dcafb8c4a8ef70b8c17780848e5f27dc397474f832a064c01390fd2c851cbe187830d139e33c2385c36b1ca5122e251802487130c849704343917a0092184c663050105de24583432e4103fe6cc8388810f53942814065ab7a3eea02fc05f010e128c62a94c280bf021c032877b00be1edc122814a80bf01940a5872f0e9e1d7c043877b04720914078803f00ca0a6407f839b094653e40a78dbb17723c94a91817702d625a4add805f05650196397839b091a1dec14c80650f0257441848e790f6e154c3bb95790a6e3adc27d95e717ee2f72184c0870e5e) (q (ReplayFast.packedGroup 6 0x76684783c7067219cc1ce811d03b20bc40648514873b0e747c481b113aa37ac1e3439d878e0ce41538047073a06c423f439d847219cc01f811d032607641ce893f21dd11fe7c483c71bd619821e3cf8906720c7c01f83c702d210acb2580eb0dce16344df43c7863e141cb6f832508fe312462983c9078e31e459987af848a1eda23fd6df06720a9c18f832511923d8c7f98f8508fe1ebc1d687d3189e1e547f548c9adbe0c7c1928313136a3d947c383ad140a1edc48587d3119128164db8c4f048a1e5c7f649b5adbe1e4c63587af864a1edc346c245174115b634687ae8a2b1d5c38743398ada48e418f83250e4e165419c87150a2a091458487b707420956b0896df04aa313a28ac56d268d0ce6393859122fa15b491c831f064a0ce450289b50ce600fc3ea8747071a0eec9a38245047208fc075961126fe58649ef96bb0a2a19846354a058ada281419c924d009e48e419292132b922df47c48f9b1f321e4c3a38ac296fb5d2cbbf4a05867215b439589b5807e592cb6283928f0730f4bc543398ada0ea439587270b2a164c2c89239063e0c94339803f2c96066c10a93df2d8a50cc5a48245047208fcb8c8165095a44643db925d06721ccc3c191be8adb07b42b645ef9f063fbc7b08c411fe115b62b6803f02d20c7c2f787270b2a0d840cf858d807e03ac696811d210d15b601f924b173e48e418f83250ce607740f3895d1f125b7c283856d0b1a1eda2b6c9b717220474ae4450796fa0ee223fcfe509a249047dd40478a0e11fc0238673007e07648be856d0109141e23f80470a0e1d46339803f03b20bc42b6c11d0f75141e30d803f2495011e023805b8b76186c3934047a68e03ac11f823908fe011c1928673007e4eec1c9805b009e45f439380850b22281202dc47f268e03ac19295f70d7e26d40d8823f0472091418f867300b615b40b584ad0e1e349cb0896b9291e343c816903d0a0e40e202dc6bf0ce64554178805b0ea2059424e8d60936b4d1c075823f047211fc0238325007e201430b86bf2776438c00f86bd072648e44da81a288ff07b49a3823f047207b419291fd277657dc35f8673007e08545f0943302ca23dc402801f08de11fc6b048f7874a0ea416f8b48808f0c7c1928673007e05a402391fd2bee23dc0ed81e5175a25742f780271a5a5042023c1690ce600fc02381eb0f7615b4372404782d219cc0239189047208fc075856d0ea202125d6c03f03b619cc0f2831f07321b9cba449bf937e0d8a5cfc67303b127ee98292690ad524fe92982f10192112c0f489fa8fb71f343ea87dd05c11f4e0b593f08ce719cc70b87db284237d426887d31c0255d40f68de88fb71f4c12280d1284224fc01f93eb0fb6378c6f78dcd1882384c192947a8fb719cc70b47d3a7d60344a10893f0ce638143e987db0f660fd470b8de31b9a37bc1b48795075a313a53ec1ed074919cea718d9124722e7c1768673173e538c19287d30eae1c3c53e80c9174351649f84b9f973e5b5c6f44b9fa47236cc15a93f705e11dae078819a869f1dac1a79354970f5dbc1cb80ef21652df61fa826304de082cb994b73808a1714b2585012721143e019850e968f0b641718e7700a23ce2462c11711892d0667f8cf71946322c8918cf496573ddc77a836b1f792c2610586e7077118e6241863909092c162d89214955f000402f83a894070b8c8f0455d894615722dfc6330b7d2806314910728b9254e98b895292471fe48874889900258c2416cc95105a2d041e18b2e905b0f1c1ec8c468c5f1eb472088f1288618bca1c882b8b7a207c4ac4829a6e64f2c07d481f8c6244823ddc00103ce0774ba446738002128c0cd80f103624ff4193454f83ce1eea245c2e3234e4a3a108c12f04210a06245828087ab0bb4925400d805a04bc6ec882d105220f440f800d030d08762d8937480b74dac02d8013043a08fc33d40e3815e430441589252916038c1ea945e87cf0bac02f43e18a9e0f9c1f08b928a9f2c141ed8b088a9b3664b1444ef8946111c01244e9848a1edc3ad85872a3e3d3a1afc2df07510b862378959265e09420d8c6071f3250847c581b10c0e032481f82e106be13a407886ed06261e142e293310e4e4c2416c84ef0d423e447a9844d0c52103474844ef98ce34446628ca7115e0f0c01a837511124e5a274c0c906261e1434b86530b8a1c9c49186bf05b2246c21d90cb1f190d7e17080f301921e14809835f1e2e00d418993f90c520c7c7b3435f848a08fc9ef903b2ce240dc26589d085c30324303903f03620c4c3c2821b05c23b7401981c1205619cc7b38a8b049e5b6445888bb116e22d4405883111fa249407180030caa002c2c18623293e032481d8785043614146c991352cce15349f187eb1bae10a481042e18c0e0c9c0648607207e0c4c3c2821b06be19544908927101622e46b682e103823a142268ed91c32110c76a42e186be06c430384ef0a9e06c41278a0127aa13a4a4f82e10996409a500c3130f0a364c9ef802927f113be064903f06261e145578a8b0c7e0334934909f049e13bc6c9846486bf0324303903f03620c4c3c286210c4e0d7c5008aaf151649a484f824f1952280c2778d92955f3b5c81286a12dc25b62501c465205128061af86270c4206c430383130f0a14dc934909f049e32a42778d9308ca409c81284cb03a5) (ReplayFast.packedGroup 6 0x249461b83131d4216ac366955d0f261bfc2f98652867f5354722831f06720cfa61ece9509a230de74e8c1f83da4f7a35dcea50d763d2a609d5212bd1301616f89a705612fde1fb8c048c734b749328638970f1a1c96e95da928f4a045d8486b8b6221ac4a3495385da06820fac08d03e9083e17e88170fae083a3b5c2fd23011a2e33182ee8cb7597c5fa43b985fa0ee41378952841f0bf46d083bf041e0a9401382c51e3902467eb868b01223f7a205c40b0ed6196c5fb476b80021daca71440b87ee30141fb80411e4a05a409e813f0226099c000805f1c8a0ac42c8840b07422abc3958b86980b171441b4bf787ee099c0208f2502d2045409e8119022e04fc13788bd22ee53c45fb8591101a43dc9234bf386262fcc60280fd1f1130161898bf301fa045c02a8f99062e3d4a587ce911f2e3ce45878f8a97ef04f48bc91770b762f925f9c0410626466c09e813f17e62fdc2dd917697ef2f94b4e4bf380820c4c8cd813d088245e45f2c3f707ce0bc25e9d30708a12f363448f3096d74ce45b549e18b8e42421fbd4211bd24abc6d989e10ba237d42d683f71ace014416d878f27d225fa5e5c3cd14b527866f48e0b05da27825e4c5ad253527861fb9638830f055c0c349578c5208724a8c6dd27c5245e2de8aad12b1227ea1680df01560cba242d25309092276765812f1fb9226e393832686730ce400080f129a120de02281ed0eb61f6c47b479f8f3e0bb48be8fba8f3f369475185bb0ec220dc9c88fab05da5a8c0d083130f3e22747f985b309ba0db4914800f0a1e3b2a41bc76107aa004c17681a10b7620dc44d928f23c21a24225933703d20ea244dc8370f3e0bb4b51889f1d9604bc44d489f8ec20bb40d096a308961fbc44f92250192286a44fcdf10c1d20de176879f22fa47f441b489da3fa3c0a44cc5bb05da1d6444c479fa3fa3c0c17696a30f3d226e2258fdc913348944f0968715d91e7e7d582291d951e3626e85b328e91e1e26e8ebe8d035cc48d0455bacc647a42ad45cb85b63622026c5af0d9e00b425090f123761e343c388b1009a22ca195c5b11ba1043e01a84dd09410386020831f2749013647c87df0506220438581fd1b0a1b3c0ab82a309ba00d420280e1076a18a442d804d113e172c4e4404d809a02cc40440e18e360fc40d48157054600d4202889b113a2264448894504c2245c67580e1021e172c34c862306561a0211bc1fd0f3e08dc4a889572cee01341304bc78b96188c88249719fbe25c45b68f4a975b3f7c0978ecc92e31a847f849298d4224a46ec407f9ada22ec41288b1218a174416d805108f236c48cb93b712e201fa5b6c2db2d91010e0218b6c972313745c840d381a601c40084bab86362e8244fcaf5129603821f5c89f07d52e863c985af27652df65be858b14a12e462d981570d9e51ca409c3251721128640984a0882f3cec2d684168f67200c3d94b918fde008a5c7d5492c012e066a588ce96fb16bc381920f1b512d1e097802b104a20c403e800b22111436203850c962b3bcc18b8eec961f014416d8e7696132e6c3258b80866319e4198437582fa0f641ba4373a6320dca581c34706dd2b8e7488f8b1f1a3e5cb238d6c958716944ff8d5f0f69281e3148405005e257c3c793f911621bbc1d548c5abc2128c5f946e98eaa201a294c5530dd109c613885288ce70a64690440b918a48c2165c40b0595153e339854e8fc316c48814541851a100a0ffc54103fd03fe3f080fe8ef319cc3bc4985893a26120dac1b5162912c62d68b0283230644258435188120d421c4c4a3071108fe15a8db31006583a07ac03f01ea08fc3398d7c940b0a5455b80012f1d09365c7824c83ef0a4c0fb48af8b5222ba4ead12519a526fe3ee8d70936b00dc8b249af9aaa532a1fac3f52b3d14a613185288cc319844ea493fa0ce397209bc293026e1fdc503490b8002017c1d043e187c22eac5cd83d9161d23eebb783a4919323ec464861d0aca186c302831c91f7232430e85650c36049c05194211d223e2c5a385b30c0a3e6a464c565119223ec6f495ad0c6216d4a59874d2e7523ee2b286010d5e111c66c844f23de0212464c56509de1d84b9d45658aca008c00086071f1220b446483212349232601180a3064a397245fc1171c39075e14683d92422075a41dcea1025e3f6a3f7c00111f505560aa883b02151f4e3e987fd0fe634623e9ccc50fde33223e5c0312d0208a400781888dcf002c73b468da60644022c6c77b0d7d145688d9055257e307a283c6330a323564aca8021098e34fc2ca87ab0d72500a274c12f2399133615a8db32822018c0338e66897f400c0c3447f888e0212219c6dd097d0f1e33789ae87231f5c6938d2285970a8ca1e4255a4020e4211cd4f308660b2a10ac215117e40f210ac215206a134480e4215a13a133480d40f9a662011ca3580f903da085207cc255211e08fc11c804725e645e43398d351b3203e4b598e7c81f3011c01f8ca901f109560f58ca927fe011c8bc8673007e423c11c823f0cf60bac12294e31c0e5c643db825483b30c54bb387ca808f0ce41538047063e0c94339803f01a207648fe868d078e066cb25821527be08fc5718507095a04042749407062a1f2c651847f1ad632f453c909b278911fe6a08c77079e380c7d543c783da07621cec8b1117622cc86288252521)))) (q (q (ReplayFast.packedGroup 6 0xfdc54942e187ee0b82275c3f709d50f9e1fb83e695db0fdc5764ac587ee2b12317c3f70c5d26561fb899490570fdc415454d87ee153202fc3f700bd169e1fb85a68e9f0fdc3a741b787ee06da656c3f7209932ae1fb9618993b0fdcba4424d87ee093264dc3f720b932661fb972494bf0fdc52f436587ee0d924d7c3f7135d325e1fb92b8992b0fdc7334c8f87ee594a644c3f7299531fe1fb954e82db0fdc0b64c6b87ee5cf262fc3f725f126461fb89908c770fdc31d463787ee18da62dc3f72c75313e1fb922c988f0fdc97f473187ee1cc2622c3f7297526fe1fb89be98870fdc6bf4c4187ee43ba61fc3f7238530f61fb9282986f0fdca584bbb87ee373a5dcc3f71b312e961fb90de807b0fdc01e495987ee25625d0c3f71ad12df61fb8d6495630fdc6b04a8787ee33a2527c3f7177525761fb895c90db0fdc436486587ee2192406c3f71019290e1fb8bb8918f0fdc46347e787ee1f9a3f1c3f70fc51f661fb87d893770fdc4dd47b987ee1ee20b7c3f702dd16161fb858494470fdc88c456b87ee15aa2b0c3f70ac1144e1fb8512895b0fdc256446f87ee11ba13fc3f704fd28261fb92fa940f0fdc9e349f3830a3bca4dac3f71aea0c421c1c38323d1264e17880f10626011c8ea933100763e2c7788f971d223ce47cd8f991ea6174426e8a06925f27dc82b489f86ce0da4782487b87ee064c0ca823b14851d361fb874c90672b9403d8ba48f970a3c1418b628f932ac4642464f802a193a3c0c4c9095d1dae19382a70ccd1c5601192988e0b0b7c15382a50ed51aee3848707117d0a1e142828715ca0004532467b87ee028c485420f822e083a331c3f7052e383a327c02126a514fe29f91668c07189c10e44e7a0da1e02264c21b09922bc44f98ad0899305f40bf8c60846305f41ec84e70992425c12c806f091a44ac11845efa38232122d0c48d1271133e33193bb07ee198c40186030d7912be0cd8ef2883306ac3ff84e686ab005c1aa839287830fdc96443b787ee1f642b782f0867302c431395b085ff0bc43ad8be48367549473b418f936e0ee4296403b81be062c01d41759d7e08a47ce41718d7e29da01dc2d901be013c047817127a200ec344917d26de00040f5844d09fa0f047c884c52e2a12ba0b8c2d901be45d49e894c50076013c000806f067a0d0410182fd05fe04041378f891a4a26dc546868b0f6e1d1c64d8537150e47fcb688a228077037c224803b05b245d406f403b87ee106419c818f01be00ec16c804f0002133c7c881b301f20f04047817503de077c4ae8d6102e2009a0bac04f000203e4b448443009e023c00089b502ea16820d9c18f05b2037c0278f8900760edc0f5808f036620b21dbc3f7031e133c7c884190672037c01d82d9009e00040f781eb07825a24a628327076e19ec83497050b43458c2d045a3a8464f5a267c44d01bd106616c93d101bd0f0616c80df009e071c7cd8f8b1de21f7c7b9433f89fa131219cc0df00760b640278001089a1afc01195d886430fdc70d42c186ee446a0d9c2972289063e06f818b85b24a8a09cc36d0f262df206fc2d9027245f48c383210316037c76493ff040601048bc8fef2aba3d849e783130c521aec2f787930672294452740df83160b64ae4917d01be3fbc140928a81bf557409c818b1e8e01447048e0d05b245f48c38321005e16c418d8da9116222ec45b88b5218a2104418892d124a038c19f8a4f008a458491c85950d761e4c5d591690ca60da42c1858b0c4618947c186ff0e2a05a43fa83770582037c097892e81bf20c4001818f113e037c10d8221044a21f443d80ab032e09843e481c70e3206ca19fc7cb045251220c5c13905b245f48c3832105b616b44af88b7116a24b4492818b149e3914a6a923906263d2435d955d0f2645a4329858b0be61bfa0c5c13905b245f48c3832112be22d449282db067e1aec0c58eb527fe080c8bc8f492aba3cdc189879306da18a438285f30c9d062e19f86bb02720b648be9187064255744af88bb106216b4017836d045210640c5800f1ab50cfe09c82d922fa461c190895f117620c42d682db0b8a4cb4393831307820cfc7a181592aba08a4a2485a2867f074cae443218272572419f8a4f09ba134c35d81d306410cfe09c95c905b2011491c86bb09a2307c190c4cf1fc504e616c95c922fa3a5419f8ea52472293c09c84d31d3a074e36e858882733a8416c833f1d4a4f3c02083c1265a0c4c91c8a4f22fa3a542d6813906423a8a09ccea105b23a2cae4833f1d4a4f3c02083c12472293caae82d922fa3a546d488bb1062210445890c5116a4cb418993cf0052005c2d685d10452038c3e5968100060a2c005800f015648a41b38e8f0dbe429c1bb82c11066188c197887d107204e40e9875b0f0a45ea419c5ad28ae264c4198a08867f0cfc5d08ea290ef0c6c8b4433f9d421bb419f8a4f10ee01041e082d922fa3a5426e85ad25160c4c190c3212aba3a3411480af0a1d2e8675086ed067e293c43b804107820b648be8e9509ba36a445b88b5125a2494aae836d175521de16c917d1d2a0ac415585c106263a8c5d08e83063e3a34aae879310ed2e8616c82b10b823a8c155831322fa3a5426e8da9116e22d449689252aba0db45d0433f85b23a84ae4917d1d2a1aec722804529aa30f4751833f078236a445b88b5125a) (ReplayFast.packedGroup 6 0xb0c0228b48810f039c1a082ef03da1ebc65480870b3a3adc78d86d2810f0d043db933303da29f411d8747008a32a49ef964b13f25b6c04380908683039c19ed42100490c260ca8662855b1934647413d855a04f472242ad827a4a2c09e931506120cf44fe8341102e143c15582ad002a164c187908d134e4e52287c13d01ce068417784658b3a568219ec13d22f10c2609e9179027a039c9958eb70342232c177803b0b3a2e0a09ec0e70f0a0c4ca1080c90d1604f40d8860707420ea43db93150e8e39e43bb8309067a119429b80eb01e608f412187270b2232ac01d976f2e9a453c8b1433d827a06c41d08607075239e418480c90eee1dc43db8537262a1a2c073850f01d603cc11e824313f209fc09184a514ee4cc419e882315464122287d4210626039c3c2846486131ddc30387470f6e1ebc1208ca9064e01149778be106662d2209ec13d0612143c09e80c90d16039c252802310f61eda184c0c92842039c3d78b9f023a0c244c9450f827a06540c980c90d16039c33792530a1e07742ee466f94ee07b47c8413d81921a2ca10831301ce1e140a787b7262a04f4232c9fd064e2a2c9c1881b13d904f614b91df029e44b407982b10b261194064868b28420c4c0738785027a2c4c53b96ed18ae00ea09ec0f3056216542c8820301ce19bc0a787b7047a293c89680c90d165084252925d0242447c169813c8cdf032434580e70b735bec22685b8829f039c0114143a2c635ea09ec03b144903b66108efd2bf5039e0a793ff01ce1edc0a780f129d5039e09e814f028603b4073813f192a19bc4fc80f127fe53ac00083f70e8e140c4218458829f04f40008d87014638fc08b8113029e181c0d88327008a592c9ca83110b260ac45178c6b265d053ea61814f1d6e1cdc695414f891a568209ec9390e9e03c40a780ed027a466c0788f9100be45e20a7c2990146053a3a7c2990f7a0a6449c80f1014623140a793ff17e51cce29491628e5f4fb4661462f8b9e3cfa2b3c7a1122d158e1c082d084bf008c31742578f8a095c12f87bf0ace158c680964f09fa13ec5798d1329723192392c9590e1d076e07b81db03ca257235dd5ad270a18044018b750d5e21b2339c05f2515146e4368c9b239213c428d846e8a1f24e4011422f845e143a2d1c03322d915060208c9c82a3054484b908489132d6463340c5832a064c9ca9309189a0314397401b80361d3a1e4ccaf18a631241e48c7888ab0a4449144318522581a200c80f0b45023604c808d0cc50f7650c8bcb147d02ee2208447170e02ea17fcf91088a112c21d8503089a3e2c7cb8f8d09c65c8c74841418bd200ea044cc310282022417f849f24ba0c7c3f742ff8946570c0a080890002013c65e81172abe2bc4bb5800103362dbc63a817d041f0f64779416d95f659a45b7414181122ebc67c8141000232f45fa82ff041e1ff420088ab12120f740b6843122d630ea218c49f25ba10c422a416d997a0bfc1ee8bf50002050420088ab121205b46d58cfe87bb32f41ee816d13810f760a082ff01462fd465e8119093e0f747308b2687bb127c0008401041e1ff41ee83f908a910063fe854108022bfa22ad2dd0846121c6db81170146229c45588ef121248fcb3d8b6119ea0a648af961508ba4acc07688c713f2322a1eec001041e19c4349816d094648ac354414199f20f740a08001197a2d745788cf50833106463043dd89f611520a0d7750532115440080890146128c246814b01ce30c4ae183dd022e1a4c96e83f9085e28246218d93028111560008cbd05fe083c25189d519fa140c3a183dd894630c46db95c286772fcc0a742ff894633ea107c295051a2bea044cc31041e022417f82df0146045c9b780010b8a538cb7994eb056622f436e8e3f1cba00544ba8e810e66193cad742ff8146045c16c81271d220bfc19d8f39071250840288f99160a3e2a17fc0a305860b14a148e9105b2049c7cb94211f165a640298f8d087653ac0a54089997a30c410780a30112017c7c4416d8946570a044c08908aa05b2044cbdd05fe3684044816d82da0f5c1ef8c7882db301c1ed8bd081130a6408b8673272a38fc0b6808885ff0bfc1ee848885ff2c5c1eb8b32841f30c410782fe88ab045c77f833b07124c52126c75b07ed083e107882d022e0a64b9480f1127e093217fcc312642028c22a861d08aa30c408b82a71c3a1c9417f82df0d7611642af8b0c8d7711546188117054e38742cf82ff05be0a94a10800103360b1418984a30d7655cc36d86dd0abe59ec6fc876b01c244bc80e8ef31ed6416c828803510d51dae08b82a71c3a167c15284a3216639748ad8cdb0ed50bfe22a80a30c3a0bfa327c4c916b917c65a08c6088ab000465e8c310be20ad416184550002128c2818db72b86425a22ac45515f517c661880011dfe193c3ee8f89074a0a9c15283e727225dba22acc91222634ea0a3c00117c200e401f8146844f0a3c0d587190fea4bf499392d1120a2404029894511a606ac38c828f264e089c3fa939d2a12150c96886cd0be200b422a8f3499830bb48be4cb7a60a179c561490b8dda1eda1fbc3f7121520de1fb883695870fdc561491787ee245a44cc3f7113110ce1fb84328fb70fdc3ed450787ee141a659c3f727452f861fb8be0955f0fdc55749fb87ee27ea3ddc3f70f7520a61fb88289527)) (q (ReplayFast.packedGroup 6 0xf600d808729c600f2048c01b01ce119201ec087011a00f436f85c5151100f60438027014e023434790830d26006c3ee803d0b8a545c15980130122288ca734091804e0234349868f0fba0bc40538a22811b006c04394eb24d2508407380470aa61f743e78c5b010e006c3c2821b068256845e684a51d6e17149ec8c132729011e2468170807b021c00d94eb007a006cbac403d8036021c0138537052e538c89480a713fa485c104808d24ae0b7c6ab8eb72bc62fea013c01b29d6021a00dc03d003606c40a78087008e009c07980eb063e161c984809124d24c1404c87752e0630f447d4099a25e32e4400932e8123154c3d4912f18fe1d2c9974047803600f40a780e7008a03e49ef83271b26527a01ec01b0362021c5fb802701d603cc00d81b1029e021c2e2831f0b0e00f41d289f927220d4a01ec02701e6006c0d880870b0e5b5c2e2814f01925084073873910021c1c3a584e7012200f484187a308dd00f640080c924d232dc21789fa804f006c0d88087014e17143ad83a927224cbc1d282df04a20e5a00dc14f2842021c073878504360a5c280801b004e09e41278327014e485ca4f87a9265e2a4c4da86890d262f3453b8340804f140400d8027007a428c9978086807b0a5c043824b0aa64cbc8974027804e021c280827c804f026493d8087063e1714984801b2842169436e8027047a03b44e8862c804f03cc00d8087029e0c7c2e280e701321694158829723be1b7436f81b5004e27dc0fa83990db249ec98480d10a0250841898785049609fc01e85370202011c27c858d091a544c21a8b710a1e1fdc3fc8c868133021c0a7831f0b8a039c14b801b23be03cc4fb942106261e142cc859f0ee615b4a83864124d22a2411e8c951562011e09084a513d9006e0a78501010e039c9978047032a064c043832724722dcc9ca801b1cfa27dc188811f14be49a429f401b80360c9a043c0e70132008c09e8099010e06c4064868b054a5084073878504361edc98a80a1064e2a2c0628341094a21ec10340c594ee4ef443d968881431d442dc40998132028404380c52dbd026608d80a1048a0264a6192f30b2603149ca830b1d6e2f3a062d2f30b2a164c022951d018a592a050c11b0aa6021c0a680a126ee5a24630823b098e005c42f423b917a458a050c14d0236039c0439689277a1d1c98a813d047616ec15484591f22129421d8207072a02844fe8e391d6d08ee08d814d01ce021c04c9689277a154ca8b917724ae06446338c6318c22f3c6328c1118a229043fd92f51aa5081e49780a508762e8c92b414d827a186c177811b027a186ca108087100602643d285c10cb24ffc42f9329014e004c17882d72a220534b448c608237046c3db8205a7fe093a08dc11b0f6d06f670383928237046c043813d01ce081208dc13d1006186ca8294c30d79026604c823b052e06f409e82a52a0a14fc1038193049502660de811b01321eda08dc23b052e06f41059309060e35dc1258db91cf902661878099037a541204cc23b052e06f4043813d01ce49ac40b82c504de09d408d89652e0e092404c8320861f08ec14b81bd0c6a0c8c9b6423b837a54140de813d04760c3c89b910c861f06f404381b10476200c6bb813d0bfe49ac1638c470a0508ee04381bd027a039c3db8205931e0c7430e8458837b04f40de820510064af2102c1bd0476121c10280e70f0a086c53b9421061e0d04b26937729861704b3e43419f9a3e8c7d98fdd1d860c6c0e0430f808251ac9ff9331139e4c5440b423b8aa62a2c92e89f4840b021c0d88c0f027a021c0d880a52df506f62a9813d01ce2f340de80c9099e08ea0dec48d0aa6021c09e80e7040a200c4008853094a4974617843f085a4cc418784b3272a06f2102c0e7027a2f342a98087040a1e9411d85ff0cbe1964398808729864ca49ff830fa4ae140a11dc4a5087630ba102c0e7027a2f342468553010e1d1c3d8948726b244dc5d084a5185e10b40ded6df040905363999600810f021c09e82ed06820bba0a1c6a1005e22ba043c23b284204f416f82ed029a021c073830f091a12940a182a7225a0a943db93150e8e0e74068933101d6090c11e843b0bce0e1c4ff87eb09820404929847d0c8216940de850307324c243db853701ce10d4287caa50862321a260c2df05d6419461f439d864e27f4592414381ce5084187813d05be12949b7848d0476021c1ca87b7262a5cb44fe81431d6e49949c141438a6e508409e82df029a021c0a18529013e13f47a74395a842039c10d8041266249448bb946b261249ec2ca89b0861f08ec09e82ed16220b7c175814d010e0b64073830f1e0a3fcc7528fbd1fe200b44b8430f861e3f6c7d98f411d3600bc1a190f11df50d0e02885d107390c3e9c993bd0df65c2a11dc0e718aa0d0a0a6c13d01ce0e7c0a68607068505363b09421027a0e6c400808701ce0534153912d09ce1edc98a85a7252a14dc16f8387193210bc2528a7715461a420a6c801290e1edc09e839b17b6154c0a684fb013d053629b808722c62f74ba1814c813f130c5eb84c0810f0d043a3813d01ce021ca1080c9054e0b7c98a82ef008a0bac0f688f70e7220042b5809f085e02462528a770f05021e1a087af027a039c043839f072a39e41778ca90eee1dcc1878eb708c9021e8fe83410e8e04f40f6808714fa) (q (ReplayFast.packedGroup 6 0x3b441c48263960220b20dbcedf1da23b4c76d836d0d9a043a0a3c7ad023a1eac06481472c66006c18e800126ee190c2ab8ab70c2a3bc417f826306520224217848d088a3c3c283851d036e19c421b86a915f910be3d6811d0f5603240a3963300360c749bb82ff04c60ca4044861501460004068928506ca16fcae281b686cb434478742ff8146157424f842d2ad9098e00d87ad023a1eac06481472c660c7430a83890f4a543c0008ab70146034432195c7150e13c439a82631d0216fc78795c305fd098e131826f250a0d9424690711ffd051e00d87ad085e14dc280819b2d12066c7788f890452051a217c11d0f5a0c74209c0010a05047625187ad0f4a477400d80fb0cbe3e2475d81a304524bcc77840c98f561e943d687850fb2032422391dd0d5e19645ba844f0d761b1c3dc8e911f163e6c7c996df005e134425040c98f5a104c18e801b0c8617a4064811d0002066c21b8ef115fa10bc33c948d011110de0cd8a991de1032620985e90f5a190c33880c9063a00040cd8ef115322bf4217c001156e1a9215bca05056e2d4a209c5e90f4a1d3428080c90ce2190c55b819b1de22a643528afc819316d406494b281cb066c0728ef0873b1c3ca428f04871707dcb094211805616a41084121816200ac2d482db053e173c02984070a1a163c921890f26b6441440e8827119a433c3f694372c7e5034b20827b051607e43b3812085cb2e5441a82e485ab16ec30f4067873a0e2c033909304ea09942ed844f05c60b540dd88472d46112cacb8a40873b0b8c0d0438b85c6176c926806705aa0e2c8498548872b1fe43f98d4e870f1ce4726961b0dee33cc2488d1486a707d401d4341804616fcae2848282e705cca5743239ac64dc4b76430f825e0372185c669094a18cc4074307984e0ea2170c01b0cd508ae115857085af20b47d342d390fe0282167c87112690b1637e8f0485531b3c1b591ba84f30b64857808484db13747dc4255a1ee10dc2f0825484c31ffc3f8424383564e9a00fc4a30046185c00f4235893a13bc05d420589461c520d1c23516be068c5a58b6304862d941a48509040a286a121cb4b034608d45af84a314362cbc4d28b5c846b068c1218a1b16c62d2c27e8ab91b5a0d2402b848d09222d945ad842d26e208d41308b3a846b10b4343873527422f0411a8525100611ba130c24314362d8c5a581a309fa2ae489288a7128a015c0d490dd2c46136c5ae4243848612340d184a316ca1fd40008ab901461ce45b187cb2dba10b45a58057224a229c597919116764e845ae8bc103361bec4bb84bb1e0a4fcc5e9424380022ae40d18b631b5a2d2a102c0011571068e1028b4b16ce2ae40d18b6509f62d745af81ab12ee12aa102c50116cd068e5b381a316b6104c0d18b5b1696128c5b18b670c2e26140118b17038a2da41ef8bd5236d071686186590cbe166c2b397388347128c50d8b63092254aa0a3ca9900ae2cd2092cb9300ae2e6208ec38910e903d602288c30036067a079d2350b6e200c4ca958e81bf5bfc167408d8002066c14c81468107047407a40278a02128c9ff80df1b5e098424e84fb0106111430d946b01f64f0c9dd95f7004e54d4a6b827901f20e6c3ad81c510524a24b008d2d0be1020e13080df27fe128c9e187d70d061a14343953509f6020ca2c8501088a312c14e855f266201042a092d304da130c1df81e281074ffc06f93c30c361a1c04684a304c22b7407580f31b5e049427d95350fae2014998844501f20a9c1028d2d0106068c1cd875b193e090cb0085f083474f0c6d789b92a7e068a130c44d27fe037c30d84a309f650449e18687011a54d43eb821b003a36bc21d9331088a03e4696826105520bc41cd875b06ba19846bc42a9a8221f5c9988d2d011a54d416f82a9099a38bc4dd928903c50986a0887d7266234b400e826504ce090c036928905be38bca2881e38cc218b206fd3ff0c2e007c40294f727761af406f87632ec6111422680852b9e06fc0edc6df118507665a1900081bf128c9ff88050c2e1af43ad801f29ee037ca08977d0076076c98a855f1b91037e9ff88050c2e1af434395352bee4eec8bc801f094603ac07984fb01be4a24a48820d04861314562850104c1037e8bc92a30eb64ffc30b84fb003603cc07588050d7a1a1ca9a93bb29ee007c21d848d094611142808555074227e40f1801d2866130c58f81d90552037a0ecc01b0aaa57dc251806d0ac64cc40ec41e38036155407980eb2efa00ecbb78b49175e078c58f42a980c6049213ec7631cde1cac1684279a9d626aa130d76f0741037e06f8ba684af11bc3be8c7e83b700fc0ed93468497006c07d40f583ba079c4ae854f01ea018c73e423b8e121c1c7399412846f12543fb807b12e64d2a103c5c513d108163bd914683eb15bc16940878f4e588200dc1f500364cb404341f58036021c01387ad29c608120dac25728d901fe12b807e809b095c026417184ae08da0a7c2572405053612b9440827b095c57a412184ae272208fc2572791046e12b891281cf095c13040c584ae2062053c25710a9028612b892a8133095c48a403d84ae2442013c0270036021ca759758804f009c04387a90f4617141704027804e021c01e801b29d60244176908c81232314ad04027807a021c2db801b0d0e1a4c54486df272a54bc0138eb70121) (ReplayFast.packedGroup 6 0x198c3cc820d05921cb425989c12e9e2a52259c057138214e429d44838036346a034cc731496305c034869c861313f420b81dd0326065403583092401105e0f5836305e10c26929830886c71874052861b0326065400081dd03da112c2208233003606741b18009151e3e6a1b1c1dd0916064c0ca92531366198a119c9dd12c9030625180fb0082128c20b976101f2006c15994eb27fe1654afb946b018255f472c975306c63d54ba18232882f5d842518683082e171ca5084b30905105ea7587d70d12535c9e68d2d00365d8402084a301f21a5c155975305b23ea47ce971d1f1203f420b44b3803619b2125c4a3049511fe3db8239180103fe07f847e876b16541da40838002020a255c02f16d9121e14f850c84e309bc13841998efe06621cac7fd0729120e01180fa846b186c11a428785060a1a1aac02106a90a862dd8a0282a71d840a9415585422802056c0ad02a912062d694b681c70c5c07141cd851a073223fc6c5191d10fe2db8aec886700bc10e442f8c6e14aa13ac275086500fe01f87ba807300e4011885e876b167c36f950a869716f4a21866d10561c3217cc0d91502192c542425989022902119cc11137a2f3a09dc13b17fd07460d58b6a826b24144818845109a074412c8232820b10fc2174103840652f2003d2a7026a096c0828103000e0ed49d782f906964d3219dc33b02950dee0d1819b06f511663c081a2887f2bc45798ae50036068c8f983d915a110be5798ae500ae2bdc2a28af08843331c5728cbb2eb6308a0ecc80303b1102e222800887cf2a24b5e43938eba59ea1bdc4c91de10d9600d833987de068a0dbc3ef036d0c76227847e85c35a8c35f42a9889a002212bc4a305c1093e49a8fb8848b3e647488f8b1f1e189c206422d8c02585a111c47b04ad066618283ba82e3028c53b4169894617a430b90f50a21059e27e84fb0751059600d81a2828f00bc2d8896a809b0dac026410f8d9e00cc202836b129a055c08790f111f20aa43ef88b104461fb40e4888102e21c2a09cc7f90fea2fb2090d17929d60f9a08ec8cf0c7e325a064c483090a05a4b8f40099f22002406482ed02c903d60228c1e81b705ac36e80f48013047400484471f6604e406d8fd909ae48e47ef40db801204e4090800901b61d847c840db81b600240a3826a81b73f7409c8009088e3ecc06d80c91d3646d48e4947709fa14147e695752e260ce47614147801204e43069160827300242238fb3023a036c77d84dd1fbe1b743ab93f2823b002408e924d1df504864099678823b03247c88009028e45f44a985bb0e4e3f7c7d983131d86052c0118fdd02723e8a004c0c91fb645f400440db8192036c77d942100123f6c8fe8f90811b03e4205808c81b7036c0b384470239036e7c880db1fae2fdc77d84d31f66170c848812081b7036c16c8f91028f2fdc77d85c50e4e04860a3812081b7036c77d8bf71f21036e06d81670eae4fcc36f8f7d06ce3e8a0b3c0c902cb3f6ca10800881b73e4406d94211f65036e064841500123f6c1768b9681934abc7c840099f663a6c01785e9080a37f4228842302ca257c7c888b1117622dc44088df108224b40b38efb03321bb4064853700123df4b6381570d9e0dac15487df0e162e44087804d0e7a072414181708013257c45d88251162237c862802f0bd210141a28f2b045a3d0401d8fd7053e0024028847902b213546c7969910120204083828b01b503262f48451084605947c88fb31d36257c45888df02ce3bec0cc88bb104a43140178fd901920d14795822d1e8200ec7eb800900a211e426a8d8f2d320204083850b0516224a064cfd91df63ecc7be86cf06d60324087422da2363cac1bb8db11e8106667d98fdf03a63f5c3ad85c50b5a17a42c489e90d8e3df498984e303324fbc7d186bf06ce31dcae086f518d106660e98fd71fb21e240e38569045a3e8a0b3cf9102ce2fdc7ef416782ca3e440f68fb31d36257c45a8925116e23f449688b111be16b40228c1f1fae1b347d98e9b005e066cb25821b00363df49f081671fb203243818aff1a0a1db42a84167848a3e8c761814b06d22eac0128fdc82cb17a42288fb3049e3bec02281651fbe13447eb8c1f1f210596022923912a217145b9819d0fb63f5c41b8021003a059c0b2839309960bc4a0a8fd90332006c57387a90336079c32641998e261c3c36d84fb03322562127cfb309ba134c7ef8fd703a63e420cec19f033a006c0f440098012257a090cec32dae052c0908179036f093c0d1412183a63f5cb6b8e9b0b8a1d6c4f4870f0b124fbc7be8fa300361ea436388651fba0d9c50a867106362ccc09484d31f6601241bd8cc108423d047ed84391f9a3f043138120828f3b0c1148fa2823b3f5c7ef8f911f6616ec17687271d8643c445d88411b863e8a064c7951f4500163d287ab01920474002865d0cca2fe40db800103621eb43218ab70a061cc40cd84370ce23bc457e8147091a1aa20a3c0a3028e0bfea108450828f000428180a30872051c96741b7804600120a3c32906ca0222002c01b28421eb40a393ff1dbe032476e85ab023a1e1476982ff1db606dc36684d11de2185418e87390dfe34142ab893b000a1414b5842ffa7fe051c769811d01921eac3d6842f05fe0c72217ced11dbe38bcb19851b098a3bc47679071006a1e3217fc14727fe))))) (q (q (q (ReplayFast.packedGroup 6 0x21144e0939f091a01bc10295c32e160464aaf837a813b31841818237091a037c19c8cfb0c36027419e86be813b0d5c67c80df067233ec65e8bf507ae4e5c4538891013a029414b80630dca13f465882b519ea0dfc645409d867233eca1080df046e1234181961b197a33e430d8bf5020a0e1c67e85032a5210b4645872d08a25a9c39a8355013a494a1c3c0df067233ec11b83032586586a1abcbf5060632f41eb8cf901f6196c1ab8bd50abe3b821abc237067233ec40181f486730c0c11b86972e150c0e5fa84a3000233ec082830303460ce40688cbd23b236d445388ab108a21448708c608673168411b430381ca028c11b848d17ea0a6419d42cd893a002211bccbd17ea2e3400d8cff07be2f12079c0a31631037e07980de846313f467a40df809e08c406f8baf19f232f43ff8e91224a22a44998237059a35ac19c84a30112039467d86791d460c0c078955f0b4204048998997056a050219cccf913820cf4b8589852c350b362af83931d3d08de00d8356846332f406f8baf01e6041403d8a7919f2128c67d808900de10944548933046e05044f3848d0462570a11bcbaf01e6041403d8a79094633ec21288a32286022406f8cf900de0ad434e8ce7093e08c6a7c933b09f632cc67a8419034503ce28080dfaeea03cc06f81f5891a128cb0d868721b208d436140f399fa33ec3fa80f3091a33e4b8595c300024874a7c933b020a32cc0d18cbd04623182079ccfb2d5e2ebc67c81f500022ef206fcbaf01be33ecb5780f3070e07d667c8cfd020a08dc14795a5076a29e2079c0df2d5e1f3c3f58cfd091a5c2cae180012caa0414211842d11e633d206fc7eb175e128c4018a7919f232f41489125115624244e0848d2c36037c027810500f648fc748853727620cf49b280f30d7d037e3e784a3100633e465e8a7905222ebc89288ab12122704b0d848d07f21fac27e923f2b1a07d49d882970d7e0ce401d820d298a0cf4a218cab059a037a1c3ccbd19fa1fe40008a790522100c455890919f25c2ca1243578c9e066c743433980461afa188c5c50e4d0c1616d808085c31b74461402381ca008a140cd0314f6125468042579d0e3a3c1b5932d1d4904d60bf8134845b56e475041918b26167c3198b4482eb13f4280844703ea06440ba96010dba03b20bac50109fa07d40c885950b3e00042208447089e07b40ba8023119219b20c8c4fd0a02111c0c891b527e60c520fac0010bd229e467e8cf50e32115465e4191888213f4223844f2c0203b42db94512dea005c1ea8dc482eb071c031803f03da3e347c58e911f32565c46e40f381e6185c30d83a9017503ce6f895ef0c2e183407986c10c6e316c5568b392b2214c2079c6170946144440181912cea0e1c0b440cf819e186c1ea848b2d46005400b844b12a613bc19386170c3637c41d483a30c1e03cc1168305268503ce2cf83570621033e22580f30ec205d44a9861b094613bc227911525ca47f48be83a905c2033c4db907d2e3a2a720bac44b09de2b84079c44700b6004e0128257159e33bc4a983130f3e200c00d87850b6e004c359886501e6175c2d2862127f2068c0ba8ef481e7006c2c2843f0671004e1ea801312a6200c30d85b70eb237c4af7931b01e616140fa86df1359095e3ac870e804b508401280e581ca17041c484a304ae50fc05183251cba271c140940310e60e44b36839305ad0e462aa86192bd50a0627d80e504ae128c2e095830cce18c4a01943f01460e24403846f064a397427889c7292614d4b36839084af1594072c28100020e2412b80e527fe5b8a140c281014619cc20b8281a8420a0220bc4170f42128c3d687e5187a181220bc4a318e10ed633c8088872314f416b4363876a02d2184cc050026520a12cc25903450c0e9158bf4859342bc0428d512a72455a136d4bd1059090e4aa934f065d073e24a81cf04ba47fa0ffc1ff0f82090a119c0632df5085675987871d9908267f8826d1e01078eb438966832b31a4ac58c6916fe33920c9c70b1eed05ce1b68eee81f3227cba14083913e0dac77940638466020c0318193032a0a5c00082b101f253542c9817303ba0b220b9c0830036065403182b10b2a164ca6a800101f245f41198193042a0c0c104820d02e60c9c188916726de0e440f14303800203e4991421583da006c0ca8063056216542c8923922fa08cc0c982970cae370413f8173042a0f247c442c994be0c9c4e789b4846707b404180010046020c000823301f20c9a119c50100361c3c041820b00c60a5c1818e7d177208cc5df8f9a8467493401d40839c8a018e0f6806280d3177c7de40638a02000403180232985018e7cc806300361c3c0418069000231d469d8ccd152e13f46984083882e020c031830903d6006c387836305b2071c034823305921e4c3c891b68593408c75690411dbe014c01580811382209448f8dbe846700045348c53199e0a4c37c84fd1d5a3b7c665812f1cd901a6a428f9a80c7105c0f5801b0e1e0004241806319a2317453a8cdf09fa1bec1498cd71d5a39b4041974480c7120c00d800100c6320469e8aab09fa26946a240638036120cab38417056a0c2400081dd04660b2403484b30106065414b8063167e14dc02b44b3852e077420b801b0e1e065433187992c8a5b7a164c30903ba105c00d8193032a0a5c00092531882) (ReplayFast.packedGroup 6 0x28c0008127093e331c4e289c31976054c247854b0bd22b041ba842118460c5c34e92c1230a089c2fd43758586006c5f281a30dda0f8c898424d891a09342f78cc6849b028c12681510002006c21b415186ea12340a883e52b41054607281511f550dd6246852e86e30d9c3c643578026017a1aac2d925150d36ac98bfa868f34340014151891a128c0a8433d8e3251ba19ccd490a963092196c10502fa068a0a8d5e70626054209cc7fd02722fba181ce911eda3e2a139c16304e50bde1fe88a7128a4372174ce2f2c66326a173c0451c0d00fe031803e85cb49cc46a916e858b041c8ff42bb88124e6a15cc18105890a36a9b817f03022cd2118cbe917dd083e0228b7c8387350c4b18cd482eb1ea4387416985ca3bc20a9c677041d04ee33b913f250d0466a0485030e1a0f1a025c01b0aad004e02580010026186c11884410eae16dc37685e90fd204646638cc32aa61d04b5e83e712921f7436e89090af204ec0e185030cea540c1bd413b8a6e330c83796670e5d046602580010fd2004c30d823108821d5c2db86ed0bd2275487a88ab1a2e25b468989092d7a0f9c08c91fb0ce21b7c35281532702467409d415385d2054c1bd404b8026186c11887570dda17a49c98741129622b458e9603224a29fa009c23108821d5c2db86ed0bd2004c25180010baa5af415c896c8027004c2278e91009608c422587570dda17a4146816902ea29da0b4c44f088e112c2f480bb010a1444b3a806702d2580c0cf8a0514fd0a3608287e9051a01ec41990f517690a3654190f514c9012e009823108961d5c37685e90a6e012c05d84a3051a144215cc7e921ea554a146c4352c0659d2009cbf7088e5a8c0098899036d08c62258008841f1fd4355420ba2c6001a0fdc60b0ac107968a7860e83af0a1497441bb83362bf477841ad804a0c9a0cfc0632371060e2e88bc8823f2c7c003410d89321ddc29640f38f0a0e7200fc71f0ba613b2003c0f3013a037c0868c31000e1c144e8400781e632f4044829107f6228c44b88ab107204346188c61013a008c18980df139627347d581831916067c30e801f073e3ea467d84590b521ff434c86a100361c1467f8ca30ed219141a3811f07621c84003419f81be03cc0c18c8b197a022414883fb114e22440868c3118c202741d281fb0e0a3dd41a38ca283070e6c1cc818302ab006c22c410d811232f404e802301be043400d8d6b02aa082c0c1861d033e5c641de82f32bee4e3c67d419f821a006c6b5809d00463eac06f81830c3a3ea42d480f30736322c39c8cbd01120a446308cff264a22ac4538891020e0fb416c834503f6041488d81a9253e0de41be8fa501ce0aec38e816111c1060ea47969a82ab32f4044829118c2043400d8cff264a229c448888b1ad6328c0aa83450306523c1b841839946318407980df0736322caa184fb19e9055665e808905223184079810d003633fc99288a3112e229c4488d6b013a008c06f82d9139627340aa87390c3a0e7c1cd8105191606a41a3837d1f0a51547c185cd0e3a18a42d4935a82ab043400d8cff0ed232f4044829118c203cc99288a3228635ac083809d0626037c4e68cfd291e1c3c1d9879b1f0e322c1a68399020a256c67a941d056a0b9c1988d0b065a0a6c33e8154821b02240838c61197a0a4407980df05b2272c4e681a307b20fec45388a31122225c0868cfd0376071c052839919161c6c0d6819f030607ec0eb8ca327820d1c15c8e8f075e0bdc3b741d7997a02241488c6103460f641fd88a7112206ec0fd81e503ad07ee06f80f30732322c1a2929f0461075e8d981d683cb037c07983991916085c27e90e883af05e465e8c6107b21c3cba1419f81be03cc044810d03760e646458cbd052231840d183d907f6229449e88a71116075c0f2804508561f9c0cf826f02d62c0c65191b319fe523c3ce966519ed075e65e8c61041e068a0ddccbd18c2068c1ec8458821b03cc65e8089052231840d183d907f622ac08383ed013a008c18980df05b2272c4e687390c3a0e7c1cd81050c9e066c6458f031e0206a407381d703fa07ec0fc807700e220244088919218215fc17d938e8113037c53c80890036068c07980a300be32f40008105094633ec21288a711161bb41ba8c608113037c04e80f301460224194810d00020e4c2af864f1331043602f84a32abe1c3c08c8755189e230a079c09d01be043461880f3020a000453c8cbd004606ec67d828d24e23e5c673861d05424dba146ccbd01e604140008a790522037c04e8023037633ec93088ab11ae229c448810d18623e640528e9105b217a42d482f128420ad41618f8b191625fc1bf805319ea2b8c4f1842d19cd06ee18982d90d2e186ca108f971f323e2c4378480821b037c0798105014a32f404e810d037622ac451890922860a3410286e5093a0ad434e8ce6851b33e40008a792c2633ea0ddd39719f1043606f80f3020a029465e809d0466068c1ec8c6081e732f41468cf90ffe04349c680f2821b33e404e80df0112270424682052e1503ce07982b5197a33e404e802301be0b6489289c111561234484820519f65c2cb098331014604347cc8e9128424c7c7c540f3997a0c0c64581c7242633e404e80df1382140c246872b0822081468e82650376570cb858ddd01e50c0e67c81c7013a037c0d49125114e)) (q (ReplayFast.packedGroup 6 0x4fc36141918046128c07d8103091a009413782670322200c0cb86c32576180418e8cd90a99065e012816f1ca2008c081815109461abc34286892a8e065c32f81510d2e009416c923b02490646011944302de394425180fb020605440128191032f5314133826f091a128c34b832304f232ac1998f8d1ea63e3c8c5846a8323040c0b7848d1ca209bc012861b13d6157c299853d1f2905be0118103091a05443438191046a1b0c40191bc824b3aec7c580330249040e16682a9081600240118103004a1ac435c80050946097c01285c1174a1f543368633000e524c28d97168207008c004816f004a1adc2e082d90d721ac404281510d2e065c0c781032762008c01285c1010a1ac435c81970206510c40f92890725040e35c86b100362eec0038bc12c020c54936816b020609c20cbc633216a52fca51866d218e00844d7418f9fd23edc74f802f1f8a38f47db416f80464a2a0a8c023087600240128151288605bc2218439010a01ac0cb853711e2388c9c4920109ee10ec73284a32c36458c3bc818e832f0544478802502de510c2218439010a01ac71193891cca128c0cb83152c35065e21d800882e3186c178416f888605c40b78805004a10b421d802302a2170433686332cae3714281418fab2e10d20b8c023298505be220843b23190546012865f1006196421c81510d0e110c042806b15ce4c2c5034151887200940a884430109054621c86591006197c01285e500d613d4573823f24023994711873109fa1a2400d953f06b200140cd86df023d0516a628450827f186c0d041259f1a3e5c71e8f8a823b00941784117891a29dc21c8340822b05c40044113834a069c40a41038f9a13c464440ef814602240a540e9801202262258103036203bc074811d0fba1f543e681510112028c39583f7022600ec16892a11425044e0d880a3023a1cac1fb80e9022603bc0a8848d07c25b7cb45411381d204743ee87cd02a2044c62285c50e562e72089c08901d204743ee87cd01ca111405181271622040c39583f717424a8413e8b0e820703bc0748001075208ea077c08901460a64078955f1cba044c08a824701d202240519729023a1f540788e5d2abe044c07280ef008a48ca077c2b10b265552074c11d0faa1f3404480a3000206c402f8be5076e03a414c80f12abe5ca472e8115101a4824aef40e981de028c0d8805f088a03a47c540ef814604743ea87cd0362017c1db8be501120a9c371838d137e22fca1740e9814604743ea87cd0362017c1db8089054e1f740a880e9136e063c356819907765b0c72e40e98362028c02f80ef1de211140748f0f01ca405c80a8ea7009a3fd2077c11d01120a9415381b101461f543e6805f076e0544000819706b6284a074c1250112045c078811d0dc21f743ea87cd02a20c7c8bd80e9040e0fd408183bb0e6a531a074c11d0fba022408b831f10ea1b84225820f027e05140b780e901e203bc3ea87cd01ca028c1db89bf05e20a9c1dd8e7b0b4a0864320420f824a04743ee87cd02a2028c6228aae824b047408b813f028a1ca43708c5e822f047437087dd02a202240518125022e5ca495088171dfe26dc18085e30b4a1714103872b07ee3e22103c151136e028c5578f88824b04742788413089606c4051811d0dc21f34395872907ee04941789209003a46b2092c1b10896028c08e872b07ee1f34174911b091a09f401d82070a6e049456a9000840f11144c041b182a204743ee87d50e4904760a8811d0b8a5b9c05181b1041e047472e80890492557c08985c502a21554b4b96a50efa081c29a411d849a028c04482490532086c10781b121660c4c0728445051a0474193428d9f363e3c7c58f991d7616bc50e424785ce091a126c24d051a11bc05180890492557c07281132e52083c0d881510aaa44749778326851b028c146875f155d0a36126815109461714374886502a21c4a126c0a303623974859824919660224b94815109460ffcaa887130fae1f3c05180890492557c08981b11cba42cc3f18cb32e520a64251867b00be0ab41cb82e70b0255443e782b1002e2642124c20f02a2157a107c1b10002083c0cd81b6841f02240518e5d21660544222800109460a64b948cb30492285c00383150b8a59ac1e04207893e118a0d8c1b1011204fc00080f1028a083c24682271de506c604480f1081e05460d8824d00020ea40a882070d2909360a8875b036108ee000837a844f04140d1815302fa148a0d8c08902db00040d8837a82a3127c113815101120394246800104761edc98a85372d6e0c1c0d8816c8477006c07280a304762224557423b81121e1418980e5088a028c12242278146017c16c80e5088a049c225843b16220c0a0b6c963086d05460a8800100360dea0a8c00101ca028c02f8aaf163613ec0828cc318ca17f406f410d885e2ce2044c1510036068c0938089021a123400096a908b226a44f24153851a05b2086ccc30002041462881510036054c0a8880101ca089c29b800103362a643da810d1de5089e1138153049a2f8c14781510f0a039424680012c7a241448088e92286234c1ba810d07960f8c73c9413169e1bb4841823b153213845a68339164643cc19592f686eb00040cd8a991de5089e2518cc482a7128c662828f091a4bf448389331202234c8a18905111609341bb8be302a2) (q (ReplayFast.packedGroup 6 0x1fa111c3591ba502b6111863a806300c405642b780560c3a144c83301c90a1eb8c855a808f001402341e3888a04fa06fc50101bd06e6077800881bf004c0028da505da45f4b51895324961e7c2dd83a30626005c14480df0372018c27e821b2c02458c19f8dfb2ef6078c1438b2b0d2e189c219428988960024031821b18c2458caeb8215067e0e5c097977a850f3f5477c836b1ef508de1a083db014508ae24a970d2e2105961438a0507760ada04ec4a9024d00e624a970e800b008c01c809d0036008c07d800504560594003854723ea3b1c06c80e48457006c01180fb013a0e140128eba800b0094002409d8036008c00c864317fa2c5c04e832305120e440048d4908760bfc2e0830a813b006c11b8501069a008c00c8b17004a08ac7ca854701390d360118bfa846f008c00c839100462fec0118237004600645fe801b162e0a14321884b0f8e1fec004843b089a112c2228105004a05fc2a381cf04b604a41a68ddf15c50d3600d8023162e0884011834c84b742c412d8aa487c31a4ca9f406180c23c02113c5010eb6066c24682271de10f7630484f88177127405d4337995a0cdc5d043d787e6041c05343c1827e111c00983c101760024b8b839c87970cfc10543c7acb6015c68986f71a2902ee09f861b019e02ea1e0c61b24990ef628c94772992167c27989df1ab25d7c52f8c412a650186030800887770a440b64197803603ea000c001032d0a0600082808773000458e42f980020be215bc001056d0ede000941e84b3000412c430b80020c2a115c00104550ed60008946876300041ee43af80021192023c001008d0e860008434873f00043e8439d8002586a1cbc0010dd50e46000859c871b00045484389800232721c3c00127790e160009126864300041904381800229da1bec0012dd90dee0008a4486f300049984375800249421b2c00114210d6e00092a886b300044e94357800255ea1a9c001272503de00080f681f7000407d429d80020a721a5c00114950d060008a46867b0004506433b8002289a199c00114610cae0008a388647000451a431d800228b2184c001146d0c1e0008a608607000453143018002296a17fc00114550bbe0008a3c85d3000451d42e78002299a171c00115510b460008a52859b000454f42c980022a9a156c00114e10a660008a7e851f0004524428d800228a213cc00114a909c60008a3284bf0004520424d80022852125c00114b109260008a4c848f000450c41b18002282a0b6c0011441052e0008a568287000454041358002283a093c00114d504860008a6e81e3000453940ef80021292074c00114b903960008a64814700045554089800229d202fca6d00030224051814b00020a6407881268003039401280e90146000425180ef0242017c1ab86ed026a050c3e581a31a22502c003816d02fe1d6c2818d13085a554c87a86a103363c0a0a1c0e5014604841ab805f01d2022400084a315de0bfc2168788826b0394051812106ae017c07780d101d20004251940b02da1d6c281842d2dba2bbc4b695c30506478c2a381348243000407283a901ca1d8409080e500020e841238025011200ec1c081b1077220b4af881428363091c01d8e5503610486072812101dd049e072802501d2028c0448126848f091c5858bb0848f56ac5d8416d8146022422841438002128c57e84ae824f53e499d833b14862312072d42101ca091c0a182e31f16091c16c80a31e723e640938e90828709240b684a317fa091c07482d9014602240a1833b1f120fa41ef829916a9092604580e8848f05b4051808922f2052a0b6c16d01de03c404a423f900a451a0c4c035031220f445b8dc7083e3fba11dc019278508660228218846b02c4a06821b0c4e22c445a90eb124a116c8888dbc843310ac031964a841f101492785a2840b0064177405d840a004c02e420580ba006484a405d8432092c10782050032534c25e801b09465044afb8803010e155c15382a5228e1b7402e42198d16092a107c0191006487c00d84a32822083c00c95f706a5083e00c84a301a2021c29b8803243e2c1c09f848d17620e1451340878032021a0b0d32d1fe501661f9914311d61a742fd8059251a4eb443180c502c220520cfc1b90332067a103c6f7067907d600c93ba838b3fbc7f887911fd1050e7c58f971f32050c74841b18146022417f4127824e53720d3c51f12b1045e00c80e5022d069600c94d2832f344c0cb8a7e8333113c226813e832f30e44c141918066180a0bac04107a9013626e804c82df0064193415182ea05169978a92827f006435f410380324a62033c2df061100e633580198b82008c00c801b288623c40128103091a207cb1a8aad256e00e430d844f063a019c28992db033e577a01cc10302de04fca10848d02a2128c01284512c3600e4b8b413f8046006400d88f10b7a2ab41a54019a84204fc3578019020612340a88451028a02940c840198046040c2468025038a00620c8c4a3020612340a8813f0d5e114401c87cf03ea008c34180fb0a06064447881971c820d920cbd1630e8a58020c8c4a3020612340a8813f0d5e114401c87cf03ea2e2c9c496ac827f040c246813f2576200c0128094827f040c2468151027e50840a2413f804604fca2188f1298a040c2468191004a16d467182c8827f040c011848d1006) (ReplayFast.packedGroup 6 0x1dc663801f017632ec003805902b901de02c85010279016616c80e5003e02ec65d8109198605540048293138627140628901120e42e48c7931d005601dc037810500e211140898cc700b2308c042836b0f91021600f89c51386330c072829302aa02ec65d810905b203144808905120e42e498e918f005601dc037810500e200242228113198e016461186890c36069466481f501a2222c62883a5233e2edc4ec82c31542068c1378267068a0dca02cc8d322864bdc34e92c1015e0ad402c808506ee0e92089ccc300ee04140628905108a13ec65f8007035659bc62840c581ca330c0aa942502f901de0e382d9003e02ec65d80e5198605544e189c50a0213f40038cc7197e1fdca128719111a2414480890711de450c85c931d005601dc61192f70d3a02bc02881af0edd01de2808cc709fa32fc38c80e51986001c00f861b05261a240d28ddb1991007e00f800709fa04d200fc0e51986055466287fb052615f409e890d003e044c663401f820a05fc65f81ab198603940aa8cc50ff60a4c2be8907217224044698905112223bc422813d05b203149dc81ad190a4d24b758d370a86014400f825300ee055c98e82bb24e506b609e80c51846039466181550b2e06e20bfc13d020a031461180e51986055400480ef26de165c15a8c85269213ec663413d851204140728cc30526055409e8cbb231e42e4483915d02fb331c0728cc302aa0a4c97e898d0aee3314664853703f61ecc3ba8674827b330c0728105017633140aa828905264bf401c890504ba44e2089c113077206e2089c0c5184611a42cb82d909f632fc0728cc3052633141dc92fd120a23bc44a80c5190a4acc129837e818b0ee466280e51986270c4e281b1020a19e408383f305264bf401c96951a9253641158901121a01c403b914322e2255431480af018a08040be92e6818b04f40628db10226218a0bec107035900c60bf81c902fa00c406241b1998a19e4072810719861fec1dc8293138627140e392fd00725a546a494d90456240497185a92286225c8b889550ba205a60288168835b07f40fc824282d318a4057802b01021dbc40e882121ca216c071834f05f5057666187f701ca223414480e518a21bec661829309fa32fc7368155953602ec1c64135998632fc072829318a2140466386fb026a32ec05d83b91cd904d60728491197e0a4caf28c50823b17ac10741158b8a0d8a088c3910176231206cc38517f5035ea93815d09ba4eaa04ecea506da3a1a02fc01b0092200400296308093004ca10870900920ac404e805f0e0e20043a48ac301ae1ed42b7811c81af1d6c384801b013a0124158822708a22b9c4714049800a200402f8707002e0124022875b000e1ed43ba84c702d1027604e895927ba017c003801b09f61404b55819b01d9027622687090e0e2a24556811480bf14040aa850100be04d400d87cb01b2001c0c087070e1208fc5568e73151219c429b86ed0e721e1404e83d907c60f34aa981110aee2414480884511de23a446988f5130e25a427084df094e035c6168c1b1832309417289e308a6108c95f93a1185607fc61440d7820e15dc48390b91202450c4aa832f2e220bcc06880d70306569c5fe81ad0375044606c87850dda006c0038537047e19c43848707151239cc556813500be02741ec8cc2813b1f2c0c096dd013a2d4c5948c3916f20f0c3fe9691271e1aa42188077105d02760c08577120a240448388e911a642e42708963169a2d54591833921e64c74b4a81c080bf04d406c87070e1208fc5568e73151219c429b800700361bb402f82472dba258c0b6405f8f9606041ec8121055a554c1d882e905ce1fec2bb910b02222414480824908ee23a4469842309be11d42538453257e4e8404e805e826b036400d81cd03620f6409a41cd8e0e1c2411f8aad1ce62a24338853700361ce457781cd157a2afc5598abb052615dc3fd82c5143e5364083847725c600ac8d585a91095073606c83d90e0e1c2411f8aad15d60a1406c83cd07c60f643838709047e2ab45448aef1ce614dc0fb40d98e0e1c2411f8aad1ce62a243388537000e006c39c80d9156a0cf456c8ac915a60a14083849315ae1feca6d82c5143e4c0442584770b5215ca06cc7070e1208fc5568e731512006c06c824d166e2c845988493166a006c126898b13120c2c1d18b2c81b3097c3838709047e2ab4544853713e223fc3848707047e2a245568007003639cc33886ed0e72073416c89f1050605fc29b878507061feca708bdf039e096c47380d9081a160c3c74383850631bc60a8c59151a0e0c45192608707450c46988eb11ea45c44f182f3084652f4580838318fa4e840ff8c7a839b1c243838a89155a27c4003817f1ce619c429b86ed0e720eec5cc81cd18b10eee141817f0aee1feca7081cf1202239c03b807b22862e240c1895483ef2ba409a8acb12f225ec56f87fb03ed08fe3d1895883ef07dc2bd41fb8e0e1c2455681fb047d0e8e00d882d212d01361b8804c847f006411f410d8c6e043209cc69702710dc601a837081071bb404143978032489a1c5c0251f750dae429834286b3006490f434d80321af21a1c01925d509d6012879e84cb099413a4341803236ba187c0192bed010e2d9804285b70b6c1a141b3882a06ca185d69507150bfe2d48bc681a701dc069407f805e)))) (q (q (ReplayFast.packedGroup 6 0x5b3c45d88251162431404a84051d4600b470880711e920a7c0288183095636c423c8047060a1fd41bb871b0652041c76581c90396024439f8055101225247b180b701cd01c67cc86ed2842549403d8fbb1e065b3c45d8831104a0254751802d00ce0b7c2f68f8502c23b2c44e82a302ae0c4c038808100165a047d540719162202c04a94211f761014781807b1d4600b4038805bacee20247b1843b00b50256a108fbb1f323c0c04a806705be3e140578ecb062202ee7f983711f5502be7cc807b1d46508404a80671f0a0b7c7dd8f031c2202bc0b08313068e08a47d540af86e2043a04ad4212a4a01ec2f48fbb1d463d2401d91cc812305640ab8fe522363e1203dc07b009e0bac7cc407b83e63e6202ec2751f31016e0588fd31c923f22023c5d1025204b4097802b00a20a7c70895251f7610145e4894f2d9225fc3fa88b1218a36c415e81a923da24c449b889101ce4da40af9498807f13f4a644027a70e09da00cc865028a017c46140018332016c023880500ba1d841a6868706b21d6c01f80070122009c00080191c8a4cac06b4047807e01744a9813f091a011c03d8d1301760a6401f8bfb027e12346768109012a0e5c00f95671a2a0a44b0f83df020a13f46808207000d025614c803b056a04fc2468c330d3a21f48a18839114602540d180d903ad02565fd801b1a2a25f400f407b80022ec409f848d008f270400f403f807e001c02e80bb003e033c00d81a30002011c0d283972d5219c414c8bb11866319401d83d92c1100fe01f807b0a02523c387855f07263fb203dc03f0176017401380df052e018c02392170cc2140427e801f138255c40038d1305322694680403f80ba00041d48105003e0c4c04a805d007e009c0008761027e12344e083b500f63a0a04ac05d00020ea43b081e280f7006434b8ea31d32064474a405d803e017437294210782123401f80270002006403d844b012a573c0d2834d1f1e3e2c75d8f991f2e3e3457189c1100a189c81f85cf0532275c6898d15041e1bbcac340958782112ca10805d03ea1b941e0848d000202bc3e786850d121a0c0df80bd012a09f499f81da812b025456040bd800e0cfc10c811522c502bea10805d03ea0f042468001034a0d3440281d9012a13f495684c5000e552c10c9162812b007c082921b13820a6203dc43b0781017622683c0807f02ec00088cf007e55da02dc44703c500fe0b78027804e113402d813e804f00fc067807b00ba000409f848d004e02ec082801f1382345414c8d13076a23b4676407b807e07c40f0807b00820e2203dc13f2842009c01f81e103da01ec0008167012a293c64a820d09d6047a04ac0bb012a000489d85930e4d025601f813f00ba07b427f85550a6e09bc0f080bb0002059c04a821b004e508424681f100f60c3c0fa9491067e079407f87eb1af20f240ca96730aea243445680af224a3142057c6fb113e3e1a04accf11b4e13fcb30855480f701740f4403f8782123401f805d00023a4403d8f9504d204144e083b480f70f04246803f000214dcad1810524360e8201fc07b007e474c057805d012902be000819f052e30dc372407b8d1234cc03d80011b8a080c92f407b80c60d6a036cadb069601ec5cd40018c36040c246830f03ea000402e802700da02bc0cc817101820c7c04682b51a5a1c3c119843b0a060f74b538b3d20e22b32057c00100ba186c18780fb0726157c18f804101ee02fc1df82d680db040c000802701820c7c02082df00da03dc05f80bd0876293c646406d8d2e0b640578103091a0004068805d004e006404682eb2842030416f870f0962086c30d830f063e34b40368537087603ac020810d074a071c11e8a4f0202455405d83b706ba35e4043977b2ce6065409b8d8a80db186c187800101820c7c69680eb0206009c16f804105d6023427f97090876043403686630749000630d80010032039400f80af2a4a0d0c3f58341072e040c24682d90d2e10ec06390d3010e04042fb89c11232247414c8d151a26319440588b92c3a56249f38d6d1f5d031e081843b01ca0b7c09e40878ba218ba000c103088a02ec000817d02ba021c00a80cb018e0acc52785930b8a117c654817e810f057400080872a9a1184231823b0b261c34979817f93b6001a0aec15d0001043616f861b03ea0e64bb789f90a06453c27c4087800205f430d81a50d0e553406381f50206200c086801b149e0a7413f843b040a1d6c9fa82652b950006081843b02fa186c000801f010e081400385370036068c5fb904907b227ca000c6970c36066416c817f0d2e186c0cc830f05b200040c79289276100060be861b061e524c07a86970aaa14dc00c8007015e54940be82d919de06ac082800107361d6c28a904900ca2cac15c88ae8003040c2468697017602bc003801f07421fa41e389c10002344c6198ced1ade088c33f88a310ba266a0d5cd8102f905fe2af8393031d05f6081843b284204f20aec0192e5d05565f886f9046104f630d82d90d2e049209ac68d1281044e06180f681cb111408140af8176186c02382a90c3602bc00c8ea11d9200ac7f794211f7216c420d88b5124a1a5c05d967f1ec2233c7e887e1018b55647d440afa842030430d80190d2e0c4c18f8fb91fde3a847b0802f12ad021612a886080ef3e2c2248e9080b30e2c6b68fee803f) (q (ReplayFast.packedGroup 6 0x194a038ecc805300a4019802f05560194741404b8dda00ec03382b505b20024012804722da22c445d88b511be20c449280bd00963a8416e962f1f0621a407a808d1c8a22847f18ec906261344a33940f1bb2145c329404b804a011c004916d116a2494376841508a200ec03382d900960c4c03c917904ae0f140978e7108d239948b1839c8097087432985830df21c5a020cba91786561c14640198036010402487ad0f521e8c05b804b023e4cbc29085c500321c4436f805c823f117408bc0f7001101764b797212aaa0174004400180020a0208ac0011765044e0008bfc8223000417c410f80020e52086c00115f904260008488820700041d740ff80021f4a07cc00113a903de000838081df00041be40ed80022582075c00128a503a6000862a81cf00041a940e58002201a06fc001060d03660008cb481af00045bc40cf80020b22065c001051d03260008ce0818f00040a140c38002320a060c001192502fe0008c34817b000463340bb80023442020c041022502de3d480b70092051205bc00108f603ba04ecff10f263ea203fc6a1008d000e02380352d1201cc1b680671d6602dc7758f010006112404e82110815000e01a836d2d1202dc780807300ce3bac2e8829f008e3acc18d803b1b2a1e4c2d78cef1dea02ec202841b27f25b24378873d0e760bfc8d788b11176189405092af218a20c443f809d00fe11e48b8800280ff011c01a8073010602741b680671d663bac1128221057e02dc78085d10422002403f803b088a02ee5e48ef480ff3c0401a86fb00fd02de176917d016d01fe03f821108163bd200bd6890b7600944a982ed113600d405b836d12a60c4c1ea801700e6019c13a82ed05e63e7479d971d21e222c440580bb017a5a147d084411702479205ec0350de609d42d78645090e11048f240bb800200d487888b5124a22dc49688b1218a202c6d2836d1d2637b42d78a510ca6160c2c586250c461bfc39c87f504d60b541b085d906ee47948cc950d222e4bdc38c82d2816f00d413a85af12a60c4c1ea8029002a01cc03381751b4a17a477a8e871d663bac2d18051116222ec45b88b510162094418892d124a3bcc87f88770f26160c2c586210c46189c77c80b700fa000c14183ef2b6602ec35180bd1a0a5afc8b140bd8002369474382ed0bd21ce487382d527ca17648f240bba9c20a6205bcef91d6617a401a812f02520c6421e8b8f23ca1bfca8687f5027502ce2e890c5109236c41608fb4806b02cc7de80b71fe216b47828035080a02ecb4480731f5a00940338345008e3d2c14f80bd00ca010492483751d4a3f540289713036625fc458828b02f6060440480b900fd02f60238ff11e0a3ef401a85d10b5a3b342d1831b0452389c0c188b1116a511434c90c501c6002c00780a9016202ac6368f6504f63f54197863f171e21e46fb8188817701cc05b803b00ce5a2205bc0b704ea5a2205bc0b30b76369405b81a106261c9c7668ea51f7a3c142d188bb10623eb4114844b1bb2002205bc2ed2d1102ce2238ff11e0a11248be88bd1d4a0b64032802d088a00245d68117008e0a6c350906b08723f2a057c0132d110256000838681230004077407b8b6243ec20f4073ae8603e40b98f8680cb0c7c192808d0626011c03d878500ca3bcc7aa86292842391c7ce4065863e01cc03d8065003620b203dc31f0122025403d826d0ab101ee03d8073012208f42aa85c511865a5c36e82ae812b01cca058007011a3bcc7ce84d305c23e92048c073000e0234a10809080f701cc0ed8007064a011c2e2831f00820234189923d00f6024617080ec80f7030c29b8555050e03dc2828519043612dc04a809100f60eb40574095812a3d5a057c001194d02460578f7680f701ec04a8091075a02be7bf84d31ddd024622980d1012102567ae84d31dd9024665280e905ca287c650925d183901ee7ab8df31dea3ddc7da90030c520d9c1d686d704e60fac6b988851106004c3fe883f11ca4304afe84bf09720bec35080b70166377cb39406580be17140324073800e01cca10831f011a5c748b18b0100361982039c007063e02344f0971d04c6458a038c2c70b4901968c1871080b70004a788005011a00242dd844100260c9c03282a10002011410c83810426016a032c00102f2140427d805f003e041414087d303a1017675b811080b712140b580c880b3000421d80ef1f5e11a4225824e808f011c03d8ea2808f016c02c923700b601642e2804728323e6202cc0731f0a01c439c805b00ba3fcc7cc81ed01ea3f940b1942100b2011c45882df11020e9c1bb806508ad011e02e803b1e92016c0468ecb1fde3eeca928047239901ce10c805a80e33e64a108fbb00b60234765802b008a01747f780711fe648e42c382d903063d22038d42100ba3fbc7dd8d6d1166246c45b892d2a4a016c2e58f4900ce3e1436780f51fca1344380806586d23eaa02dcf9900b609d47f7405b812a5084a92807b0bd23eec2028f991e063a8c01696cf1162431402d806500e23e140338f4900760a7c02881831b6211e402393b706ee0ca40838ecb0396024402a814d101202dc7b14071a8423eec78180bb00b75084a92807b1f763c0cb6788b1101602542028f991d4600b403882d9028201cc18880671d9622747c282a302ae016a038c6ed2842549403d8fbb1e06) (ReplayFast.packedGroup 6 0x17a4038841d1166246c18980470c96027c924800b08760134033803b00aa432c79f404d8c9619242d6841d1162202c45d840500ba024c03682a3009a3a94782803502ae03b406580d32451013615185ad0d9e083c2e78ef7009a3a5a036ce8f1ef224d4234809080d301f4a10803119de16b401685e900e210744588881062601a416c8355007642341898f2f06ee00b4027807d00ce01b47438ea51b0a3a3a036c05d00e601b2049ceb31d9a3a0c0268eb880e35c5c0498025008d01a60348005284200c46778047002a22bc84686470b5a00c403e802d00ba0c4c16f8067161226745da8035078a1bc408e40698062015479c8eb5004a011c18d8f3a80ab17a4a10803119de0c4cb64805524924ca4226972680ab01f4a10803119de5b240c187f50ba20a7c2d6841d1176210445890c50bd21014016805d0052001421d8047004e191c34c871b10b601540388ea5006a01a4766873f08f2072c0e4810b12960f5cadb40718e360fc436586cf0de2046c6fb80ec80ab011c038803186264ffc023807d284200b402e80311dea3ef47ce836d021100c601880a105be0c4c92491770b76164c16c93ff008e01f405580a71d0e3c047758b1500a2051c636832900a902ae1898ea51fe23d2c7d68051028e31b418b832911b23d92053d0f11166246c45884050062028416f831322ee16ec16c93ff008e00b402e837902120db47d48f3b1eaa17446c486f1075502869ff809f808e01f4016805d1f363e24b44879301860d2c640834918a101f6002802d00ba0c4ca7580150e1d00b618988bd005a0c4c00294eb265a0b64a8c8047038e423416f80a1244616c44bf80511e760c6c75a402d862600b40529174805b50841058005014e13f41898953001610ec1e581c726a202ac023829b013e14140168ea51f7a00d47e58f8700a6055c0c689db1faa5c4c4bf88b105b243ac01889a31d9900b618984fd014e027c0028953001610ec1e581c726a202ac2468047053602cc5958f771d2a3ebc15186cf02ae00b420380530b9e001caeb960113b614747d88a4f0c4e040442c888710822094008818700fa035405c83d1109d02ce26e80068157011c189895305363a1c77a8f051dde3bdc20282a30d9e173c0039163013e276c77c846d129d029e0028047038e3bc47cd8f8b0b5e1f7c7b9833f1f265a24ae040719de60c6c7594015814e0c4c75b85c50ea6004c3ad9519265a0acc17880152a8a2564432863d00e21a9a053c04728420c4c2808007012618740d0405b8896016a04ec4691ce1024e321809306263adc0508443089a18e408b40938c86488c01780a709ae134404e805d00de0864022829b01563af47638ec52ade024c1e940ab8c863adc1898681080a0c6c0888fa11eea3ea42d1862701620a8c36788bb1172215c41885cf01ba3e7c21d907c814f3b3418d8fac81433a0c18d8e9280eb0b7c16d8eea80c304bc063405d80ba0014189975700ba01d40db405d8036017418980fb000a17141598015265a546475b87a900924cbc0a28711061a004c19a86df1e9e2b1a02ec01b0626018407d819b088a017410a800680bb0174189801b04b1027610a831b2e390186004809500bb017400d832c80bb0174778801b004a01740238061013a038458a409d804a000c7794061804a01740308ef280eb0c4c0cb4061808e0c6c58a8d911d65017600d819a809705a4198403180ca45e2014c03b00160024178811500524754045402980160bc401490af022a002400280470d423ee42d8804a8053002c178811500120194a1080290d42008c0234029862604547dc80230061002e00580290087508474a4029804a011c00480290d4216a4005804305b200ec8be806708a2395402e8ebf0d6a04d40658f5700c20c4c17e8f9d01be0f341e7892880c345f4722932d1655017603280fc8087009402385a900121a8408a82df00865084032808d1e7a044ca7591771dea436c8e58fbd0b262464194888111b23d5c17a80b30325010e012804700121a8408a82df28423cf41088ebe8053002ca108fb88017009402380090b6200a4030800b1d42253c45888810086012c16f805d0229010e0048025008e16c44a788b7125a22ec420802f1c121054a75808d01fa3fc41048f011e8e47349db813102560724021869b0d463ea41b6821f0f26128405386cb0d920282021c08d1e0210541048ff1004a011c7d4809d06da010a005c009004a011c350811505be002ca75808d00ea3a2c72d8e8680eb00bc25588af1e961e4c79d400b80121a842d880751ada00bc25588bb116622bc75a8831123604bc2bf8e770936032c005919f056d018601280470b62002418980650062045416f804b00c201d674596cb1d05018601784330b0638aa025cea11d9213a47a34031808e16c400486a1045a3b2441d86e71b1900a601280470b62101400482d900760ad4033802922da22c445d88811062012c350822d2132382416e82a310ce017418980651d922d1c6ec8d8d038e01d410d8283015600c40cd806080bb019c01280092132011c35080791e5e4cb403083771b0a3fc2025c2d9005200ec025805d00f24cb48bc80351d4a2eb4065405d85b200a40258025008e00248b688b5124a22ec41885b10626019410e86530b061e1402e94071fe23a9438b8bad1bb2126c8cf80ca80bb))) (q (ReplayFast.packedGroup 6 0x1d0c5bd402f800e0604082402d82da2decac38b768043054c1b2810d06922a6200ec0bb0be6344a00bc4450015004e009844723fa005c0264005806219e401080a507e6018c14b84fd19620014026802d0ffa007417182cd0296449439188a71146224401e9543253e1d94a968302803b0294026829700c632c427e801d04f20b448bf801b0495007627e802f0036013400e80a30df20bda017c04d00c644944538945006600bc1bd90dc8067449445388911b06020c94f402d9986092409380f10ff61c6c016894329da006c044402d911e00f4aa1929f0eca54b4180400589fa00c40028cc3009a006c015c4950526041c33c96130456536403780391a92241448085a9005622448a189550ba20144040881d104a4394862891f291636c42fc83b32a86335a002c031000a008c027938e8043045400f833b06922ec2002c015170a1404016801500420014023801b162e05940188033073204e427e800f007e0c8c5f58c0b18063024ac386ed28425c5a01fc03f00820c72019c043020e01340228495069208ac0a489a1133e2f9c2a38032808b2fac6058bd918061c6c02f4043863a0c8c020d7690665008601680150a0201340108bf106560d24606402189fa008418e8323061245fc1384021804213f402083db0085010666184950081010eb0592b517f501066618bef0526055201fc49525560152019c1070cf245bca6d82c5120216a42f59143112e012c8b84031803e02fc619834905dd00be14a80050e3638a402e80568053003c7784025968e22ea010d567021e098466e401d846e0482008cbb5003e27045d386fb0081003e0088029000a08e400780290f0a0094022800100b6171491c96a50e1e230c0ce825105e202443a98021003a06f41f08864801f00a40468001001e00440028009008e01fc06394b50f2e41f2014d421011a000400780150052001400480472a4a01fc06386530d6a249c45c80788053011421d8005005202449ef804502d6494c06d8011002a07740f3803f1882149c10b8401006e11fa014c025007610ec0128f8d000a011c0078001011a009421d80112a4a00a434c869f00b600546f38f951d763e2c7c9824515c6132c6b6840d08a6139445888bb0c4a18a440588df106202647a9893511ae0334234927308cd00a600a8653124e22e403c8f8a804b03d45fb80110002016c0058445062a001a007c001005e123402d8ea100223fa4704801502f202342228ec91f7200ac014802517ee03d40238b11038a3fc40268fe3062a107c03d914b0d9a22c445b86250c46237c496878b0fea06d4355871912624f8425a888b001e08bc1b7402980b63e5a008c05b002a00140238001011a0864008800b001200a401880710b52001c019841500f2114445988b500d6246c49286530ca2160c2fa85f70dee0b6491c80851d4a2eb404e40338066508475f40338002010c038806080630044000802f80b6002c7cb4011a84208640468001000a011c02d801500223a847dc8ec91f0600bc2d88079006622c47e8880b087602441de80071f8e11a423d8fe309a2014c2148ff1059617242e281510e921d4c05480ac80230014a109525043202340228001008e10ec00880912d6a0ef423d847d188201dc74a8ebf00b23e7401588c101c63d5ca4f81772e42598c0188241105901de048847b08d2001c00294212a4a00040238079116222d440580771d2e3a742e7842709a2138c7528503016e069a03bc09108f611a4003800528425494023802f126a3e7c7e18ec101c613447ac8fcb019a171405b81a7023100460029525011a00040238351002201f403c88b100ee202c74c89351f7d01f67d88e951d7e3ebc31380b1059d00461a880052a4a08640468001008e005403e8df31f623a5475f8faf1eee189c01580b10b9e014c23884730546022c4138921293650348818655025a086c34f87850ab214144d188d12192004442b815f02b61b54368814e81170a8c02985cf1016216c16593e70d8e3ed427191b480fb02340008005008e01e403b807d1faa2fdc7c7407d84323dec7d08369009901e62d1894f1d0501de00280470c4e08640468001002a22c445a880b124a36f43c280331d063ae476082a30b9e4f9c42d84e30d8e1b3c36b88c3236a3b9a019c8bb106200cc11a4071800a01fa037c6132c2501b6036838f0dfa3532036c6f90df634f2034c16516a62d5c7368b5080bf1bec714404d809a001a02ec5371215015633c887d126e255435582b50bd20004178404d98ca3144026809512c5013602681a300361842027c2f3006d0136632976918a100ee0008e90806f01941934031808a1a4c091936f095a2ee4796402d802a044a000c02d05d6001401682d9055200042218449089e022c092402d809e4a8c154800103d6026c04781ef000e02547788185228a068a000c44d001200040c582eb01dd000601b800103be07bc032832080030004073844f00de041407b846927fe034400f87e901d60e7cb488077207e229c45596cf108a242445981d5000e236c12e84d90af204cc24b400189f61404000806f020a007c3f490ad00be03fa00ac02d011a001400a81ed21190056189802d011a001400a8045211a01e4b258f4e805b50840188005244600c40028313005a027c4a980c4805b0014034807d284200c467785ad005a) (q (ReplayFast.packedGroup 4 0x2d436f8548800b07c400784fd00120b7c1cc8001009a0b6403281c70016123422280070036485c0f48035003a00140064007801e0194000800b087612340f084fd00120b7c15282a70022001c37681d3016a00b436d83ef00321f0c2ab40078002002c007848d009a00d40d1801f000e5aa437d8d12803b001caeb91630df6129c0e180c115f20362008c001001612340f8800f09fa00241cc804d05b201940e3802301ca07a401a803f00da004400e802b007a00dc0188072803b0d5c078401181d20322006c039012100260008033046600cc0328001038e008c18984fd001a45f401d8f991f2e3aec0088f8b0b520024012894e801b00cc0328001038e008c189800f1de200ec00f8f991f2e3aec2d4801d2e4e0024acb8007001a5da4067401d9f2e00ec00f848d087611144e08f8d1f16014c00e897e8067007c0328001004601340198063003607a401fc00b000600d4246909700d900ce000800b22fa01340328001038e008c18984fd00230594007843b091a007c023801119de03e40038e871e023bdc7598ef5115603cc02985a311ae4fe445888b513de189c4058925025224d49438652805b00cc0168068800b0ca40024031866e00c201ec705006100e69b78030806727040344011803e059407c848d13820044003818501ae) (ReplayFast.packedGroup 3 0x400a810280030004001804d001e02ba001c0130003003c0268001000a000c02485c5012e1522001c0012d120132000c0050eb6008c002942100ca013400187390002019c0394001800239aa002c007000a05e40144005809a001c002802f1de1001e007800507520a9c1af800727223d3a003c00b0036019400283a9000e008c023829b00420022005c005009a0ea41af806500020b641d28377000e008c023870f053600d40018009001610ec7d480871f3a43c445890c5004e3cea004ccef00023a1c7808eb31dea01d42d140078002005a002c00f000a0024153804d2d12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35481 : (runProg 6 (evenMask 217) (s35481,get4 s35481 0) p35481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h82 h88 h90 h94 h96 h100 h102 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3291 127),(R Z7586 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z630 15),Z4708,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),(R (R Z5389 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2679 100),(R (R Z6378 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3553,Z7807,(R Z165 u36 36)⟩,⟨Z758,(R (R Z4873 u38 38) u102 102),Z758,Z758⟩,⟨Z2019,(R (R Z5583 u90 90) u112 112),Z2019,Z2019⟩,⟨Z2829,Z6712,Z2829,Z2829⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1053,(R Z5043 u112 112),Z1053,Z1053⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z2989,(R (R Z7092 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4096 u106 106),Z475,Z475⟩,⟨Z1369,(R Z5194 u90 90),Z1369,Z1369⟩,⟨(R u49 Z2510 49),Z6032,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3166 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R Z7657 u28 28),(R u65 Z28 65)⟩,⟨Z679,(R Z4764 u112 112),Z679,Z679⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5450 u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,Z6424,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z185 100),Z3613,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4893,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2066,(R (R Z5672 u38 38) u102 102),Z2066,Z2066⟩,⟨Z2871,(R (R Z6803 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z1109 82),(R Z5088 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2330,(R (R Z5819 u106 106) u112 112),Z2330,Z2330⟩,⟨(R u63 Z3036 63),(R Z7126 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4271 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5251 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3208,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3420,(R Z7686 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z710,(R (R (R Z4817 u38 38) u90 90) u102 102),Z710,Z710⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5517 u90 90) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,(R Z6512 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z943,(R (R Z4928 u38 38) u102 102),Z943,Z943⟩,⟨(R Z2130 u106 106),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2909 u88 88),(R (R Z6950 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨(R Z1180 u88 88),(R (R Z5129 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2355,(R Z5851 u106 106),Z2355,Z2355⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7313 u24 24) u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5297 u106 106),Z1499,Z1499⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6264,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3237 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7732 u94 94),(R u65 Z118 65)⟩,⟨(R u15 Z741 15),Z4846,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,Z6588,Z2792,Z2792⟩⟩,⟨⟨(R Z271 u38 38),Z3699,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z999 82),(R Z4998 u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2162 u44 44),(R Z5750 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6988 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5160 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨(R u108 Z3117 108),(R (R Z7408 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4620 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1516,Z5361,Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z6348,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3259 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R (R Z7633 u28 28) u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z646 79),Z4724,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5404 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),(R (R Z6389 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z173,Z3564,Z7850,Z173⟩,⟨(R u15 Z762 15),Z4877,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2028,(R Z5605 u96 96),Z2028,Z2028⟩,⟨(R u127 Z2841 127),(R Z6737 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1070 u81 81),(R Z5062 u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2301,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2301,Z2301⟩,⟨Z3002,Z7100,Z3002,Z3002⟩⟩,⟨⟨Z481,(R Z4133 u90 90),Z481,Z481⟩,⟨Z1376,(R Z5208 u90 90),Z1376,Z1376⟩,⟨(R u49 Z2517 49),(R Z6056 u28 28),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3184,(R (R (R (R Z7501 u24 24) u28 28) u88 88) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3373,(R Z7663 u28 28),Z35⟩,⟨Z688,(R Z4780 u112 112),Z688,Z688⟩,⟨(R Z1788 u36 36),(R Z5458 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6450 u28 28) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3617,Z194,Z194⟩,⟨(R u82 Z906 82),(R Z4899 u112 112),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2084,(R (R Z5678 u38 38) u102 102),Z2084,Z2084⟩,⟨(R Z2883 u24 24),(R Z6822 u28 28),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1129,(R Z5098 u112 112),Z1129,Z1129⟩,⟨Z2340,(R Z5833 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3050 127),Z7136,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4356 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5264 u96 96) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3215,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3437,(R Z7695 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z719,(R Z4823 u90 90),Z719,Z719⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5525 u90 90) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2762,(R Z6528 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3661,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z951,(R Z4952 u90 90),Z951,Z951⟩,⟨Z2135,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2135,Z2135⟩,⟨(R u49 Z2914 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨Z1238,Z5137,Z1238,Z1238⟩,⟨Z2364,(R Z5869 u112 112),Z2364,Z2364⟩,⟨(R u108 Z3100 108),(R (R Z7318 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z567,(R (R Z4592 u38 38) u102 102),Z567,Z567⟩,⟨Z1504,(R (R Z5318 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2594,Z6288,Z2594,Z2594⟩,⟨(R u63 Z3247 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3514,Z7747,(R u65 Z129 65)⟩,⟨(R u79 Z745 79),(R (R Z4852 u96 96) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨(R Z2802 u102 102),Z6608,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z276,Z3710,Z276,Z276⟩,⟨Z1006,(R (R Z5008 u96 96) u112 112),Z1006,Z1006⟩,⟨(R Z2210 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2958 113),Z7031,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1295,(R (R Z5164 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5976 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),(R Z7436 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z605,Z4632,Z605,Z605⟩,⟨Z1520,(R Z5367 u96 96),Z1520,Z1520⟩,⟨Z2647,(R (R (R Z6354 u24 24) u28 28) u88 88),Z2647,Z2647⟩,⟨(R u127 Z3263 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R (R Z7639 u28 28) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z657 79),(R Z4744 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2687 100),(R (R Z6393 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3575,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u15 Z766 15),Z4882,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,(R (R Z5634 u106 106) u112 112),Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R (R (R Z6794 u24 24) u28 28) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1075 u81 81),(R Z5074 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2313,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2313,Z2313⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7111 u28 28),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z485,Z4172,Z485,Z485⟩,⟨Z1389,(R Z5223 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6100,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3194,(R (R (R Z7505 u24 24) u28 28) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z7669 u28 28),(R u1 Z40 1)⟩,⟨Z692,(R Z4792 u106 106),Z692,Z692⟩,⟨(R u100 Z1798 100),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),(R Z6464 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4905,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2096,(R Z5702 u112 112),Z2096,Z2096⟩,⟨Z2888,(R Z6836 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z371,Z3828,Z371,Z371⟩,⟨(R Z1154 u24 24),(R Z5107 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,(R (R Z5839 u106 106) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3061 127),Z7167,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4436 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2547 49),Z6236,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3225 u94 94),(R (R Z7523 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R Z7708 u94 94),(R u1 Z91 1)⟩,⟨(R Z723 u94 94),(R Z4831 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1867 100),(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2776 u38 38),Z6540,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨(R Z965 u81 81),(R (R (R Z4970 u38 38) u90 90) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2144,(R (R Z5737 u96 96) u106 106),Z2144,Z2144⟩,⟨(R u49 Z2927 49),(R (R Z6971 u28 28) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3873,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1259,(R Z5142 u96 96),Z1259,Z1259⟩,⟨(R Z2374 u38 38),Z5874,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3108,(R Z7349 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4597 u38 38) u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1508,(R (R Z5333 u90 90) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z6304 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3251 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z146,Z3524,Z7763,Z146⟩,⟨(R u79 Z749 79),(R Z4856 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,(R Z5563 u90 90),Z1989,Z1989⟩,⟨Z2806,Z6632,Z2806,Z2806⟩⟩,⟨⟨Z287,Z3722,Z287,Z287⟩,⟨(R Z1021 u88 88),(R (R (R Z5022 u38 38) u102 102) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2218 108),(R (R Z5794 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2969,(R (R (R Z7083 u24 24) u28 28) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1310 u18 18) u28 28),(R Z5175 u106 106),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2468,(R Z5988 u94 94),Z2468,Z2468⟩,⟨(R u127 Z3151 127),Z7483,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4652 u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5372 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2658,Z2658⟩,⟨(R u63 Z3267 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R Z7645 u28 28),(R u65 Z23 65)⟩,⟨Z669,(R Z4757 u96 96),Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5432 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2691,(R (R Z6400 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z181,Z3591,Z181,Z181⟩,⟨(R u79 Z786 79),(R Z4886 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5659 u96 96) u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2860,(R (R Z6798 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1086,(R Z5081 u106 106),Z1086,Z1086⟩,⟨Z2326,(R (R Z5815 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u63 Z3024 63),(R Z7117 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4225 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1428,(R (R Z5231 u90 90) u112 112),Z1428,Z1428⟩,⟨(R u113 Z2530 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3198,(R (R (R Z7510 u24 24) u28 28) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R Z7677 u28 28),(R u65 Z63 65)⟩,⟨Z702,Z4798,Z702,Z702⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5484 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2739 113),(R Z6488 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3639,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z934,(R (R Z4912 u38 38) u102 102),Z934,Z934⟩,⟨Z2109,Z5707,Z2109,Z2109⟩,⟨Z2899,(R (R Z6946 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z378 u24 24),Z3832,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1174,(R Z5114 u90 90),Z1174,Z1174⟩,⟨Z2349,(R (R Z5847 u106 106) u112 112),Z2349,Z2349⟩,⟨Z3071,(R (R (R Z7308 u24 24) u28 28) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),(R Z4456 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1494 u94 94),(R Z5285 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6248 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3229 u94 94),(R (R Z7528 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7727 u94 94),(R u1 Z104 1)⟩,⟨(R u15 Z731 15),Z4837,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5538 u90 90) u96 96) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,Z6564,Z2781,Z2781⟩⟩,⟨⟨Z261,Z3688,Z261,Z261⟩,⟨Z970,(R Z4976 u90 90),Z970,Z970⟩,⟨Z2154,(R (R Z5743 u96 96) u112 112),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6975 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R Z5147 u96 96),Z1277,Z1277⟩,⟨(R (R Z2397 u106 106) u112 112),Z5922,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3112,(R (R Z7402 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z593,(R (R (R Z4608 u38 38) u102 102) u112 112),Z593,Z593⟩,⟨Z1512,(R Z5348 u112 112),Z1512,Z1512⟩,⟨(R u113 Z2623 113),Z6320,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3255 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z153,Z3539,Z7768,Z153⟩,⟨(R u79 Z753 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2003,(R (R Z5571 u90 90) u106 106),Z2003,Z2003⟩,⟨(R u63 Z2815 63),Z6668,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3739,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1046,(R Z5037 u106 106),Z1046,Z1046⟩,⟨Z2241,(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),Z2241,Z2241⟩,⟨Z2978,(R (R Z7087 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z459,(R Z4077 u96 96),Z459,Z459⟩,⟨(R Z1362 u28 28),(R Z5187 u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2477 u44 44),Z6000,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3162 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4684,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5385 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z6368 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u63 Z3271 63),(R Z7574 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3292 127),Z7591,(R u1 Z4 1)⟩,⟨(R u15 Z633 15),(R Z4712 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5399 u106 106) u112 112),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2680,(R (R Z6380 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z166 u36 36),Z3557,Z7814,(R Z166 u36 36)⟩,⟨(R u15 Z759 15),(R (R Z4874 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2024,(R Z5585 u90 90),Z2024,Z2024⟩,⟨(R u127 Z2834 127),(R (R Z6717 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3759,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1057,(R Z5047 u112 112),Z1057,Z1057⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z5804 u38 38) u102 102),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z2990,(R (R Z7093 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,⟨Z1370,(R Z5197 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,(R (R Z7498 u24 24) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7659 u28 28),(R u65 Z30 65)⟩,⟨Z682,Z4766,Z682,Z682⟩,⟨Z1765,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2701 49),Z6428,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3614,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z2075 100),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2873,(R (R Z6804 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1112,(R Z5091 u96 96),Z1112,Z1112⟩,⟨Z2331,(R Z5820 u106 106),Z2331,Z2331⟩,⟨(R u63 Z3037 63),Z7131,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R (R Z4280 u38 38) u102 102),Z512,Z512⟩,⟨(R (R Z1442 u90 90) u96 96),Z5257,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3209,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3430,(R Z7690 u94 94),(R u65 Z68 65)⟩,⟨Z712,(R (R Z4819 u90 90) u106 106),Z712,Z712⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5518 u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,(R Z6518 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z948,Z4936,Z948,Z948⟩,⟨(R Z2131 u106 106),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2910 u88 88),(R (R Z6952 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z392,Z3858,Z392,Z392⟩,⟨Z1181,(R Z5134 u112 112),Z1181,Z1181⟩,⟨Z2358,(R Z5858 u112 112),Z2358,Z2358⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7314 u24 24) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5299 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6268,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3241 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7733,(R u65 Z126 65)⟩,⟨(R u79 Z742 79),Z4847,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2794,Z6596,Z2794,Z2794⟩⟩,⟨⟨(R Z272 u38 38),Z3703,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1000 82),Z5001,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2189,(R Z5751 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2953 113),Z6994,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5161 u38 38) u102 102) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5968,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3119,(R (R Z7409 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z602,(R Z4621 u106 106),Z602,Z602⟩,⟨Z1517,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1517,Z1517⟩,⟨(R u113 Z2635 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3260 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R (R Z7635 u28 28) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z647 79),Z4733,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5413 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R Z6390 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u100 Z174 100),Z3566,Z7852,(R u100 Z174 100)⟩,⟨(R u15 Z763 15),Z4878,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R (R (R Z5618 u38 38) u102 102) u106 106),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1071 u81 81),(R (R Z5064 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2302,(R (R Z5808 u38 38) u102 102),Z2302,Z2302⟩,⟨(R Z3012 u106 106),Z7103,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z482,(R Z4135 u90 90),Z482,Z482⟩,⟨Z1381,(R Z5211 u96 96),Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3185,(R (R (R Z7502 u24 24) u28 28) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R Z7664 u28 28),(R u1 Z36 1)⟩,⟨Z689,Z4784,Z689,Z689⟩,⟨(R Z1789 u36 36),(R Z5459 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2712 49),(R (R Z6452 u28 28) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4900 u112 112),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2087,(R (R Z5679 u38 38) u102 102),Z2087,Z2087⟩,⟨(R Z2884 u24 24),(R Z6825 u28 28),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z360,Z3820,Z360,Z360⟩,⟨Z1148,(R Z5103 u90 90),Z1148,Z1148⟩,⟨Z2341,(R Z5834 u112 112),Z2341,Z2341⟩,⟨(R u127 Z3051 127),Z7157,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5267 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6156,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3217,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z88,Z3439,(R Z7697 u94 94),Z88⟩,⟨(R Z720 u94 94),(R Z4825 u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5528 u90 90) u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2768,(R Z6530 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3663,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z952,(R Z4955 u96 96),Z952,Z952⟩,⟨Z2141,(R (R Z5732 u96 96) u106 106),Z2141,Z2141⟩,⟨(R u49 Z2917 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3864,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1241,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1241,Z1241⟩,⟨Z2367,(R Z5870 u112 112),Z2367,Z2367⟩,⟨Z3101,(R (R Z7319 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z576,(R (R (R Z4593 u38 38) u102 102) u106 106),Z576,Z576⟩,⟨Z1505,(R Z5328 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2595 49),Z6292,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3248 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,Z7753,(R u65 Z130 65)⟩,⟨(R u79 Z746 79),(R Z4853 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1978,Z1978⟩,⟨(R Z2803 u102 102),Z6616,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z281,Z3716,Z281,Z281⟩,⟨(R u82 Z1010 82),(R Z5009 u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2212 u44 44),(R (R Z5791 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2961,(R (R Z7054 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4016 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,Z5166,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5980,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),(R Z7440 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4636 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1521,(R (R Z5369 u96 96) u112 112),Z1521,Z1521⟩,⟨Z2652,(R (R (R Z6356 u24 24) u28 28) u88 88),Z2652,Z2652⟩,⟨Z3264,(R (R Z7562 u24 24) u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R (R Z7640 u28 28) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z658 79),(R Z4747 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5424 u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,(R (R Z6394 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z178,Z3578,Z178,Z178⟩,⟨(R u15 Z767 15),(R Z4883 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,Z5650,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1076,Z5076,Z1076,Z1076⟩,⟨Z2314,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2314,Z2314⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7112 u28 28),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z486,(R Z4176 u112 112),Z486,Z486⟩,⟨Z1390,(R (R Z5224 u90 90) u96 96),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3195,(R (R (R Z7506 u24 24) u28 28) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R Z7672 u28 28),(R u1 Z42 1)⟩,⟨Z693,Z4793,Z693,Z693⟩,⟨(R u100 Z1799 100),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R Z6466 u28 28),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4906,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2104,(R Z5704 u112 112),Z2104,Z2104⟩,⟨Z2891,(R (R Z6887 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1167,(R (R Z5108 u90 90) u106 106),Z1167,Z1167⟩,⟨Z2345,(R Z5841 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z536,Z4440,Z536,Z536⟩,⟨Z1470,(R (R Z5282 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3226 u94 94),(R (R Z7524 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R Z7714 u94 94),(R u1 Z92 1)⟩,⟨(R u15 Z727 15),Z4832,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1871,Z1871⟩,⟨(R Z2777 u38 38),Z6544,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z249,Z3680,Z249,Z249⟩,⟨(R Z966 u81 81),(R Z4971 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2145,(R (R Z5739 u96 96) u112 112),Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R Z6972 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1260,(R (R Z5144 u96 96) u112 112),Z1260,Z1260⟩,⟨Z2384,Z5882,Z2384,Z2384⟩,⟨(R u108 Z3109 108),(R (R (R Z7399 u24 24) u28 28) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4600 u38 38) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1509,(R (R Z5336 u90 90) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R Z6306 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3252 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z147,Z3525,Z7765,Z147⟩,⟨(R u79 Z750 79),(R Z4857 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R Z5565 u90 90),Z1990,Z1990⟩,⟨(R u63 Z2808 63),Z6640,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z290,Z3724,Z290,Z290⟩,⟨Z1023,(R (R (R Z5025 u38 38) u102 102) u112 112),Z1023,Z1023⟩,⟨(R u108 Z2219 108),(R (R Z5795 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2972,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),(R Z4036 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1312 u18 18) u28 28),(R Z5176 u106 106),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨Z2469,Z5990,Z2469,Z2469⟩,⟨(R u127 Z3152 127),(R (R (R Z7489 u24 24) u28 28) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4660 u106 106) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5382 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R (R Z6361 u24 24) u88 88),Z2665,Z2665⟩,⟨(R u63 Z3268 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R Z7646 u28 28),(R u65 Z24 65)⟩,⟨Z671,(R (R Z4759 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5443 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2692 100),(R Z6404 u28 28),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3593,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u79 Z789 79),(R Z4887 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5660 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2862,(R (R Z6799 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1096,(R Z5084 u112 112),Z1096,Z1096⟩,⟨Z2327,(R (R Z5816 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3025 63),(R Z7118 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4228 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1429,(R Z5234 u90 90),Z1429,Z1429⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3199,(R (R (R Z7511 u24 24) u28 28) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3412,(R Z7682 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z704,(R Z4802 u96 96),Z704,Z704⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5493 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6492 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z935,Z4913,Z935,Z935⟩,⟨Z2121,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2121,Z2121⟩,⟨Z2906,(R (R (R Z6947 u24 24) u28 28) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z379 u24 24),Z3842,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),(R (R Z5118 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2351,(R (R Z5848 u106 106) u112 112),Z2351,Z2351⟩,⟨Z3073,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),Z4460,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),(R Z5292 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6252 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3233 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7728 u94 94),(R u65 Z115 65)⟩,⟨(R u15 Z732 15),(R Z4838 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z5539 u90 90) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2783,Z6568,Z2783,Z2783⟩⟩,⟨⟨Z268,Z3690,Z268,Z268⟩,⟨Z980,(R Z4978 u90 90),Z980,Z980⟩,⟨Z2155,(R (R Z5747 u96 96) u112 112),Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6976 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3880,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1280,(R (R Z5157 u38 38) u102 102),Z1280,Z1280⟩,⟨(R (R Z2398 u102 102) u112 112),Z5938,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u108 Z3113 108),(R (R Z7404 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z594,(R (R Z4612 u38 38) u102 102),Z594,Z594⟩,⟨Z1513,(R (R Z5354 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2624 113),Z6328,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3256 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z158,Z3540,Z7793,Z158⟩,⟨(R u79 Z754 79),(R (R Z4870 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2006,(R (R Z5573 u90 90) u112 112),Z2006,Z2006⟩,⟨(R u63 Z2820 63),Z6672,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3741,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1048,(R (R Z5038 u106 106) u112 112),Z1048,Z1048⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z2981,(R (R Z7088 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z462,(R Z4079 u96 96),Z462,Z462⟩,⟨(R Z1363 u28 28),(R Z5188 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2478,Z6008,Z2478,Z2478⟩,⟨(R u127 Z3163 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4692,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5386 u38 38) u102 102) u112 112),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2672 u36 36),(R (R Z6372 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u63 Z3272 63),(R Z7577 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3295 127),Z7614,(R u1 Z5 1)⟩,⟨(R u15 Z634 15),(R Z4716 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5400 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),(R (R Z6386 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3560,Z7819,(R Z167 u36 36)⟩,⟨(R u15 Z760 15),(R (R Z4875 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2025,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6719 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3760,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1058,(R Z5059 u90 90),Z1058,Z1058⟩,⟨Z2295,(R (R Z5805 u38 38) u102 102),Z2295,Z2295⟩,⟨Z2991,(R (R Z7094 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4108 u112 112),Z478,Z478⟩,⟨Z1371,(R (R Z5199 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,(R (R Z7499 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z7660 u28 28),(R u65 Z32 65)⟩,⟨Z685,Z4767,Z685,Z685⟩,⟨Z1783,(R Z5456 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2705 49),Z6444,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3615,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u82 Z902 82),Z4897,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R Z5676 u38 38) u102 102) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2881 u24 24),(R (R Z6805 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨(R u82 Z1121 82),Z5094,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2338,(R Z5824 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3045 127),Z7133,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4336 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5259 u38 38) u96 96) u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6140,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3211,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3434,(R Z7693 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z715,(R Z4820 u90 90),Z715,Z715⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5521 u90 90) u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2755,(R Z6520 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z949,(R Z4938 u90 90),Z949,Z949⟩,⟨(R Z2133 u106 106),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2911 u88 88),(R (R Z6953 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z394,Z3860,Z394,Z394⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z2360,(R Z5859 u112 112),Z2360,Z2360⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7316 u24 24) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z562,(R (R (R Z4519 u38 38) u96 96) u102 102),Z562,Z562⟩,⟨Z1502,Z5302,Z1502,Z1502⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6272,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3242 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z7740,(R u65 Z127 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2797,Z6600,Z2797,Z2797⟩⟩,⟨⟨(R Z273 u38 38),Z3704,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1004,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1004,Z1004⟩,⟨Z2203,(R Z5752 u96 96),Z2203,Z2203⟩,⟨(R u113 Z2955 113),Z7018,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1287 u81 81),(R (R Z5162 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5972,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,(R (R Z7410 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z603,(R Z4624 u106 106),Z603,Z603⟩,⟨Z1518,(R Z5365 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2636 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3261 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R (R Z7636 u28 28) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z648 79),(R Z4737 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5414 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z6391 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z175,Z3569,Z175,Z175⟩,⟨(R u15 Z764 15),(R Z4879 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2030,(R (R Z5623 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u127 Z2847 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3764,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1072 u81 81),(R Z5066 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2303,(R (R Z5809 u38 38) u102 102),Z2303,Z2303⟩,⟨(R Z3013 u90 90),(R (R Z7107 u28 28) u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z483,(R (R Z4156 u38 38) u102 102),Z483,Z483⟩,⟨Z1382,Z5214,Z1382,Z1382⟩,⟨(R u49 Z2520 49),Z6064,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3188,(R (R (R Z7503 u24 24) u28 28) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R Z7666 u28 28),(R u1 Z37 1)⟩,⟨Z690,(R Z4788 u96 96),Z690,Z690⟩,⟨(R u100 Z1796 100),(R Z5461 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),(R Z6456 u28 28),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4901,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2089,(R (R Z5689 u106 106) u112 112),Z2089,Z2089⟩,⟨(R Z2885 u24 24),(R Z6828 u28 28),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z364,Z3823,Z364,Z364⟩,⟨(R Z1150 u24 24),(R (R Z5104 u90 90) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2342,Z5835,Z2342,Z2342⟩,⟨(R u127 Z3056 127),Z7159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4408 u90 90) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,(R (R Z5277 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6164,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3220,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R Z7701 u94 94),(R u1 Z89 1)⟩,⟨(R Z721 u94 94),(R Z4827 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5529 u90 90),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2774 u38 38),(R Z6532 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z960,(R Z4967 u90 90),Z960,Z960⟩,⟨Z2142,(R (R (R Z5734 u96 96) u106 106) u112 112),Z2142,Z2142⟩,⟨(R u49 Z2920 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3866,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1242,(R Z5140 u96 96),Z1242,Z1242⟩,⟨(R Z2372 u38 38),(R Z5871 u112 112),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3105 108),(R (R Z7332 u28 28) u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4595 u38 38) u102 102) u106 106),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1506,(R (R Z5329 u90 90) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2596 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3249 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3519,Z7755,Z139⟩,⟨(R u79 Z747 79),(R Z4854 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1983,(R (R Z5559 u90 90) u106 106),Z1983,Z1983⟩,⟨(R Z2804 u102 102),Z6624,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z284,Z3718,Z284,Z284⟩,⟨(R u82 Z1011 82),(R Z5011 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2214 u44 44),(R (R (R Z5792 u38 38) u102 102) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,(R (R Z7068 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5173 u106 106),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5984 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3138 63),Z7445,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4637,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5370 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2654,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2654,Z2654⟩,⟨(R u63 Z3265 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7641 u28 28) u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z659 79),(R Z4754 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R (R Z5427 u90 90) u112 112),Z1712,Z1712⟩,⟨(R u100 Z2689 100),(R (R Z6396 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z179,Z3579,Z179,Z179⟩,⟨(R u15 Z768 15),(R Z4884 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2050,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2050,Z2050⟩,⟨Z2855,(R (R Z6796 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1084,(R Z5077 u96 96),Z1084,Z1084⟩,⟨Z2318,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2318,Z2318⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7114 u28 28),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨Z1392,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R (R Z6113 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3196,(R (R (R Z7508 u24 24) u28 28) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R Z7674 u28 28),(R u1 Z44 1)⟩,⟨Z694,(R Z4795 u112 112),Z694,Z694⟩,⟨(R u100 Z1800 100),(R (R Z5478 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R Z6468 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z917,(R Z4907 u90 90),Z917,Z917⟩,⟨Z2107,Z5705,Z2107,Z2107⟩,⟨Z2896,(R (R Z6918 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z376 u24 24),Z3830,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1168,(R (R Z5111 u90 90) u112 112),Z1168,Z1168⟩,⟨Z2347,(R (R Z5843 u106 106) u112 112),Z2347,Z2347⟩,⟨(R u127 Z3063 127),Z7171,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4444 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R (R Z5283 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2568 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R Z3227 u94 94),(R (R Z7525 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R Z7717 u94 94),(R u1 Z101 1)⟩,⟨(R u15 Z728 15),(R Z4834 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R (R Z5536 u90 90) u96 96),Z1885,Z1885⟩,⟨(R Z2778 u38 38),Z6548,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z255,Z3684,Z255,Z255⟩,⟨(R Z967 u81 81),(R (R Z4972 u90 90) u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2146,(R Z5741 u96 96),Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z6973 u28 28),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1273,(R Z5145 u96 96),Z1273,Z1273⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5890,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3110,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4604 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1510,(R Z5339 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6308 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3253 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z149,Z3531,Z7766,Z149⟩,⟨(R u79 Z751 79),(R Z4858 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2001,Z2001⟩,⟨(R u63 Z2811 63),Z6652,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z294,Z3733,Z294,Z294⟩,⟨Z1025,(R (R Z5026 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2223 108),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2976,(R (R Z7085 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5177 u106 106),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R Z2475 u44 44),Z5992,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3153 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,(R Z4664 u106 106),Z612,Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z6362 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3269 63),(R (R Z7567 u28 28) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7648 u28 28),(R u65 Z25 65)⟩,⟨Z676,(R Z4761 u106 106),Z676,Z676⟩,⟨(R Z1736 u36 36),(R (R Z5445 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2693 100),Z6412,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3595,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4888 u106 106),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u100 Z2062 100),(R Z5661 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2865,(R (R Z6800 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5086,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2328,(R Z5817 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3031 63),(R Z7121 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4249,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1430,(R Z5247 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R Z6126 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3200,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z7684 u28 28),(R u65 Z65 65)⟩,⟨Z706,(R (R Z4804 u38 38) u102 102),Z706,Z706⟩,⟨(R u100 Z1850 100),(R Z5509 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2744 113),(R Z6496 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z940,(R Z4917 u112 112),Z940,Z940⟩,⟨Z2125,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z2125,Z2125⟩,⟨(R Z2907 u88 88),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R Z1177 u88 88),(R Z5120 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2352,(R (R Z5849 u106 106) u112 112),Z2352,Z2352⟩,⟨Z3082,(R (R Z7310 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),Z4468,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),(R (R Z5294 u106 106) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6256,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3234 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7729 u94 94),(R u65 Z116 65)⟩,⟨(R u15 Z735 15),(R (R Z4840 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R (R Z5541 u90 90) u96 96),Z1912,Z1912⟩,⟨Z2788,Z6572,Z2788,Z2788⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R Z4987 u112 112),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2156,(R (R Z5748 u96 96) u112 112),Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z6979 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3881,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5954,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u108 Z3114 108),(R (R Z7405 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4616 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1514,(R Z5356 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2632 113),Z6336,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3257 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3542,Z7799,(R Z163 u36 36)⟩,⟨(R u79 Z755 79),(R (R Z4871 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2007,(R (R Z5577 u90 90) u112 112),Z2007,Z2007⟩,⟨(R u63 Z2824 63),Z6696,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3746,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1051,(R Z5039 u106 106),Z1051,Z1051⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z2984,(R (R Z7089 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z471,(R (R Z4088 u38 38) u102 102),Z471,Z471⟩,⟨(R Z1364 u28 28),Z5191,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2479 u44 44),Z6024,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4696 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5387 u38 38) u102 102),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2673 u36 36),(R (R Z6373 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u63 Z3273 63),(R Z7581 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3316 u96 96) u112 112),Z7617,(R u1 Z6 1)⟩,⟨(R u79 Z645 79),(R Z4720 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,(R (R Z6388 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨Z172,Z3561,Z7839,Z172⟩,⟨(R u15 Z761 15),(R Z4876 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2027,(R (R Z5604 u96 96) u112 112),Z2027,Z2027⟩,⟨(R u127 Z2840 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1063,Z5061,Z1063,Z1063⟩,⟨Z2300,(R (R Z5806 u38 38) u102 102),Z2300,Z2300⟩,⟨Z2992,(R Z7095 u28 28),Z2992,Z2992⟩⟩,⟨⟨Z480,Z4112,Z480,Z480⟩,⟨Z1375,(R Z5204 u112 112),Z1375,Z1375⟩,⟨(R u49 Z2516 49),Z6052,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3182,(R (R Z7500 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3372,(R Z7661 u28 28),(R (R u65 Z34 65) u81 81)⟩,⟨Z686,(R (R Z4775 u38 38) u102 102),Z686,Z686⟩,⟨(R Z1786 u36 36),(R (R Z5457 u96 96) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z188,Z3616,Z188,Z188⟩,⟨(R u82 Z903 82),(R Z4898 u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2083,(R (R Z5677 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z2882 u24 24),(R (R Z6818 u28 28) u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5095 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2339,(R Z5828 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3049 127),Z7134,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4340,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1444 u90 90),(R (R Z5261 u96 96) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2541,Z6144,Z2541,Z2541⟩,⟨Z3214,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R Z7694 u94 94),(R u65 Z70 65)⟩,⟨(R Z718 u94 94),(R (R Z4822 u90 90) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2757,(R Z6522 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z950,(R Z4945 u106 106),Z950,Z950⟩,⟨(R Z2134 u106 106),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2912,(R (R Z6955 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),Z3861,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1236,Z5136,Z1236,Z1236⟩,⟨Z2361,Z5867,Z2361,Z2361⟩,⟨Z3099,(R (R Z7317 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z565,(R (R (R Z4520 u38 38) u96 96) u102 102),Z565,Z565⟩,⟨Z1503,Z5312,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6280,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3245 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,Z7744,(R u65 Z128 65)⟩,⟨(R u79 Z744 79),(R Z4851 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z6604,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,Z3708,Z275,Z275⟩,⟨Z1005,(R (R Z5005 u96 96) u106 106),Z1005,Z1005⟩,⟨Z2204,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z7026,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1294,(R (R Z5163 u38 38) u102 102),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5974 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),(R Z7431 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4628,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1519,(R (R Z5366 u96 96) u106 106),Z1519,Z1519⟩,⟨Z2645,(R (R (R Z6353 u24 24) u28 28) u88 88),Z2645,Z2645⟩,⟨(R u127 Z3262 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R (R Z7637 u28 28) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z656 79),(R Z4740 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5420 u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,(R (R Z6392 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u100 Z176 100),Z3572,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,(R Z5625 u106 106),Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1074 u81 81),Z5072,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2312,(R (R Z5810 u38 38) u102 102),Z2312,Z2312⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7108 u28 28),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z484,(R Z4164 u106 106),Z484,Z484⟩,⟨Z1388,(R Z5222 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3191,(R (R (R Z7504 u24 24) u28 28) u88 88),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R Z7667 u28 28),(R u1 Z39 1)⟩,⟨Z691,(R (R Z4790 u38 38) u102 102),Z691,Z691⟩,⟨(R u100 Z1797 100),(R Z5462 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),(R Z6460 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4902,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2095,(R Z5692 u106 106),Z2095,Z2095⟩,⟨Z2886,(R Z6835 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z366,Z3826,Z366,Z366⟩,⟨(R Z1153 u24 24),(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,Z5836,Z2343,Z2343⟩,⟨(R u127 Z3057 127),Z7162,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4412 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1468,(R (R (R Z5278 u38 38) u102 102) u106 106),Z1468,Z1468⟩,⟨(R u49 Z2546 49),Z6168,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3224,(R (R Z7522 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R Z7702 u94 94),(R u1 Z90 1)⟩,⟨(R Z722 u94 94),(R (R Z4829 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5531 u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2775,Z6536,Z2775,Z2775⟩⟩,⟨⟨Z244,Z3668,Z244,Z244⟩,⟨(R Z964 u81 81),(R (R Z4968 u90 90) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2143,(R (R Z5736 u96 96) u106 106),Z2143,Z2143⟩,⟨(R u49 Z2921 49),(R Z6959 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3868,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1254,(R (R Z5141 u96 96) u106 106),Z1254,Z1254⟩,⟨(R Z2373 u38 38),Z5872,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u108 Z3107 108),(R Z7344 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1507,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3250 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z7758,Z141⟩,⟨(R u79 Z748 79),(R (R Z4855 u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1984,(R (R Z5562 u90 90) u112 112),Z1984,Z1984⟩,⟨(R Z2805 u102 102),Z6628,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨(R u82 Z1012 82),(R (R Z5021 u38 38) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u108 Z2217 108),(R (R Z5793 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2966,(R (R Z7082 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5174 u106 106) u112 112),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),Z7470,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4648,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5371 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2656,Z2656⟩,⟨(R u63 Z3266 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R (R Z7642 u28 28) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z660 79),Z4756,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5430 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R (R Z6398 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3589,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u79 Z785 79),(R (R Z4885 u106 106) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5656 u96 96) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2859,(R (R Z6797 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1085,(R (R Z5079 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2319,(R (R Z5814 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3019 63),(R Z7115 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4220 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1393,(R (R Z5228 u90 90) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3197,(R (R (R Z7509 u24 24) u28 28) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7675 u28 28),(R u65 Z62 65)⟩,⟨Z695,Z4797,Z695,Z695⟩,⟨Z1817,(R (R Z5479 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6472 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z922,(R Z4910 u96 96),Z922,Z922⟩,⟨Z2108,Z5706,Z2108,Z2108⟩,⟨Z2897,(R (R Z6932 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z377 u24 24),Z3831,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨Z2348,(R Z5845 u106 106),Z2348,Z2348⟩,⟨Z3068,(R (R Z7293 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),Z4448,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,(R (R Z5284 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6244,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3228 u94 94),(R (R Z7527 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R Z7719 u94 94),(R u1 Z103 1)⟩,⟨(R u15 Z730 15),Z4836,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1891,(R (R Z5537 u90 90) u96 96),Z1891,Z1891⟩,⟨(R Z2779 u38 38),Z6556,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z258,Z3686,Z258,Z258⟩,⟨(R Z969 u81 81),(R (R Z4975 u90 90) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2153,(R Z5742 u96 96),Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6974 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R Z5146 u96 96),Z1274,Z1274⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5918,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u108 Z3111 108),(R (R Z7401 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z4605 u38 38) u102 102) u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1511,(R (R Z5343 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2622 113),Z6312,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3254 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z152,Z3536,Z7767,Z152⟩,⟨(R u79 Z752 79),(R (R Z4868 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2002,(R (R Z5569 u90 90) u106 106),Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6660,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3735,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1037,(R (R Z5028 u38 38) u102 102),Z1037,Z1037⟩,⟨(R u108 Z2224 108),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2977,(R (R Z7086 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,⟨Z1341,(R Z5179 u112 112),Z1341,Z1341⟩,⟨(R Z2476 u44 44),Z5996,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4680 u112 112),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5384 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6364 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u63 Z3270 63),(R Z7571 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R Z7651 u28 28),(R u65 Z27 65)⟩,⟨Z677,Z4763,Z677,Z677⟩,⟨(R Z1737 u38 38),(R Z5447 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,Z6416,Z2695,Z2695⟩⟩,⟨⟨Z184,Z3598,Z184,Z184⟩,⟨(R u49 (R u1 Z827 1) 49),Z4892,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z2063 100),(R Z5662 u96 96),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2870,(R (R Z6802 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1108 82),Z5087,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2329,(R Z5818 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3035 63),(R Z7124 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4269 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1440,(R (R Z5249 u38 38) u102 102),Z1440,Z1440⟩,⟨(R u113 Z2534 113),(R Z6128 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3201,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R Z7685 u28 28),(R u65 Z66 65)⟩,⟨Z708,(R (R Z4815 u90 90) u96 96),Z708,Z708⟩,⟨(R u100 Z1851 100),(R (R Z5510 u90 90) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2745 113),(R Z6500 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z941,Z4918,Z941,Z941⟩,⟨Z2128,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2128,Z2128⟩,⟨(R Z2908 u88 88),(R (R Z6949 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z383,Z3848,Z383,Z383⟩,⟨(R Z1179 u88 88),(R Z5127 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2354,(R Z5850 u106 106),Z2354,Z2354⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7311 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4480 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z5296 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2573 113),Z6260,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3235 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7730 u94 94),(R u65 Z117 65)⟩,⟨(R u15 Z737 15),(R Z4842 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z6580,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u38 38),Z3697,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z998 82),(R Z4991 u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2159 u44 44),(R (R Z5749 u96 96) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2947 113),(R Z6981 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5159 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5956,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u108 Z3116 108),(R (R Z7407 u24 24) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4617 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1515,(R Z5359 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2633 113),Z6344,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3258 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3543,Z7804,(R Z164 u36 36)⟩,⟨(R u79 Z757 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2013,(R (R Z5581 u90 90) u112 112),Z2013,Z2013⟩,⟨(R u63 Z2826 63),Z6700,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3756,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1052,(R Z5041 u106 106),Z1052,Z1052⟩,⟨(R u108 Z2278 108),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z2986,(R (R Z7091 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,⟨(R Z1366 u28 28),Z5192,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2509 49),Z6028,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3165 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u28 28),(R (R Z5388 u38 38) u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2678,(R (R Z6374 u24 24) u88 88),Z2678,Z2678⟩,⟨(R u63 Z3274 63),(R Z7584 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35481 ok35481)
