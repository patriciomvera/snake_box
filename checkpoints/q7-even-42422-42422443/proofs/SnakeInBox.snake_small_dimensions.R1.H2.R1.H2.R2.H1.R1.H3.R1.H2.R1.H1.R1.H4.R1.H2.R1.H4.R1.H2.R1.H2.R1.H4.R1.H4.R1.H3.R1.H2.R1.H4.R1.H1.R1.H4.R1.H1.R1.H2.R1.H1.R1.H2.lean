import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 97863514603528) (lf 57349)) (node (lf 270359) (lf 100066497314860) (lf 8707746009480191049784) (lf 270359)) (node (lf 9445602264933595545760) (lf 9298275991627431346204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 860285394758287372) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 3244331) (lf 747674510937079820) (lf 5033271307)) (node (lf 12282290311) (lf 1008919577168183374) (lf 12282290311) (lf 12282290311)) (node (lf 1646788) (lf 119858445107246) (lf 1646788) (lf 1646788)) (node (lf 7584210991) (lf 990896932522786854) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3277139) (lf 9002812830075578630164) (lf 10134659219)) (node (lf 12282388627) (lf 6715317487938654404632) (lf 12282388627) (lf 12282388627)) (node (lf 16443482309) (lf 117660629778496) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 1004423675799896124) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 9003074048749571244070) (lf 84628054252200188107210772)) (node (lf 16711688377) (lf 9150512885654113337368) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 9150593980134220103758) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419772) (lf 122610311200856) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597575) (lf 3326211) (lf 103359999082504) (lf 1597575)) (node (lf 1564827) (lf 11678277678) (lf 882808886963765308) (lf 1564827)) (node (lf 13490495621) (lf 1008908577555300396) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 76972190007308) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3326259) (lf 8707664920497642422284) (lf 24740957921293)) (node (lf 129205167022219) (lf 1135030262339436640) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058124478159274122) (lf 8043681236124437119030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 945860936517435434) (lf 7584194665) (lf 7584194665))) (node (node (lf 1243008891927830532) (lf 3539291) (lf 8117414150532183326740) (lf 1243008891927830532)) (node (lf 103366442500244) (lf 963853888912719896) (lf 103366442500244) (lf 103366442500244)) (node (lf 103367511432038939215151126) (lf 9298276011418640646208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 990899676537126980) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959644171) (lf 734172510832263184) (lf 9002857878166480322602) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 10469343260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 9298276037806919712880) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 129755190755432) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 111056580591624) (lf 4630683653)) (node (lf 4362346513) (lf 1116994973108994106) (lf 1062952873401057340) (lf 4362346513)) (node (lf 127008023109831) (lf 1080973869248479276) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3375425) (lf 882782498684698636) (lf 3154255887)) (node (lf 25841409253391) (lf 85771570872336) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948873) (lf 8855446061760190873654) (lf 7583948873) (lf 7583948873)) (node (lf 16443662515) (lf 1004413779524010034) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3342691) (lf 8707854076080038838292) (lf 1237015)) (node (lf 100617327796375) (lf 7379535382582227583000) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 8855446071655795523656) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477940) (lf 108864469663814) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 51129237069845) (lf 837759151089598488) (lf 9003074050948594499626) (lf 51129237069845)) (node (lf 11658900736126696652828) (lf 102265050841116) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1153045214564941984) (lf 105015708942344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974943) (lf 990868890009567240) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 6124985642184786214924) (lf 11208417415)) (node (lf 1466531) (lf 13826023502) (lf 111057654448202) (lf 1466531)) (node (lf 57729259986953) (lf 1080987063388209196) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749317144620) (lf 1004396186532397094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187857) (lf 3260743) (lf 1098955282677825548) (lf 1187857)) (node (lf 1433745) (lf 7896107262643771342864) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 123157785346106) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114419) (lf 101161445818424) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 3178869) (lf 7748479278952925855782) (lf 12282159239)) (node (lf 1405189058732695576) (lf 7896107267041817853976) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733439179) (lf 138552827412566) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1098989367538212938) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 819744752848519196) (lf 1062947375842918450) (lf 103914386186381)) (node (lf 516143) (lf 9298059818845317169180) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 122610311200776) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 846767993437601800) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155655) (lf 17248952513) (lf 882806686598234120) (lf 155655)) (node (lf 778267) (lf 105564055535660) (lf 8707755016679445807160) (lf 778267)) (node (lf 680003) (lf 900815587817930796) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 882782499154460684) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3522861) (lf 6789167508031340363788) (lf 9597722763)) (node (lf 1507494) (lf 1008923977362178134) (lf 1507494) (lf 1507494)) (node (lf 12175256455500754599946) (lf 8265069182209072152622) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 1062972118746890278) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3424599) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 133603213631667) (lf 85772107743256) (lf 133603213631667) (lf 133603213631667)) (node (lf 134155184259268) (lf 136352327729216) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130791) (lf 891820491177246788) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462613) (lf 3506557) (lf 7231952432688632627242) (lf 101715094462613)) (node (lf 67623924949035) (lf 9298122867041077215256) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977949) (lf 9298276019115222040654) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 129755190755416) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1098981670956531720) (lf 1335443)) (node (lf 1826967) (lf 878307492667850806) (lf 891816087292264508) (lf 1826967)) (node (lf 56630687899719) (lf 900825483422728236) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 76972794044428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997286160605194) (lf 3506487) (lf 828739303156154380) (lf 9887652997286160605194)) (node (lf 1053944578863022218) (lf 1135043456478969976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302214671) (lf 9298059833138968330294) (lf 5302214671) (lf 5302214671)) (node (lf 17248952557) (lf 1004423674591936554) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312403) (lf 3277149) (lf 882786896731209748) (lf 10537312403)) (node (lf 134153036513428) (lf 7084333434206809341976) (lf 134153036513428) (lf 134153036513428)) (node (lf 118211661586583) (lf 123158724870216) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 122608700686404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 864780748316999696) (lf 8707746001783609655338) (lf 10537361547)) (node (lf 1548349) (lf 1080949679992438812) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 134155384815720) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 115455700910088) (lf 13221666949)) (node (lf 10805813393) (lf 981890282822516800) (lf 891820485338775620) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 14362001452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1004418175557320724) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723143) (lf 3506497) (lf 891789697939456012) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 900799095143497744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948817) (lf 105565599039546) (lf 7583948817) (lf 7583948817)) (node (lf 16846315699) (lf 105015306682418) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 3309929) (lf 6936741474914936373286) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 9297996766251510611992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 9298239987019668127816) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477880) (lf 1062972120894373958) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 33537050976269) (lf 10939990040) (lf 8117414167024857743410) (lf 33537050976269)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 122608700391432) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 765693303332175880) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 7231790286609372577804) (lf 13745036271621)) (node (lf 19596607492) (lf 14631329882) (lf 120953259130968) (lf 19596607492)) (node (lf 57730333745221) (lf 1135039055815114796) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 1004403883113906214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035172900632860393480) (lf 3244363) (lf 747678907909849108) (lf 10035172900632860393480)) (node (lf 1581201) (lf 9298059812248247402512) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 8265123232001670463546) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 101162049855544) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 3342709) (lf 8707709970787567370278) (lf 1253401)) (node (lf 16711622839) (lf 9150485864056349065240) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 138553095848026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 122609640079442) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 10469531676) (lf 7305757431078695960632) (lf 103914654638221)) (node (lf 1564847) (lf 123155772080156) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 129755190755336) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 846770192460890120) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 101160975794184) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 117658683621420) (lf 990893079266000952) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 900819985864507436) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1004411577950584844) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3457327) (lf 765688908372852748) (lf 11476787339)) (node (lf 32438613270539) (lf 1008926174237950042) (lf 32438613270539) (lf 32438613270539)) (node (lf 129207314800843) (lf 7379562420672666271798) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 860290894329774122) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 3211609) (lf 828743702276407316) (lf 14161436819)) (node (lf 16443187379) (lf 8855139800492854706200) (lf 16443187379) (lf 16443187379)) (node (lf 1098999269451923604) (lf 9150512907644345892928) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880247) (lf 1004413780731969604) (lf 16577880247) (lf 16577880247))) (node (node (lf 828750302635278484) (lf 3408255) (lf 8707691958588081111082) (lf 828750302635278484)) (node (lf 103916399648923) (lf 8855446045267516456984) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 9150593984532266614870) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 134148203995224) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3178761) (lf 107759119400968) (lf 872488965)) (node (lf 1318945) (lf 1116999922186387510) (lf 8707809062073997606972) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 1080969471201902636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 860278798225293332) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321394720901) (lf 3326265) (lf 9002839847275296391180) (lf 86321394720901)) (node (lf 7315234859) (lf 7084234350616960499728) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 131953610063926) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1098983323848310826) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537345173) (lf 3408225) (lf 9002902902068126203924) (lf 10537345173)) (node (lf 65424767508531) (lf 7379517368183718068248) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951382) (lf 9150512912042392404040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 1098986074036666436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 927831143100301328) (lf 9002902914162754109482) (lf 14698111123)) (node (lf 33539064438813) (lf 7084369465202851627036) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313305) (lf 105013292728328) (lf 70925010313305) (lf 70925010313305)) (node (lf 1056891) (lf 666609712007053320) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1543577607) (lf 3326229) (lf 129749620555784) (lf 1543577607)) (node (lf 12953329817) (lf 13423108168) (lf 990899677141106756) (lf 12953329817)) (node (lf 4899528773) (lf 16912449580) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 105013293416468) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3195205) (lf 909804097522712588) (lf 11745239183)) (node (lf 16040452267) (lf 95667175669776) (lf 16040452267) (lf 16040452267)) (node (lf 7584096273) (lf 9298023806540972556346) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867123) (lf 1098976173398679602) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659591) (lf 3244397) (lf 6936777503711955402790) (lf 5838659591)) (node (lf 1515577) (lf 7896071238244798824472) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 123159127523406) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 111063492919370) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 1008895936929988632) (lf 9002902918560800620594) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 8855301932278463594524) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 122609103093768) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 882786895388639240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740205138888510980100) (lf 3195173) (lf 8707529812508821061644) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 16107044931) (lf 1099008059235991640) (lf 56628540203047)) (node (lf 5973286921) (lf 105564793733166) (lf 5973286921) (lf 5973286921)) (node (lf 131957302051044) (lf 1004410480183771174) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 3211601) (lf 9002758786880050085908) (lf 1204243)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 109964048269376) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 882810542942093372) (lf 2040053) (lf 2040053))) (node (node (lf 18143619751945) (lf 3424633) (lf 9002893904764476096550) (lf 18143619751945)) (node (lf 16711622839) (lf 119856968712216) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 136355548954736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 115455701016658) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 981891931620196380) (lf 8117414170323392626744) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 8265069172313467502620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 134148203995144) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 93464394285064) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1098979471933243400) (lf 1597573)) (node (lf 1564833) (lf 136350381572140) (lf 8707854095871248138296) (lf 1564833)) (node (lf 11953940559313576148996) (lf 1135007169977434156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 945860934504169484) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3195187) (lf 9002776796880513089548) (lf 13624500363)) (node (lf 10994736881380184383498) (lf 1135026965952036954) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1053962173398212802) (lf 8855301946572114755638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 1004410480452206634) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182728842672787832836) (lf 3342681) (lf 7305757411287486660628) (lf 10182728842672787832836)) (node (lf 12685090965) (lf 837753097467297816) (lf 12685090965) (lf 12685090965)) (node (lf 65426915254343) (lf 8855446067257749012544) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 107764958036036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 3539327) (lf 846770194340085802) (lf 1269787)) (node (lf 102816351084699) (lf 9298275989428408090648) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 9298167939321234718810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 122610311299164) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 945864778902454280) (lf 1409392645)) (node (lf 6509830173) (lf 963872585778118714) (lf 1098981670956761148) (lf 6509830173)) (node (lf 127007486189767) (lf 927851479636181036) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028488) (lf 860288693830090772) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 85771571798154) (lf 3506491) (lf 846753702739410956) (lf 85771571798154)) (node (lf 7315234829) (lf 8264825971336519286800) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998050958) (lf 9150512902146787754038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 3162467) (lf 81370840498196) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 9150548940839411433544) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 1004413780866187334) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 734172511369134104) (lf 1098971775352111146) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 8855256896282189807644) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510288929) (lf 122606686879752) (lf 6510288929) (lf 6510288929)) (node (lf 1007735) (lf 846753699786227720) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 1098999263142838280) (lf 4765048839)) (node (lf 15101075617) (lf 1008916278633300040) (lf 945864780378947654) (lf 15101075617)) (node (lf 7047028807) (lf 1080981565829988396) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 1098983322371915796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3342661) (lf 1098955282677694476) (lf 11745222791)) (node (lf 131403384971431) (lf 7379562399781945344016) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473472877395984) (lf 8855337977568157040698) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1675405039932162148) (lf 1004413779926663224) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12282175639) (lf 3441009) (lf 828753596807315494) (lf 12282175639)) (node (lf 66524816023577) (lf 9150449835259330035736) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398212635) (lf 119861129461846) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 111063493050442) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663780156267462668) (lf 1116999920173121560) (lf 97863514914866) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 7600959364060951412764) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 12818513928) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 990873288056143880) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1138699) (lf 3326245) (lf 7231871351402665394188) (lf 1138699)) (node (lf 1324114369164140550) (lf 16912769148) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13490503876) (lf 7600959373956556062766) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 945860936248999974) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3342673) (lf 765693306419363860) (lf 3422740499)) (node (lf 1378164162030911539) (lf 9150512881256066826256) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 14832787605) (lf 8855337980866691924032) (lf 14832787605) (lf 14832787605)) (node (lf 2007269) (lf 1004413780195098684) (lf 2007269) (lf 2007269))) (node (node (lf 31338296188937) (lf 3539321) (lf 990883184466690086) (lf 31338296188937)) (node (lf 1515673) (lf 138548666662936) (lf 1515673) (lf 1515673)) (node (lf 68725718605853) (lf 9150548944137946316878) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 1098993765584724050) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 1116982328255512604) (lf 7453367412465659838520) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 8265123215508996046876) (lf 12953559201) (lf 12953559201)) (node (lf 860261) (lf 860278797688422412) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 846774590507466760) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 1062947375842476040) (lf 90117)) (node (lf 270351) (lf 100060054863916) (lf 9002893914660080746552) (lf 270351)) (node (lf 565315) (lf 819750793317302316) (lf 565315) (lf 565315)) (node (lf 958565) (lf 860290892316508172) (lf 958565) (lf 958565))) (node (node (lf 2885804043) (lf 3375405) (lf 8707610877302113878028) (lf 2885804043)) (node (lf 15503646887) (lf 1008919579315667022) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1004423674323501094) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 3293523) (lf 6936804515414115024916) (lf 10403094675)) (node (lf 16308953267) (lf 6862891440528599253016) (lf 16308953267) (lf 16308953267)) (node (lf 14832672917) (lf 119859653066816) (lf 14832672917) (lf 14832672917)) (node (lf 7986798679) (lf 103361073111100) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 6936777505910978658346) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 8043744270026546003992) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 9298167932724164952142) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658288700) (lf 12818645080) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1204363) (lf 3350935) (lf 990895278289027080) (lf 1204363)) (node (lf 1826971) (lf 13087653934) (lf 882808888037507132) (lf 1826971)) (node (lf 15369543813) (lf 1080966172666970156) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 122604942458892) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 9002812825677532119052) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 1135030264486920288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 8265042165009354391606) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 1004418177033715754) (lf 8657969257) (lf 8657969257))) (node (node (lf 86321931657363) (lf 3178845) (lf 846758100785922068) (lf 86321931657363)) (node (lf 134153036562610) (lf 1008889885857513496) (lf 134153036562610) (lf 134153036562610)) (node (lf 103367511432038939215052822) (lf 113263120072776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440164409) (lf 1004423676336767044) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6107389979) (lf 89619861700624) (lf 7305793452179133595690) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 963856087935975452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 14965792776) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 129749620686943) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 565253) (lf 3293453) (lf 990902974870536200) (lf 565253)) (node (lf 6509830161) (lf 1135009371618508858) (lf 1098981670956892220) (lf 6509830161)) (node (lf 118211393151111) (lf 1117002666804314156) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3408193) (lf 882782499758440460) (lf 5301739535)) (node (lf 61026049810471) (lf 819734300642869264) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302198289) (lf 9150593966940080570422) (lf 5302198289) (lf 5302198289)) (node (lf 16577880275) (lf 105015306551346) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 3178857) (lf 1062930883168501780) (lf 1677910035)) (node (lf 135801968418983) (lf 102264782405656) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284664) (lf 122608834773062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 878307490654584856) (lf 6936804531906789441586) (lf 33537051025421)) (node (lf 12953559227) (lf 8264979100320919928860) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 122607894986760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909407) (lf 76972793364488) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 6272559594774731063308) (lf 13355901063)) (node (lf 19596148740) (lf 14362632278) (lf 990902975675990090) (lf 19596148740)) (node (lf 5973286981) (lf 1117015860944044076) (lf 5973286981) (lf 5973286981)) (node (lf 13429788193594314407980) (lf 860285396503117862) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1140973577) (lf 3342663) (lf 9003074034455920082956) (lf 1140973577)) (node (lf 1974447) (lf 8043681215233716191248) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 131953878499386) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549875) (lf 122607895248952) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 3195253) (lf 846767995316830246) (lf 14429642887)) (node (lf 12953526455) (lf 8043681219631762702360) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 123159932829786) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1099000918181838922) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 837759151358033948) (lf 1098976173398753330) (lf 121506572230797)) (node (lf 1581247) (lf 113260167282716) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 12818645000) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 1062940778772611080) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 548871) (lf 17248821441) (lf 891813885987192840) (lf 548871)) (node (lf 188431) (lf 105557613084716) (lf 909828285704781880) (lf 188431)) (node (lf 1614019) (lf 11677319212) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1004410478438940684) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3359023) (lf 6936741460621285212172) (lf 10403029131)) (node (lf 1400875) (lf 1117010366271782998) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 8043744282121173909550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 1098983323579875366) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3490135) (lf 7748461254658811691028) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 7895909108658213191704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120960373522580) (lf 138551351017536) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 3539325) (lf 828755795830571050) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 8265123213309972791320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 129749620613208) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597587) (lf 3408135) (lf 891820483057057800) (lf 1597587)) (node (lf 1564815) (lf 13087719478) (lf 8707755018878469062716) (lf 1564815)) (node (lf 56630687948871) (lf 12885426220) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 1098955282677489676) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887652997285959254020) (lf 3522871) (lf 8117396131735627300876) (lf 9887652997285959254020)) (node (lf 8633913991695749628042) (lf 1135043458626453624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 117659958689846) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 105014769811498) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220755) (lf 3342685) (lf 882786897804951572) (lf 1220755)) (node (lf 134153036562580) (lf 7379481339386699038744) (lf 134153036562580) (lf 134153036562580)) (node (lf 135804116066455) (lf 131954818023496) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1062957277017636932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 900799095143686160) (lf 9002893906963499352106) (lf 12550643867)) (node (lf 35738222026797) (lf 1116978477548273692) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 12818571352) (lf 1827023) (lf 1827023)) (node (lf 9445872513899808129212) (lf 1099008064269221996) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 107762072780933) (lf 3195157) (lf 1062964968028782600) (lf 107762072780933)) (node (lf 12953329821) (lf 1116999922857476160) (lf 8707755023276515573828) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 15033172012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 105013293285396) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3522881) (lf 891789699013197836) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 9664036880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096329) (lf 8265006138411358617658) (lf 7584096329) (lf 7584096329)) (node (lf 16309182643) (lf 122607492726834) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 3342697) (lf 7231889380094826070054) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 7379562404179991855128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 9298276015816687157320) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200461496) (lf 1098987173548294214) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 51129237020685) (lf 13087473688) (lf 9002857882564526833714) (lf 51129237020685)) (node (lf 16980091067) (lf 7379562406379015110684) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 108864469516296) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 801722100888010760) (lf 2105583) (lf 2105583)))) (node (node (node (lf 40133852274697) (lf 3490079) (lf 666609716570521612) (lf 40133852274697)) (node (lf 160535408902148) (lf 15033720928) (lf 1062970465587003480) (lf 160535408902148)) (node (lf 48933166948361) (lf 1135043453861691436) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091621) (lf 860290894061338662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956877) (lf 3260747) (lf 8117315071340380995604) (lf 9731956877)) (node (lf 1974465) (lf 113259361976336) (lf 1974465) (lf 1974465)) (node (lf 16309215443) (lf 9150566947541339553850) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 122607895380024) (lf 16980582645) (lf 16980582645))) (node (node (lf 13745439023113) (lf 3252619) (lf 9002857875967457067046) (lf 13745439023113)) (node (lf 12953526455) (lf 9298059816646293913624) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 131956428636256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 990907373118521426) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 13087506460) (lf 7453331383668640809016) (lf 121506840682637)) (node (lf 1581121) (lf 131951865233436) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 129749620613128) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 882798990016725000) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 990893079265738760) (lf 1138821)) (node (lf 1319067) (lf 119857706909740) (lf 101162049798200) (lf 1319067)) (node (lf 1613893) (lf 12214255660) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 909832137485139980) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3506479) (lf 8117333081340843999244) (lf 13624270987)) (node (lf 58827831877675) (lf 1008926176385433690) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439435) (lf 105565330604086) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 846770194809847850) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 8707691946493453205524) (lf 7748434236364146507923)) (node (lf 12685041813) (lf 9150287705672744402968) (lf 12685041813) (lf 12685041813)) (node (lf 134155184144532) (lf 9150548936441364922432) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781975) (lf 945863686705791044) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165338640532) (lf 3441023) (lf 9002839863767970807850) (lf 101165338640532)) (node (lf 138001394393267) (lf 9150593950447406153752) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 9150666042126304673878) (lf 15101304989) (lf 15101304989)) (node (lf 139105067049149) (lf 134155384815704) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 1062957271447273480) (lf 1409359877)) (node (lf 2214830105) (lf 1135007172595253302) (lf 990895278289256508) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 1116998268757737516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 1004393986301149204) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 702640716170477700) (lf 3359035) (lf 7231970430594467725324) (lf 702640716170477700)) (node (lf 59926403964941) (lf 7379382255796850196496) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 136351656640566) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 1004403883919212594) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268876933) (lf 3440993) (lf 909808495569223700) (lf 10268876933)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 9298086864632337252424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 1098986069003329604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 1008895936393117712) (lf 990885382684606506) (lf 12550627467)) (node (lf 68723570860077) (lf 7379517370382741323804) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 81370235961352) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056887) (lf 765688905285599240) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 134148203937800) (lf 2617319431)) (node (lf 15100813465) (lf 13422362691) (lf 1062957271447568452) (lf 15100813465)) (node (lf 57729259987013) (lf 1008919572671741996) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 81370840555540) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3227973) (lf 990868890010189836) (lf 13892722831)) (node (lf 11745419407) (lf 7084369458605781860368) (lf 11745419407) (lf 11745419407)) (node (lf 1513271053890732104) (lf 109963645616186) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 68727597867109) (lf 882810542673657912) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 3342701) (lf 8707664934791293583398) (lf 5838921751)) (node (lf 35737953558553) (lf 8043645190834743672856) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 131955220676686) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 111057050468426) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 1008913529116033048) (lf 909824988243640370) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 9150449837458353291292) (lf 139101174472861) (lf 139101174472861)) (node (lf 13060808272824844976194) (lf 115461539381256) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056431) (lf 891794094777597960) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 9002677717688710758412) (lf 9740205143286557491204)) (node (lf 56628003266567) (lf 16107724912) (lf 1062970465587101788) (lf 56628003266567)) (node (lf 7047028745) (lf 9150449847353957941294) (lf 7047028745) (lf 7047028745)) (node (lf 138554573168874) (lf 1004411579695415334) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1812111379) (lf 3244369) (lf 6789167512429386874900) (lf 1812111379)) (node (lf 32439284424723) (lf 131951059927056) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 7600959383852160712768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 882808887433527356) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 3449251) (lf 8707755006783841157158) (lf 31337759285257)) (node (lf 1581241) (lf 123155503644696) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 138554572243056) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 122609640210514) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 1008895937198424092) (lf 846777891995222072) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 8855364982673246896156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 134155384815624) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 93465468026888) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 882808885621522440) (lf 1138823)) (node (lf 1826977) (lf 136347495456812) (lf 9003002001051137835064) (lf 1826977)) (node (lf 11953940559313576148996) (lf 864793387331960876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 945832893937762316) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 6936777489418304241676) (lf 7453250302387237781643)) (node (lf 10994736881380318601226) (lf 1080987066810892384) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 981897982089117834) (lf 9298023804341949300790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 1004411579963850794) (lf 1974385) (lf 1974385))) (node (node (lf 1243008891927830546) (lf 3391835) (lf 7453331363877431509012) (lf 1243008891927830546)) (node (lf 16443220153) (lf 864774695634173976) (lf 16443220153) (lf 16443220153)) (node (lf 48934106488855) (lf 9150593972437638709312) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 107758515585092) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 89620667195420) (lf 8117414162626811232298) (lf 3959660571)) (node (lf 138001260109995) (lf 819740897712635932) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 9298276025712291807322) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 1062972122370768988) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 106501) (lf 3326217) (lf 108857557303304) (lf 106501)) (node (lf 2214797329) (lf 1008908582051905594) (lf 990895279094595644) (lf 2214797329)) (node (lf 113812943986823) (lf 963880277192015916) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1004403881905946644) (lf 1925227) (lf 1925227))) (node (node (lf 85771370446980) (lf 3522875) (lf 8707709956493916209164) (lf 85771370446980)) (node (lf 59927477723149) (lf 9150269686876188377104) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998018190) (lf 8855401025763917086774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 891817741525762098) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 3195235) (lf 1062930883168370708) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 8855256894083166552088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 8265123239698251857992) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955257345633878072) (lf 945864786217418822) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 89620398571544) (lf 990885383489945642) (lf 1286173)) (node (lf 68723839311901) (lf 9150404801462079504412) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 105014769303560) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 882782497342062600) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79187223900077411688054791) (lf 3162395) (lf 129749620686856) (lf 79187223900077411688054791)) (node (lf 8265006124671490523280) (lf 1080973872671359048) (lf 108858631192646) (lf 8265006124671490523280)) (node (lf 4899528713) (lf 1117010363385823276) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1098959680724262932) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3162439) (lf 990868890815528972) (lf 13892706439)) (node (lf 131403384971407) (lf 105562780467216) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 9298059835337991585850) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 1004418177973239864) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14429659287) (lf 3457393) (lf 8707691956389057855526) (lf 14429659287)) (node (lf 1405158271937331224) (lf 9298023787849274884120) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104576584825608357357961242) (lf 123159664394326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 111057654505546) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736230924) (lf 1134996726496591896) (lf 1062947375842787378) (lf 85837127663781805736230924)) (node (lf 532543) (lf 8265042150715703230492) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 6376062984) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 81370839941128) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006739467) (lf 3162407) (lf 7748380185467472363532) (lf 1006739467)) (node (lf 12282355879) (lf 16912449603) (lf 12282355879) (lf 12282355879)) (node (lf 13490503876) (lf 8265042160611307880494) (lf 13490503876) (lf 13490503876)) (node (lf 7584211051) (lf 1004418176765280294) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422773267) (lf 3162451) (lf 8707628896098669903892) (lf 3422773267)) (node (lf 1378164161762451474) (lf 9150548910053085855760) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16443400389) (lf 9150485886046581620800) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 1004418178241675324) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 3187075) (lf 8707854085975643488294) (lf 48930482233353)) (node (lf 2039993) (lf 7896134288639582126104) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 8265123242996786741326) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 1099000918718709842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 1134996726765027356) (lf 882806687940509752) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 8855446047466539712540) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 1004393985764278284) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 882803388063301640) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 1098976173398310920) (lf 155653)) (node (lf 778273) (lf 102265520603180) (lf 891813887195267128) (lf 778273)) (node (lf 581699) (lf 837765192095219756) (lf 581699) (lf 581699)) (node (lf 827461) (lf 1004406080392364044) (lf 827461) (lf 827461))) (node (node (lf 2885902347) (lf 3391789) (lf 9002758782482003574796) (lf 2885902347)) (node (lf 8486322024707295297670) (lf 1080977171206242382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 131953073193006) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 105014501376038) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3342675) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 12550824083) (lf 7084252369413516525592) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 123158187999296) (lf 16443482261) (lf 16443482261)) (node (lf 7986667575) (lf 1062954528037240892) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 3441021) (lf 9002812842170206535722) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 8265105198911463276568) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 9150666037728258162766) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 6980100184) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3416479) (lf 103361072824328) (lf 1335435)) (node (lf 1237135) (lf 837769597188259894) (lf 8707746011679214305340) (lf 1237135)) (node (lf 1026930679425286276) (lf 1116994970222805036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1004423672578670604) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3424567) (lf 6936804511016068513804) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 1117024659922944112) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 8855337975369133785142) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 105014769680426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268876947) (lf 3195229) (lf 8707709960891962720276) (lf 10268876947)) (node (lf 1098981675520901268) (lf 1116976278525018136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 103367511432038389123694614) (lf 117661166649416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926621122665) (lf 107764958167108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85232590957988797898440714) (lf 819744752043212816) (lf 882798991359115306) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 981870486713892892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 105014501302310) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131228) (lf 134153237332072) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 111057654333448) (lf 10000375941)) (node (lf 6510092321) (lf 12886237248) (lf 9003074060844199149628) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 1135017065582231596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 909832138022010900) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239499) (lf 3440961) (lf 8707745985290935238668) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 837748699420786704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7584096335) (lf 9150666024534118629430) (lf 7584096335) (lf 7584096335)) (node (lf 16577880243) (lf 122607492595762) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 3211625) (lf 1098959680724336660) (lf 1677910023)) (node (lf 135801968320663) (lf 8043618169236979400728) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 9298167929425630068808) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315284664) (lf 1004423676470984774) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888187405) (lf 900809545872900120) (lf 828760193877082162) (lf 18143888187405)) (node (lf 106115557187741) (lf 8855274910680699322396) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668512) (lf 107764957872136) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138689183988937637950) (lf 1062926485121237000) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 6789068428839538032652) (lf 13356032135)) (node (lf 19596607532) (lf 14362894422) (lf 1062960569982451786) (lf 19596607532)) (node (lf 7047028805) (lf 1135030259721961516) (lf 7047028805) (lf 7047028805)) (node (lf 13429788191944845590572) (lf 1004400584578973734) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140957193) (lf 3162443) (lf 6936723450620822208532) (lf 1140957193)) (node (lf 16174817455) (lf 8265042144118633463824) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 136351925076026) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 1004423675531460664) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 3277173) (lf 8117414160427787976742) (lf 14429905047)) (node (lf 1515703) (lf 8265042148516679974936) (lf 1515703) (lf 1515703)) (node (lf 138003407855819) (lf 131956025983066) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 115461539430482) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 864780749122306076) (lf 9003074055346641010738) (lf 88521223348365)) (node (lf 1564859) (lf 117658213859356) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 6980100104) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 801734195516096520) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 9482761497348356702400) (lf 909828284765110280) (lf 155659)) (node (lf 778263) (lf 1335340) (lf 8707773031077955321912) (lf 778263)) (node (lf 1630403) (lf 837769590141796396) (lf 1630403) (lf 1630403)) (node (lf 134156258156740) (lf 891817738975625228) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 11476770955) (lf 3408175) (lf 7231889365801174908940) (lf 11476770955)) (node (lf 32438747504683) (lf 1117010368419266646) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519691862294538) (lf 9150566940944269787182) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 1099000915765919782) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 3539287) (lf 828743701202665492) (lf 12013756563)) (node (lf 12685090995) (lf 8043483061248158040088) (lf 12685090995) (lf 12685090995)) (node (lf 134155184259220) (lf 8265069192104676802624) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278484) (lf 3359103) (lf 8117396148228301717546) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 9150566928849641881624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 9150566962934502342742) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 129757338239064) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7158066364012550996100) (lf 3424519) (lf 107758045659144) (lf 7158066364012550996100)) (node (lf 1826959) (lf 981884785264377910) (lf 909830485801779260) (lf 1826959)) (node (lf 47834057990151) (lf 963875879145439276) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 1098983321835044876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652997286160605188) (lf 3211577) (lf 828739304229896204) (lf 9887652997286160605188)) (node (lf 4094009387) (lf 5756068777307456864272) (lf 4094009387) (lf 4094009387)) (node (lf 43435743043599) (lf 119858981978166) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 93465468461098) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657349) (lf 3318163) (lf 8707745989688981749780) (lf 86321931657349)) (node (lf 1499191) (lf 95667712540696) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 136352864600136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 1062957271447494724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 10939924496) (lf 891806191687614506) (lf 14698127515)) (node (lf 35738222026781) (lf 6715398554930970476572) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 105012755791880) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 1099008059235991647) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1105927) (lf 3277077) (lf 120952453791752) (lf 1105927)) (node (lf 15100813469) (lf 1135012670153392192) (lf 107759119564868) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 16107044908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 122605479329812) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3547567) (lf 8707754992490189996044) (lf 9731956875)) (node (lf 11745452199) (lf 1116971880478507024) (lf 11745452199) (lf 11745452199)) (node (lf 6510157841) (lf 8855301948771138011194) (lf 6510157841) (lf 6510157841)) (node (lf 9224480056519836713138) (lf 1062972119552196658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 3178861) (lf 8707628905994274553894) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 105563317338136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 117661569302606) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056315) (lf 1099000917913403462) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 963859940656201752) (lf 882803390479368242) (lf 51131384569877)) (node (lf 139100906021021) (lf 105563585773596) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 122608834625544) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 828743699054886920) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9739988966106397196292) (lf 3522847) (lf 8117234002149041668108) (lf 9739988966106397196292)) (node (lf 1368103) (lf 15033983072) (lf 129749620686936) (lf 1368103)) (node (lf 57729259970569) (lf 8043600166933097791534) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399416036) (lf 882810541465698342) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805715085) (lf 3342667) (lf 747678908983590932) (lf 10805715085)) (node (lf 1974417) (lf 117657408552976) (lf 1974417) (lf 1974417)) (node (lf 14430134419) (lf 9298167921729048674362) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 1098983324787834936) (lf 16712114405) (lf 16712114405))) (node (node (lf 48929945346069) (lf 3375481) (lf 882796792335859750) (lf 48929945346069)) (node (lf 106115288719513) (lf 113259898847256) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 136354475212896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 1004423677276291154) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 7748479288848530505784) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 136349911810076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 134148203733000) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 891806189405683720) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 101162049536008) (lf 1204357)) (node (lf 1319063) (lf 123156241842220) (lf 1062950674377670712) (lf 1319063)) (node (lf 1459221259681833026) (lf 1008906378532012076) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274567) (lf 909804096918732812) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3522863) (lf 765688909446594572) (lf 11476885643)) (node (lf 58827831894059) (lf 1080983768276009050) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461643) (lf 7600923349557583544374) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 882810541734133802) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 3277145) (lf 9002839851673342902292) (lf 1220629)) (node (lf 16443220147) (lf 9297861658262689251352) (lf 16443220147) (lf 16443220147)) (node (lf 1761367) (lf 8265123235300205346880) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 945863680263340100) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808427158) (lf 3473791) (lf 7231970447087142141994) (lf 101165808427158)) (node (lf 103916399583387) (lf 9298167903037351002136) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 8855446081551400173658) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 120959097700444) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 73733) (lf 3227913) (lf 1098986069003108360) (lf 73733)) (node (lf 2214830097) (lf 864793393975787578) (lf 103361073053756) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 1135012667535654956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 1004396185324437524) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 702640716170477700) (lf 3391803) (lf 846753701665669132) (lf 702640716170477700)) (node (lf 4094009357) (lf 83572547584016) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998051014) (lf 8265069186607118663734) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 1004406082942500914) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268876933) (lf 3490145) (lf 9002920916466635718676) (lf 10268876933)) (node (lf 65424633258023) (lf 7600878297068635340824) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 1099000917779185732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 1080953530431176720) (lf 93465468403754) (lf 14698111115)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 122605478772744) (lf 8657838173) (lf 8657838173)) (node (lf 1056879) (lf 801717702841434120) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 120953259130888) (lf 4764803079)) (node (lf 12953329809) (lf 13423370312) (lf 1098986069003403332) (lf 12953329809)) (node (lf 40136939708425) (lf 1080977167783411756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 122605479460884) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3260741) (lf 76972793987084) (lf 11745222795)) (node (lf 16040452263) (lf 7379517363785671557136) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256589701136) (lf 7600959380553625829434) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 13724936103172250681444) (lf 1004410481391730744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 3285391) (lf 9002812839971183280166) (lf 10268893331)) (node (lf 66524816023607) (lf 8265006119719660945432) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 136353267253326) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 122609103208522) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 1080953530968047640) (lf 9002920932959310135346) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 9298023790048298139676) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 115455096930312) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 909808493555515400) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740205143287027277830) (lf 3260709) (lf 6272640659568023879692) (lf 9740205143287027277830)) (node (lf 56628540137479) (lf 16644333688) (lf 1099008059235991656) (lf 56628540137479)) (node (lf 57730333745161) (lf 9298023799943902789678) (lf 57730333745161) (lf 57730333745161)) (node (lf 138554371817700) (lf 909832139229970470) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3260753) (lf 6936741465019331723284) (lf 3422724115)) (node (lf 63225878470707) (lf 136349106503696) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832787653) (lf 8043681241621995257920) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 1004410481660166204) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945329673) (lf 3473785) (lf 91266445148198) (lf 48929945329673)) (node (lf 12953526425) (lf 131951596797976) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 138555109113976) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 1062972121699680338) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117288054694580748428) (lf 1008913529384468508) (lf 8707709980683172020280) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 9150512887853136592924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1062942977795899400) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 891816085010481160) (lf 1204359)) (node (lf 1269911) (lf 138549404860460) (lf 1062950674377801784) (lf 1269911)) (node (lf 1459221259480481796) (lf 900822184887795756) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 1004418175020449804) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3277107) (lf 801717705391882252) (lf 1155085)) (node (lf 102816082649227) (lf 1117015863829921888) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053955576127045770) (lf 109963377180726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 909832139498405930) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243006692703223812) (lf 3440987) (lf 7748479269057321205780) (lf 1243006692703223812)) (node (lf 16443187349) (lf 900803493190008856) (lf 16443187349) (lf 16443187349)) (node (lf 103367511432038939215151174) (lf 9298167925027583557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393833) (lf 122608700555332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 102265520676922) (lf 846770195413827626) (lf 6107144219)) (node (lf 138001260044443) (lf 864776894657429532) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 1098999263142862940) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 108858631045128) (lf 4630618117)) (node (lf 4362346521) (lf 1008913531397734458) (lf 8707854098070271393852) (lf 4362346521)) (node (lf 127008023060679) (lf 981894675969933356) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 1004406080929234964) (lf 7449976939) (lf 7449976939))) (node (node (lf 85771571798148) (lf 3277117) (lf 9002857861673805905932) (lf 85771571798148)) (node (lf 11068532865973856059404) (lf 702640709660016656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8781650092016033906830) (lf 8265123229802647207990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1004411580500721714) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286293) (lf 3260771) (lf 1098959680724205588) (lf 1286293)) (node (lf 101717107957927) (lf 9297978751853001097240) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 8855419050058031251528) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554745) (lf 945864779774967878) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 83567380365336) (lf 8707854088174666743850) (lf 15944730714125)) (node (lf 68723570745373) (lf 7084387479601361141788) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 105015306240008) (lf 140752589668572) (lf 140752589668572)) (node (lf 1007711) (lf 891789696731021320) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 134148204068872) (lf 11208351879)) (node (lf 1368227) (lf 1117002669690388552) (lf 1062958370959065158) (lf 1368227)) (node (lf 57730333745223) (lf 1135024762163740716) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 1099000914557960212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3211591) (lf 8707854071681992327180) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 113262180548666) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 101160975851576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 3482023) (lf 7231970444888118886438) (lf 12282159251)) (node (lf 1405189058732695606) (lf 109961363914776) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 104576584825608357357895706) (lf 131955757547606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 1135014318682636312) (lf 1098976173398622258) (lf 86322065875085)) (node (lf 516155) (lf 8855337961075482624028) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 14965997576) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 1062930883167813640) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1812045835) (lf 3211559) (lf 747674509863337996) (lf 1812045835)) (node (lf 11745419399) (lf 16913031292) (lf 11745419399) (lf 11745419399)) (node (lf 13490503876) (lf 9298059828740921819182) (lf 13490503876) (lf 13490503876)) (node (lf 7584211047) (lf 105014501244966) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570256915) (lf 3195219) (lf 9002776801278559600660) (lf 5570256915)) (node (lf 1378164162030886930) (lf 9150593946049359642640) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 14161584277) (lf 9298059838636526469184) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 105015977639996) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092846089) (lf 3219847) (lf 1062940778773151782) (lf 48932092846089)) (node (lf 16711622809) (lf 8265069170114444247064) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846489067610) (lf 9150566958536455831630) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68726792364093) (lf 120959097602136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 1135014318951071772) (lf 8117450199120411656248) (lf 8117414157133615890572)) (node (lf 12953526433) (lf 9298167905236374257692) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 860280996711710732) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 909824986230177800) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90119) (lf 17248952545) (lf 846777889042399240) (lf 90119)) (node (lf 221199) (lf 102259078152236) (lf 891813888269008952) (lf 221199)) (node (lf 614467) (lf 864786790262095916) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 882810539720867852) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3457325) (lf 6567806579146423091212) (lf 5033517067)) (node (lf 1515687) (lf 1008923975214694486) (lf 1515687) (lf 1515687)) (node (lf 12175328519692063694914) (lf 136351119769646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 1062954526560845862) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3359063) (lf 7305739396888977145876) (lf 14161191059)) (node (lf 16308986035) (lf 7379400274593406222360) (lf 16308986035) (lf 16308986035)) (node (lf 16443285653) (lf 131954281152576) (lf 16443285653) (lf 16443285653)) (node (lf 16712130803) (lf 1098981670956818492) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107194376) (lf 3473789) (lf 6936804527508742930474) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 9150548914451132366872) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 9298239990318203011150) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852565098911132447113276) (lf 14966128728) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1062952873400696840) (lf 1597579)) (node (lf 1564823) (lf 864791194952532022) (lf 9002893916859104002108) (lf 1564823)) (node (lf 1630279) (lf 1135009369000722476) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 105012756545548) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9887652990688889487364) (lf 3473719) (lf 7231952416195958210572) (lf 9887652990688889487364)) (node (lf 1053937981793255562) (lf 1135039058432458864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 9150485880549023481910) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 122606955724842) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 3244381) (lf 9002857866071852417044) (lf 10537312403)) (node (lf 134152768077972) (lf 1134990677302935576) (lf 134152768077972) (lf 134152768077972)) (node (lf 135804116164807) (lf 119860189937736) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122617) (lf 107759119622212) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361555) (lf 837759150552727568) (lf 882798992432857130) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1008892084880769052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 122608700391487) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 134148204068959) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 1098989367538040840) (lf 13221601413)) (node (lf 10805813401) (lf 13087801408) (lf 891820484265033796) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 13825065004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1004413777510744084) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3473729) (lf 9002893890470824935436) (lf 3154239495)) (node (lf 11142328850567594852390) (lf 864770297587662864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510206993) (lf 7379562422871689527354) (lf 6510206993) (lf 6510206993)) (node (lf 16846315731) (lf 1004423675128807474) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 3260777) (lf 9003074038853966594068) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 8264979098121896673304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 9150666034429723279432) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708437688) (lf 108864469794886) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129505521685) (lf 900827138058944536) (lf 9002839868166017318962) (lf 51129505521685)) (node (lf 139101174472891) (lf 9150422815860589019164) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 107758515421192) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 1098955282677071880) (lf 2105595) (lf 2105595)))) (node (node (node (lf 891803995751956615) (lf 3408159) (lf 6936642381429482881036) (lf 891803995751956615)) (node (lf 160535408902148) (lf 14631067738) (lf 990907372917162066) (lf 160535408902148)) (node (lf 4899512329) (lf 1117024657037197356) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594314358828) (lf 860288695038050342) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2214731785) (lf 3195211) (lf 7231871355800711905300) (lf 2214731785)) (node (lf 16174669969) (lf 9150485859658302554128) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 138550948364346) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007283) (lf 105015709335608) (lf 2007283) (lf 2007283))) (node (node (lf 7896026202252887867526) (lf 3309941) (lf 846767996390572070) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 8855337958876459368472) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 136354072559706) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 115455096979538) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 10940022812) (lf 7231970454783723536440) (lf 121506840682645)) (node (lf 1564855) (lf 119857237147676) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 14966128648) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 828755793682972680) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162371) (lf 945857082320945160) (lf 9518817189505810874372)) (node (lf 778255) (lf 548908) (lf 945857082723811384) (lf 778255)) (node (lf 1663171) (lf 864791188308672556) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 891789698409218060) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3440943) (lf 7305676342096147333132) (lf 13624254603)) (node (lf 58827026571307) (lf 1135024766928781398) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 7379535399074901999670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1004400584847409194) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 3178841) (lf 8117396136133673811988) (lf 14161240211)) (node (lf 12416606357) (lf 8264843990133075312664) (lf 12416606357) (lf 12416606357)) (node (lf 134154513055892) (lf 8855365002464456196160) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880279) (lf 909834883244310596) (lf 16577880279) (lf 16577880279))) (node (node (lf 87971199107220) (lf 3383707) (lf 828755796904312874) (lf 87971199107220)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 8855446079352376918102) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 134153237332056) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3457287) (lf 990899676335603720) (lf 1089541)) (node (lf 8191210140627507527822) (lf 1080963977066709046) (lf 945859282820808764) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 1008911876090232876) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 1098955282677751820) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720907) (lf 3277113) (lf 8707691942095406694412) (lf 86321394720907)) (node (lf 3020251149) (lf 6715299469142098378768) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 123157516910646) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1062972119015325738) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537345173) (lf 3375457) (lf 9002893894868871446548) (lf 10537345173)) (node (lf 31339772796967) (lf 8264925054926368129048) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 138551887888456) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024313) (lf 1062972120760156228) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627475) (lf 13087408144) (lf 8707755008982864412714) (lf 12550627475)) (node (lf 68723839311931) (lf 95667980976156) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321753) (lf 81368088477704) (lf 6510321753) (lf 6510321753)) (node (lf 9445872510601273245884) (lf 1099008066416705644) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 6980042760) (lf 1006706695)) (node (lf 10805780625) (lf 1135012667535679552) (lf 1062957271447437380) (lf 10805780625)) (node (lf 1646665) (lf 16643981356) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1004423673115541524) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3178821) (lf 9002902897670079692812) (lf 9731956871)) (node (lf 11745452175) (lf 1134986279256424464) (lf 11745452175) (lf 11745452175)) (node (lf 7583899665) (lf 9150449853951027707962) (lf 7583899665) (lf 7583899665)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 3195245) (lf 9002776811174164250662) (lf 3691175943)) (node (lf 9076653868811560468630) (lf 7600923333064909127704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987383320) (lf 119860592590926) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389615731) (lf 1004418179181199434) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 963877532842246168) (lf 9002893911361545863218) (lf 51131384569869)) (node (lf 12953559197) (lf 8265006121918684200988) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 111063492804616) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 846758097832804360) (lf 2105535) (lf 2105535)))) (node (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 666609717644263436) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 16107462768) (lf 134148204068952) (lf 30239724199943)) (node (lf 7047159881) (lf 8264961095818015064110) (lf 7047159881) (lf 7047159881)) (node (lf 1135039063399416036) (lf 882796792805621798) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 87970662170764) (lf 3178833) (lf 8707610881700160389140) (lf 87970662170764)) (node (lf 131954281660560) (lf 119856431841296) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 9298276008120105762874) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 1099000916973879352) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759301641) (lf 3408249) (lf 8707745999584586399782) (lf 31337759301641)) (node (lf 136902151184567) (lf 117657945423896) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 138553498501216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 115461539561554) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 981874339434151964) (lf 846777890921480248) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 138548935098396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 134153237331976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 909820588183601160) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1062950674377408520) (lf 1335429)) (node (lf 1319055) (lf 131952334995500) (lf 1098979471933505592) (lf 1319055)) (node (lf 1459205866317692932) (lf 1116992771199516716) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047274535) (lf 1004413776973873164) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3162419) (lf 8707628891700623392780) (lf 13624369291)) (node (lf 10994736874783114616842) (lf 1135026963804553306) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129207314768011) (lf 8265006136212335362102) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 882798991828877354) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 3293529) (lf 7231970434992514236436) (lf 10182728842672787832836)) (node (lf 16443138197) (lf 819738698689380376) (lf 16443138197) (lf 16443138197)) (node (lf 48934106587207) (lf 9150566950839874437184) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1004418178778546244) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165808427156) (lf 3506559) (lf 7748479281151949111338) (lf 101165808427156)) (node (lf 138001394393259) (lf 9150666008041444212760) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 9150593986731289870426) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 120953259155548) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 909835981346619400) (lf 4630585349)) (node (lf 4362346525) (lf 12483584058) (lf 1062952873400926268) (lf 4362346525)) (node (lf 118211393167559) (lf 13422362668) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044872) (lf 1004400583371014164) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 79174300680324) (lf 3473723) (lf 8117414146134136815628) (lf 79174300680324)) (node (lf 7315365933) (lf 7895891089861657165840) (lf 7315365933) (lf 7315365933)) (node (lf 999912930287337614) (lf 8855364996966898057270) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 882810542271004722) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253525) (lf 3514795) (lf 990873288056700948) (lf 1253525)) (node (lf 93696104730989123407855638) (lf 8043600154838469885976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 909835989198389318) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 1134996725959720976) (lf 1062942977796276266) (lf 14698373275)) (node (lf 35738221912093) (lf 8264961085922410414108) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 105014500835336) (lf 6510321697) (lf 6510321697)) (node (lf 1056863) (lf 828739301008310280) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 1062970465587003400) (lf 2617368583)) (node (lf 15100813457) (lf 963880284506996808) (lf 9003074065242245660740) (lf 15100813457)) (node (lf 5973286983) (lf 1008923970718318636) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 1062972117538930708) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3293509) (lf 1062926485121859596) (lf 13892706443)) (node (lf 96218744414351) (lf 9150404794865009737744) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052682723344) (lf 8265042167208377647162) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 13724936103172250681444) (lf 1004411580903374904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893319) (lf 3375473) (lf 6936804525309719674918) (lf 10268893319)) (node (lf 66524279136281) (lf 8855301930079440338968) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978123) (lf 138552290541646) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 1004423676739420234) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280076) (lf 1116982327987077144) (lf 990889780731117618) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 109961632350236) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 122609640030216) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 81369766199304) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740205143287027277828) (lf 3309861) (lf 6936723446222775697420) (lf 9740205143287027277828)) (node (lf 1324114368627269638) (lf 16644595832) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490503876) (lf 109962840309806) (lf 13490503876) (lf 13490503876)) (node (lf 138554573168868) (lf 1004413778718703654) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570207763) (lf 3293521) (lf 7231889370199221420052) (lf 5570207763)) (node (lf 1378133375436873746) (lf 138548129792016) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16443482323) (lf 8265042170506912530496) (lf 16443482323) (lf 16443482323)) (node (lf 2072821) (lf 1004411581171810364) (lf 2072821) (lf 2072821))) (node (node (lf 48932092846101) (lf 3506553) (lf 1062940778773020710) (lf 48932092846101)) (node (lf 16711688377) (lf 136349643374616) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 8265105228598277226574) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1098993770618060882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 1080953531236483100) (lf 9002857885863061717048) (lf 8117414157133615939732)) (node (lf 12953559225) (lf 9150548916650155622428) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 1004384090159480844) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 1098971775351734280) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 909830483788398600) (lf 1335431)) (node (lf 1269903) (lf 864786790463569966) (lf 9003074058645175894072) (lf 1269903)) (node (lf 15369576645) (lf 12482723884) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 105012756414476) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582155) (lf 3309875) (lf 801717706465624076) (lf 24740152582155)) (node (lf 129205167055019) (lf 1117015865977405536) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173196812426) (lf 7600959378354602573878) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211049) (lf 1004413778987139114) (lf 7584211049) (lf 7584211049))) (node (node (lf 1243008891726479364) (lf 3490139) (lf 846758099712180244) (lf 1243008891726479364)) (node (lf 16443220117) (lf 10200907800) (lf 16443220117) (lf 16443220117)) (node (lf 103366625961301253300994070) (lf 9150666030031676768320) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295513) (lf 990899682979577924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644179) (lf 138549404860483) (lf 8707709972986590625834) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 900805692213264412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 9298240000213807661152) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 1099000919389798492) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 172037) (lf 3244301) (lf 1062958370958917640) (lf 172037)) (node (lf 6509830169) (lf 1080966176089964602) (lf 9003002003250161090620) (lf 6509830169)) (node (lf 118210990497927) (lf 1008916274136809516) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255283307) (lf 882810540257738772) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3350935) (lf 7305793435686459179020) (lf 1171471)) (node (lf 1433647) (lf 7084252365015470014480) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 9150566945342316298294) (lf 6510207049) (lf 6510207049)) (node (lf 16443662547) (lf 909832140035276850) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220741) (lf 3309923) (lf 990873288862040084) (lf 1220741)) (node (lf 135802102669463) (lf 7084387477402337886232) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 9150566955237920948296) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956283577) (lf 1004418178912763974) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025429) (lf 878301993096364056) (lf 1062942977796407338) (lf 33537051025429)) (node (lf 11658900734477227884572) (lf 7379535384781250838556) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709958095008) (lf 122607492284424) (lf 123709958095008) (lf 123709958095008)) (node (lf 974959) (lf 76971719622664) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 1099008059235991560) (lf 13355835527)) (node (lf 1400995) (lf 13825761358) (lf 1062958370959196230) (lf 1400995)) (node (lf 48933166964745) (lf 1008926169741606956) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623630630956) (lf 860280998456541222) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 1062926485121990668) (lf 7600842263877932630150)) (node (lf 1581231) (lf 109960827043856) (lf 1581231) (lf 1581231)) (node (lf 12470512453668972421186) (lf 119859250413626) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114419) (lf 105015709204536) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 3539313) (lf 7453331373773036159014) (lf 14429642899)) (node (lf 1405189058262908952) (lf 7600959361861928157208) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 104576584825607806998102042) (lf 136353804124246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 1062972121162809418) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 89620667007004) (lf 990889781536456754) (lf 121506572230805)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 120952655151112) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1098959680723648520) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2885787659) (lf 3162411) (lf 8117315066942334484492) (lf 2885787659)) (node (lf 15503581351) (lf 981897979403911246) (lf 15503581351) (lf 15503581351)) (node (lf 1646790) (lf 113261375242286) (lf 1646790) (lf 1646790)) (node (lf 7584211023) (lf 122606687289382) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3227987) (lf 801722104512135188) (lf 5570453523)) (node (lf 12550856883) (lf 702645107706527768) (lf 12550856883) (lf 12550856883)) (node (lf 16443400341) (lf 113262583201856) (lf 16443400341) (lf 16443400341)) (node (lf 8121147479) (lf 122608163684412) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 3375485) (lf 1098969576328986662) (lf 84626873552489231146975240)) (node (lf 12953526425) (lf 8855364980474223640600) (lf 12953526425) (lf 12953526425)) (node (lf 1567305453124927516) (lf 8855446074954330406990) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658419804) (lf 120952655151192) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 95662008287276) (lf 882806689014251576) (lf 270363)) (node (lf 17248559289) (lf 9150666010240467468316) (lf 17248559289) (lf 17248559289)) (node (lf 893029) (lf 765688908842614796) (lf 893029) (lf 893029)) (node (lf 17249050817) (lf 97862440861704) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p35583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350a585cb0b156e0284590533b96262aec0508b24a6734ce40be817520c94ce6854817320d54cde23685f708354cd67f390f302ea462a999c7d10f8e1d22998cd651ae615d46b5532f82b614c220ec03d083917f60438298883b17f420e48d7925a235a996c213043a0652995c0f7007e4b44994d2c30239213e496884ea64f2364428c8bf10a14c962eb85d90ee112e62d280d309714c8e1f1880b04b21002990c80b0b854c7e34083e101820b221f9c7e907b609141dc83f2a63b1fac1f84419880617f420c531b80fe4be298cc5fb0ef2199298bc5ff0c8601fc979829710fe21ba98ac40d0b5616a4226530990164c22989c17d02ea4412988c17502394c3e16e809301ba1272986c087052d225e4bd8896a617312c32e8d6ea613169412c85c4a60f093c982c0d301dd065e30185ff24ad064e0c98215032d4c0e08884f2866f0f7c19b53018cbe2342538c3db14e14bfe01b8418a5fb103402f80dd08994ba6047849aa5af06b40d4849aa5ab16a40af802d034e08ba966c4d1098a2baa965c8c11117263c44552c9843208ac077485f9306217a954c7610ebe17ba05ec64f0d3102e605c801301794a9e047849ca52b06742ae52178b5603749535211811e127a907c76709de15b276ec6530bdd29ee4648935926e24d2538c24507e90db60228101005909460ac825106da06524a8c75d03460e2a472c3e50eda213634387e2906716942c985c09053169c1f2876f0fc52096024842483fb1ba43d441fb83f6084c0fe481f81ea047a40dc5f904d12066133881580e22046438865f92fa20ca135c2b704d501be9098289202200d4037920b1052462c04385f1102a182490a881f04ce21d440d884d10e620644a8886f102223ec407864125aa485c41286a10cbd209632084071dba3b843bb8779242213d4281920f221a1abc07b92c911ca20940ce84e49053404401a88150c124854037920b0bba175c1669295054d207e2ee85d705624b5c954918a902b404401a85f104d240448fd846d006a01bc90584070be221dc40f88d708351d2e3b287e28e8f1d2c3e4874689af07c405d406fa5fa4b5490b85db0bae01bc201840923f6483c3049215093e15842b292110eee1a8453d8a710ff61e92037d2fd202217c42ed85d700de47ec3049215093a20a4854804704d21a8480884730bb6175c97e849d094621c440a88f109ae236e07080b69053128c15c826710e2205447884732601209e2e4814da5c621ca037d2fd0bb6175c24f806f25aa4bf4808846d0826176c2eb85d5093a1204284851309b6159c27481151a4a0534026805525d10536209901108da4bfc467881111b6120425188d1102a20cc94c814d029201ca0a6d0110bb6175476f8ee31dc2481428f844b0962241c0318829045e214c118818100e501be96a9217202211b497f88d1102a20cc467881111f6104c76e8ee1260615442b092cb241e1abc27284df0012053407e84810ae616342c5858517ae34bc69482390fd216ec966893301c6209c037885703014c0e97e85db0bae127a980c0e50d42135a97fc5f108354bf6808808f215200c404c918b055e01e42f8826710e6206441f92f8a5f71ddc33252f980624bde07280a6a52b107c94a52f58f4619ca20ac40308294a563209294a5e700ec978c2b904d54bbe3208660a5db0ab413552eb88061072974c44b24094b9e1238190a5cb106433288d325c725ac4a852e18ef21b6a96ad2d50c1647ec02185f104d14b7e46b881f25bb21dc13352d590ee207c46b860b23f6010c20192d4a5b7206c4b286daa5b31c5c0b2834aa5ab17c420e52958c12485496b92130be2175403c84070d424b54330929509154b5e15882b92316023485452d5804e006c25184a508924812412c11f023a003c119814503ae217442f8829104a219442a8211009e0612969c0f7023d4b46301826aa59f1c5c0b28530a59b08e410885bb10ca263c49752cb8aa2158490784090d5e03dc27252c989ea483c07b92c784d64b1608f92c390ea4b064aa884c91cb17fc01d840704d621bc43988111032239441f895109164afe05384c90cc14af60238424a577072c05652b982921bfc0c292b78e7225de42c893712ed4ad63b1856ca563023405946678b4a1712331c40f2561172633385c90cc54ace3208664a563195c04c849ca55f1db41d052ad8b9a18ca955c08d25530b34153410182060404117529d8a561c6246ec617253a18d443dc8dd10f54a9e34b84b88f5f16ac34b84bc8f5b1eb43e387aea54b018c01652a38b5612e2950c97b11c94a7e40888daa53b000430b8276a537236c46ec97b128521fe4bd887e916323744734823904622c2480c81b12014a6630a8432928b20544a2489d9036227246ec81511b94a5e332929591ca25ec4a6487d92fa21f244dc97b10f5220644d896b11014a4e30b86348cef092405881f482bf057c0b1802c8ce719dc2eb867282af05840ae802c82ab055c0aa802ca5231d8c0d6856ca51f0f6c1f9528d814203a2945c25d05ae0a8a944cb771ada14ec6af5287848e05640ca5285835206b424f5221a50a48842379222a50b119c2329024861309742f0830905094a0e398817d16ed4a063e787c703560e8a93fcd2909a22b7a93ec4cb0982354293dc05d00c208ba20bc403082d49e601a803f00763ec293bc24507e1) (ReplayFast.packedGroup 6 0x4ea621b84bb0fb214ca9d3c237274b1fd494753a384ae199a9d0c7bb07194e7e42388c88b2b16549c9539d8fee4a3a9cdc08f01754e663b1856e92bf232c4af539784ae170a42ac85f10a94e5612b85c0a72709342e1539190b223229c7c20707194d9e34282caa69f240446a53498ea6156a99bc22503294c861298666a63b235c432531b812202649515317903a2192988c21112794c3e34584baa61b18049c452ff89f24b3a97dc247271d4bb634586aaa5cb10dc29952d188064b9295dc461269d4ae6207930e903300d440c52ab8a824ae294cc03326214a5601c92baa51b180c97052778bf64bea4ccc235251917062d285c0932f00dc99b484d8ec221324cac25d26cd264e1f0934893231694990498f87b64c724c6c2b9262d260e20192fe93031914986497d85664c6a4bdc59f252925ce202929892d700fc968495d8c064bb240fc041103d24de384874083fb1fe40fe492d84be4aaa1fac3db07e90b261f082c8891f101c2474431880a10c221ac40508690ce61ef833885970f8416542c587c20b12245c40709150cee1ef833a858f0f84163491f87b649da1f8c3db07e10fbe1ed83ee87db0f6c1f648cd8082105a271c40909c510ce202843289bf102426f44e78812139a270c40909c115762cf855c90b7233442d48cb919a232a45dc8cd117522ae46688aa912b233444a4889919a2222108c9370421218649b8860917f24dc48f4847926e211a42cc93710b1003e45f800e90f322fc43c4845917e211241dc8bf1075228645f88a0903b24b440e4917925a245a47bc92d11ed210e4968842920724b4481482192ba20824adc95d12b522464ae8890910f2574443482d92e620b2484c973121125964c189809237260c48d48b5930622d2442c983110924e64c789389057263c4154907931e241a459c98f1165228e4c788a292ab25544b2492992aa24a248ac955122922f64aa88bc915f2554457492792d6249a479c96b11e523a64b588e8907f25ac41f491192fa2442478c97d11e122b64be88ac90d725ec43541a592f60692407c97b101d23ee4bd88fa8f8b26543e2494193321f1249fc9910f8924f64cb87c49277264c3e24939931a1f122e9c93d0ba521b649d85d290d724e42e948699282174a432c93f0ba50846435821090b721b4108482f90d20842415c8650421069642d81a480b720ac02d482d905a016a410c82f00b5003e410800e903b20740074817902e003a409c813001d203e407800e84d717ec135438b87ba0e2a1c6c3dd0719157e2cf855e8ab7167c2ad451d8b421472290c5a10a4114962d085248a3f168428f45238b42148a244c40709111236203848c890f101c24344e5881213922ddc59d0b754e0612f9380a6f309149bc537387ca4dca95ac5a7256917162d285c4a6a30f8c9a8532f8b524cba9a9c3e526a529c63fb8a708bfb19142fe52d7881e4b5a974c40f25d14c0e3659302a423103c90852f38bfe4bca419c24d106525461ee8950a54f103c95348258816209295ec40b2579483e2d3920ea55f0f9495752918b1e4a4216ec3e905b912f62d584bc8547097c15142a784be0a9a152c25f0549109620584248ad3169c2b444a1881e128224dc40f093512662078498896f16ac25b44b58b5612d225dc5ab09750d261f38348869b0f9c1a6434f87ce0d3a1d3c3e5074d0e861f283a0873f0f941cf428584ba0a12154c25f05514a2e048928a89e71044279444b881a112a29ac5a90a6914ce2d485328a6316a4298434787ce0d1a1a5c3e706950c2e130830a8557097c155444d881a1132224c40d089111162068444888f1034223449d881e127224fc40f093d14b62d4852c8a5f16a4297440187c610022b8c5a70ae115b62d3856c8ad7169c2b5456f8b4e15ba942c40f250916fe2d285be8b7b16942de45c38b4a170a9bdc40d26f54d0e12f9342a59f16a496752d987ce4b6242bc97310ad4e3e098818e90cf219c108538d8082106a9b2c0f726c9242e49b890a914b25cc452538b80ba08ba9c3d3870db14e2636c841b270f235c4b3538581ea4d929c1c1c921054e061678091054d4dfe4278966a6fb19a433585eea6f70194312844c81b309843b2875f0615035606c80d50059106e201841aa6f316743fb85ba8b8316442e053778ec6163c3d45375846e0eb40cd81d490c723344315361848a4d829b9c765074143a68749163039241f29b8c6890d0e17ba9b7c3e702b20d1a9b6c93312e325cc4b8536ba04a3f0c0e48fdaa6d34da49b581cd039e3ec29b5cfd903923f029b4cfcf1f72072c8115367859a0a929b2c40300820474993841aa6ab4d545e98bc707562eaa9b1c5a90e2610f429953618b3a1fdc2dd8a7b251d4d569aa8c33075a3092875c045256141fe875907f039245921d1c3e507454d7e109935d843a06329adc21b045206329acd2e7048e08740fb53578c46187c3f1535587620edc66753538eca0e8a426c7fb10994d463ff8400a69f185402a8635269b01cc9a5c949107324b441c534981820b2a1d2c3e507494d1e1f2876507494d160d581f8a687195c04c82a8a68317dc31a533f8d2a1a442f7533b80fe0a622e2c8070b892c2e56f8bd7014230da57dcb0b26762bec2a48d24a677150429f8d2c96174cec585853d16b92fde2a48d3495f72fdc62d80a115f54cf62a0853b0a7e)) (q (ReplayFast.packedGroup 6 0x542e0bb8e7c8e4f1ac43938e62a95b03dc07a8e791cc64ec61f283e71ceb0444365830a9a3f192c3364b9d8ee60f5a393c3e507ce1ab4357830b022239e2198ce312a163a1c68f831f1d16180c39383311bf20ae49d84727863e3a2c1f283e30ee61ddc1eb81ef1d010cc6718950b1d0e39d468f83131cc60c7c74586b10632399c1d48da50fae0f943e783d907ce1f741f483e3013a07b4a8083d71cbe1e941588573180e282c60d8c0f173a0e241c3833103b22174393874518651c9e30187271272099434194acaa17347c1898e63063e3a2c358860307ca0f8ca86950b29fa397c1578df903da0f5c3b99509aa1209a2a85d50d1a3e0c7c745860304ce21d44aa83131cc61ac41f283e30db61dcc09e83d69a3f0f941f38e6b29b6347c731830f062e04147338e8b0616180c356950d04ce21d44aa950b0db1543601a8db6aa171cb473e5509a5b621d29d8ce752761347e73594db1a3d39d63218e751cbd541e1319505a9f2029a440c003000a0a6444082fca9ff1dcc33654db856e0ab4a7f4d1f9cd6536c6db83e507c637e460d80351cd60e1472f950501c2347ca7e8e869a3f17fc9798e7510ee21cc42192e3015a0ed43324c999a3e0d5c64c550587c603945635503912a2502a6dc3e507c6306ca6d950187ca0fa4a794c1798660d4c60b54ff9d0e397ca7ec3e507d24fa2a7dc07f015539d61f283e90c76190415580991ce953e641f8872a9ef4a8c22654f588d6106aa79c08d054553c608e92c3103510d6230861500aa10d2a77c03f29db0474a75d2c304d14d062298615268153a60218416a9cf1ae407f84e2a9cb05dc08e54e384d2538636c94df92aa21d2a6ece87057237e2a6dc3851cbd53661be8137032152be2a094aea9af0f743aa8938a9ab228c46054d38086534696f8414a7ff1b249ff54cf8eaa1e12a66c03f04c5532e30592bca9931f2429954c7842e4a8aa62c15b031d530e2349340a98300d430194bf80e6204413452a5845e042c95254bd884e11eaa5dc1b70ede15b2a5cc0cd019e00b2a5bc59310064e4a9cfc999273e0fd2a5ac19b0eaa0e2a4c8c259132152ce4018666a9631c140a98338a95f052437f8520a95b21e443454ab85e21b3c19454a98aea359aa53c157005a0c041a554a59aae13146b9436d811a097c1b64bf3899612fc5f94bdd898a2f725a2c19d1689528e45993eca9430d5c0a3870106714c2e9858d6aa93f527c90e872d24e9527e3948731243d4cf65fb8b9316ca14f45c24bf7a67a2fdc6c8549798c630fc2a48b22a927524ca4b506b839a073c83554938a8a524aa4ec1650a69526e2ba8b14a93308fc0c25497a92a34e42a38b60a92b14e429d8b68a927150c29b8b86a9231bfc39a410f8a8e4a22085c10f021608ba9e3c19d278d523e274852ca91b2de42bd8b08a91706ac1e481f2a9130f940d5822ea827036c3459412a90f06ac1d2548580d6502aa41cb990aea2e32a40c7f30cba1d4c2ba8784a8ff092c1b99350a8fb09ec16e53db82a61c149ed88c4a8430a9c3479420a8f713146aa54798d2e037425d5477875651d614693c8a8e70e34a36928ea8e309149cec28d07561d740d1939d28df0e34a36c8b51185518e6b894631ad951ae04694698c9a0a9a441c68107560a3415e8883110e222c46382c904064e92a33d2cb059150261e69408a8cb09149ce4afd851a0eac15e8883110e222c46382c90f6a4a3a57ccaf915fa36042618d4295f3519457c84bf15cd519626684c71a61518e2658d2ca8c32bd46b684d11ae1517e46083f4826b1d74a254125824a04d4016545d89d214c2a2dc05304f151660358184a8af195415454558ea61e12a29c859115151460b28532a89f22ac4a0544d89d21f442b6544b851a4c7ca1f838ca89306ac0fb485590aa0742a23c7c70f9651162b79443843e4a8aa20c86303ad50fe45a888ca87b215c417531780a6185c98b543b843e15baa1cc94510d950de27492cea86b029c42288d8a8672514468543184924c12a17d0b701ca408aa16c24d27d550ae12685bea8030f94a005429886e12d2a13c2570b7d50961db940ca847215c46283f4a843195c951541f84ae1712a0ec8070b79506e21d84b6a83305640c8541784ae4fc2a0ac2ed0ce5504e21d84baa82310dc23b540f85d619caa06d28f03ae218446453d5a7aa106a4bdc75d12f51b163628718a5ab02c496a41a7834e06a4016540b828e0612a04c1ab268d501e0d3812903ed50169bb84ff03ed500e38787e2a8031da41d193ff8d8a1f8a9fec68505914fee31a93f9928a21c29fbc76d07494fd640793f390de099a9f8c7fd0b814fbe0cd83ad03ad4f061dd93c0a7db066c3aa838ca7d7201c2e153e98c9a0a929f3c80710654f963f593e3a51e1e149f0c96511854f7e096812300594f76146838ca7b7242429145958ffa16529ecc13103254f5e13493d590f223629e9c22503194f461f8939103094f3e3b78570a79b1c140a98522a79705641a54867808a02d242fc85f10cd218e431898aa793068c9e3c75d07194f1684882b9236d4e8644588b327420b229e1d39f251d4f063f5928ea77f06b42b753bd8c4a112a9ddc21f01dd4ee63a9855ca76f09342c985bea76b17fc9d9c2b927634bcc0a68664a75f091c09881f4a71f255c44588b3271e0b229d6c1b70ede15ba9d5c437096d) (q (ReplayFast.packedGroup 6 0x5ec78486152a3621c44a286332a3b1a6c339551baa2e09a2a8cce95055a3bc2a8bc0351b8954561f283e72a270414185497792ee0602a88c64b254d537e02194df04d1543e02a8072aa1b00fc0b994beaa171cac1438ed2a9bf21c44a29340a9b7010c9ea531da63a106a9ead3d504d1372e6e58f0927af11846e24dcb9cc6114c2368dca8907120c7a3cf251bc6398c7a3845500864f5c4c154d1811a0aaa742c07f014d120e7428dc51bd2120c6e78f410086398c6e58dbb08a65342241c48329b6537aa78c87904cd536e3eb83e50fc20f9c1f494db0bbe1964142801b0545537e0218e6304ce21dc46b94dd8836114c6e554db87ca0fa415882a51b753a1673194db1d0a3c22a68c2b129a1536e30a846100aa00d440d886f10ee21c494f8839128a50e64b98071099218ca7aec0710c66038434d82ee9e830f941f48eed8cae02641554e85808611b44c18dc191b221e440d417b82f6107c0a78e6302f617c4305860907d20f9c2ea828507ca175c00d82ab0bb200741858e85009a37047c18f4107ca0fa41558ea508c200d47c78615080a3bb440d886f253e21ac4b986450c86128c24e8f5c9ddb1ac47614e859bde37a46e58de31b7636f432184050c2a0ac4358886b10de09926e0c3e507d20aac7318dc11bde37a46e58de31b7636f432184050c2a117439486b1287218d26e0ce630fba089c2998dc11dda3a12a56d3f90c653a1622f87cf0fba1d0469c8517295a3dbc764803509fa39440ba8e84a95b117c30a86351e97252c75dc8791ccf00d440d4dc19e8e3aec7a580350d62170639486d929be206a0bdc14f0b82053c733817b1b81043ea2f8d5b021e2dba6e0c2871bc61f3c1f387dd07c61d246e087311c89399e0bd8dd899571914245417b829e32ac0bd4e4596ee38c67188cb29c1b21bc1344cab9cc6089c1f287e104561f3c10c83e70fba0fa425d86671cce209495e8425031e4b240088013002a00bc14285df0bc20aac24e830b1c1a3914143874928be32ac7a0545f8a2a4a2429c854116e54fee451945ea57f154c5f34e3186a60d5c6844cab81ca1294575417b8fba053c73182270a660f9c65583e31a0217045b7817b06a60a1c76f417b829e05ec2e0ce63044e08640c7847f104905ee3ee814f1cc6089c2998b6f02f605d40be87dd029e398c11385331c622dbc2e08e3986f6357a2e0c3e70fba053c73182270a6632ac1f18d010f9e08643f894a10a8e228c6ad88c10b8220cc1f88d6107762f92718c7cf0fba1d2471c8d5f0a0e38c295dc5471b1539f62fa8e7c9ddb0a1c71848e192022382773c5f927f6206a75fc53b1b2d3a7640882669d1717d439492ba8bfb0e2c2fe4e878b46032c1084e8581ea01cc41b92c102392abe557835515613a0607a94f09cfb1ac450f4e798c063e92706c3e507d20aac7138e0d1b5a39e42308055093a206c251886f253e25ca722ce451e6e3a746e78ebf080a0abc03f805501ea39b4a664e799c4e37d47068e011c2636b46fe840501ea0154043881b1cdb207443b4e6b8fae088427d85010ad9399e23f8e6387ce0fa472fc62500ca0a12718ce311cbe3e3c3958f829cbf1cc43968fa49c633b7c77387291dd937e62ef801b05091c9e3259210829f053c7188c731cda141c3e782190e4e170c74082270fba04dc27e8e7d0a6216bc6ad8b730a8236de3a092889b4b17fc133814d256531d600d80b498e7010c30293d725d5293e43c82688e4f293c6398e6d0c0a010c133887711ae1c9a639c14f0a0638c25cec86f10ee21cc950884325c64afc24547278836119c6db443182fa01ca198c61508610a4e2b09210829f52b4198886f112e21d44aa803f10ee213c08f811d173a053c1498e8a829f053c11b87270db61b641dd87eb06b239ac1f88e67118a0c344528e6329420bea149c03f295a0a4c740833110ee213c08e811f10de225c0a78e7d02ee399c18d83111cd6398c1d682fd0d7213dc73c4b9d85263a0430286031cda14047454a4f87ca0f8ca6d8c751cd6397c15882af1d0e37e4454c7a303e20f5a149c03f05263a2c301826905263a2c3938603295a00fc43b8875109e25545274293a95a00fc6db833110ee213c08f811d039a05cc1494331807e09a42fc8e84852739ac18d8e66829f3a142fc814f066200fca56826710ee213c1498e6b11523a2c18d8e672a160472527c11f0db61dcc5274b2988ca106a50fc7290db122a63938e850bf2053c198803f04ce21d44aa86d90e5239f2392c1bb17390a4e0a783e507c6306c74285f9029e0cc401f826710ee213ca56811f05263a2c74285f9029e0cc401f826710ee0ed4454429387523a142fc814f066200fc133887512aa21dc427811507ca0f8c367872706524ec473c92d30db60a461da8c1a82e321d44aa86d6829f3a141f287cf0fba0fa41f194db18ea39ac72f814f1c620c6418f8e671d161d0c3958ccf051a31ca0a7d4ad007e31d472f94db1cd63a142fc8da507b20fa41f18db704d221bc44b828906360c347458e630e4e0bf417d838707120a441468293143e0de41bd886b101e2ca463986110c26013c0a781710e4a4c4263ad50129fa5372527c1bb07ca0f8c0e683d71cd522a6427803f295a047c08e82331b4a0f941ec83e707d20f8c37886f71a42293c6688c9b18ea52840cd81471152084406380c51039) (ReplayFast.packedGroup 6 0x3fbc81b838f0852334a064c59f25420f744a8875d034622e445f80c9101e02042ae81cb2b7903260a8842f206e56f4ac981c50192084202dc02f0bf654f431d86af08120acc139805b10d509ce159886f12d5016e03f887f26760a5c20488fb101e13942718151018e09cc2178951116a016a07ec82105e200bc02486570c9618ec35784090c061f1441780f701fa21bc43a8db31b5e3f747e4887f10d6255415c928d131a4cec36d86d90d061d543f286fd127e22d41c5482180921f1407f80f71f951f163018011005e1084357864b0cae20bc43a89550db21b6c3f2863b081221bc43588fb0bbe1394271859f0a2a1d4c22588490e063fb428b8ff08e071c0c03f898d101e0f843418151018e09cc21788210f8921267fa903f00fe10bc407482fa5e6099c416c2af1fe9172e01785cb20be0ae42ff93f311f621fc01780491fbe03dc2e5905f0bfe4b1c814882d208e37b46f88013081256f4abf81c5037a072c829816d02ee4064417849f0cae3fdc03f958d131a203c063821110b622e449095c712f61392417c5512ac60c3480245cb905a411c0248fdf01ee37b46f88423005e004c20484db0c96127c2a8882f10fe23ec272956309c217442e59005258e40a4ad995c11fee01fc99d8297101e031c0a8905d2b4621dc427811f038a06f410888b92b8d20be0248fdf01ee108c017886f1092047c0e590592b42098a416c0491fbe108c01795c520be20bc82c882d20b920be04080f70396154c08f8849254223ec24685d109c920b607b85f9258e40a40408ded1be21024ad095af2b463fdc43788770c8a21fc407884f2676260408f811d018e07140de8145042220bc45c95c710d656fc30a882cab8f1ad435c838aab8b00bc15c85ff2b872e7415c85ff04cd4b7642192dc973b02043208b9cab830ae4157905f1fee1934ad852c7856a4b1a420d2c1108156fe322887f101e21ac1398980ab7b4b149794fd388963f4aaddc903113d56e640087412b6f1f6435555b5856a099aad9c64d2b5e52ec15455b1871e0aa2ad7c7a32b5156b6394854aab57072496955a98c9a19d2ad3c64d0ce156961669468ab430abcad0864d1fed568e2fc8266a58f072496355a1856a19d43d19028ab3f195c24f559d81ca02b2acdc081014d566632095978d421982acac61700a609daac9c0812b1d564630a846100aa10caac7c641091554a630a84612a5154f6a9e81c912ce213c96948e189ca23844b9558d8c860acc99d558b8eca1e9aac4c61508c218d2ac3c4732b0b1a84319558390fa204aac0c851023955fe99492f2aafb1bd43d3557b812e02641d2549d8e2e5272abcc48108894a5e0408641252e122aabbc03b006a3eeaab8c0ff05fa55c4133534fa69e4baaabad57104d155ae43e8870aabf118c2328f82a9a331cca6848a987ca0f8c45454d19652053c75b8e071c7e557c1978ed329a203d418d8f310d6255aaa68ce3f007e3bc4aba82690bfe3caca688e95055a5332abaceb71c7e03d401f8877109e047478c81751b89557e07a803f2ae63cc478c95751de255dcaaf8262aaef03d44378877112e213c17d811f0d72073478984f71e3d55d601f80f52ae63cc4241826910ee213c08e817706363b4aab9c6030d6209a417d9571912e21baab5c03f0c0655ac134556fa78255b641588c0a81b08dca06556b87ca0f8c392c87710ea213c4aa811f0e4a1b6aab4c7a12ab1558e07f9562aacf18140218266aacb4b7c97555638d721392ab0c14f07ca0fa4138826f10d2203c31d80790555557e15695011d2955760ba8072aab7003417e55598c0e555e3258674aaab232c4bc48a185fa228443455538fe21cd44bc88cb07e955463f883f481070eec61340578106015c007554f8b9e0beaaa6c80f10913dde44d827696532ca430286030bfe381c7988f2b06220c5418b94d11da63bc471f8e95007e3ddc15694cd10ee213c08e81771e31552e00a8023016d552600d80b6aa8f06ec05c5545802a008c05a4f7781e23ddaaa1c015004602eaa9ec6af25c12ca6594953d1e490a56138829510d555065278968aa7f17642f38674aa7b010c134887711ae106c2338de2aa33014c0394f5d8e561b62594cf5d0086206c43b88d716513d767038f5d1036099401f8e3f2a020c4ca8c4f5d9b8a21c44a288771072053c30b83e907c6014c01a84731eb953461f283e90c9a5342a9dc553091950e6239861500aa50e2a9cc2652a6f0534330552980aa54a2a78c66129e2254aa98c6150d4254c2a9ac0ab0af24acaa99c3e907c60bbaa98c4590c6554be038934b0c6554b670382af1d2954ae3988634aa531294219552790864be2a92c6430c823aac7a08f5891030e1444055238c2a18ca458c8b10915548601f80351b61547e07b811c9b4b1df46d2551b83da02eaa6ecc9106ae33ea7bbc0f707ca0f9c9d8830b0d823dda9ebc07f01023a547a08f0c9e8f00dc20d930100e13c261ab8359181d398e2ef86749bf30f941f383e902f70a946fc82a2829f05ec0a784838bf21814792414f82f6053c2418f469b97177c3364483829e120c6e58403008609a443b88d7132e010c134887711ae398ca6e4dcb82f6546c4388945029e398c0bd8f090c2a372c9eb8634aa1717542ef86709b97542c0a74483829e05ec7318dcb029e05ec24194db02f63cc437b814f1cc6)))) (q (q (ReplayFast.packedGroup 6 0x1804201881f01ea1b6c36c8233033a17f417e82fb0af2156c1da8147123a248445288bb10b6528402b93eca06f16942d485a70a824aea7ffc0371bcd398e2ea8e629ff316a42d385ab0936126401185e709e52cdeac088d8885710ac59b81371ca93e664218f7390ee4bca5ecc5a70b56026432b84a0966f045421582290436063a3d5c46b1bcd10ae59b877308562f642d285a70b3206ec5b98f870f5614dc280850509ee3ca472a8f730082233407b81189d9716942d58eca966f2cdc3ef87cd0b4a1aac7cc8b731fef13145ba4f998b562db259bcb7908561e7c59b4ecb96fa14e45c04b3797b21eae3e685a50fb63e1c3a0945e88573b2c7cc85a50b4e1eac2158b370436088c7fb831d03ed3fde765831b166d3ea69f087809d973b2c72a8f990b4a169c3d5813d08553b2e7d48f990b4a169c3d5842b03762cdc10d8223022a07dc1868ecb01ea00fc30194eb022d3fbe2d485a712053f5e02195648f572cdc3ea87cd0f563f5c7f2c6f70f513f5e3b9830d0f420c647658fa91caa03d43588603007e04749bf86da8f571f543e687ab06361e92775c21b0446169c5c6857716262d4e1ea8b3c966f3e643e68b3716a61f543d483d51dd6169c7e9cb710aee2c22775c5a516e52e3e1a5834d06060a0c2f74b539f3216943e687db166e1d0c7d48eeb171e2e545a98b92972b15d45bc4b8f8b4e1f343ed8b370e863ea47758b8d16a71cb47c34b379f3216942d38b370dee10ae2158b53171615ec5c74b538aee15e45ca4b379dd63e6410d8223166e2cf609e81f6966f08a43ed85a707aa0c541e7834b167a2cdc5a983550de22e3259ec5a50b4e2cf45aa8b3906aa1bc45c94b3d8aea2d6c59e83550de2520a7e5c0cb27f938462d485a71ab215d46b04119a64e04626fdc91111a12f665ec82ed1b5d37b6065868528cd36ce42486aa9b5f16a457685a90b562fdc2638d4c97ef16942d48d5a97b316942d48d5b17b216a42d58bf3898a35325eec83f10692f662d48d5c970b1fd41f74b0d9d3a01da50fc2290b4a16a410d897b0a7a150c2a48b85131304dc0c7497b9f0e11cc6ee49518e3616942d4854717ed24fe08384f292071044981489f9c224dec6fd48498b4e16ac417c64b0931061637f81490fe20d641fa88c510ae24244b881850a46118439c48218ede06dc1d2477587760ed459f474b8fd61d4c9f145fd8d6e1d5417e45cb80ca4ef22aec3cb26a515465f98bdd17b110ae586949b161d108e400874884e71fec3a541c5a86618ca0dec213277503f62fa8a1e80b7016c2e586af005e180c07e842b258e0714178827308460abc4b5886f10ee21d443f88fb109e255427292d30db61b640de81cb0fca1d4c3c2898912fe22fc45985fd0ab909ce30186af005e004c979886f10ee21d447d895509ca1b642a88703093e09cc8204423838a00bc07e85cb0c0610ac963805b0d5e1084211801310421dd47f882a9071e4082410c60310ee259c36d87730cea20bcad890268eeb1abc42789030e064b4c08e84e3037614fc29d8b0b1a5a34a430cc2572965071601780fd0b96180c21592c700b61abc21084230092004c00884db038a0ae415786191042143436c877512c2259c44b88fb109e0bf427284e325a604741c185510a2a145c0dd853f0a760aa424f8fed161634a4225861d0972111a410c603258e1abc26d850d0e0621dc44f89670db61dcc3ba867505fa20bc3e2c38305511dd67fc90032b5e3f92381c84f120604742a084e28c333ffc7f882a907060bf444b89610db61dcc33a9050838b00bc30192c70d5e25ac995886f10ee21d444d889711f6213c4aa84e509c64b4c36d86d90b3e05240e281bd0ea61f9437f85411ffe0bf417d83dd06ae061442988a31166241c415893929624fb429182c10c321bf602c82768857172c301805b0d5e108c024802f00261bf421582668dfb0ae41578fdd1f9219c4341c2e3054d17ee34d94fe81fb016c2e58013009203dc07f8fcb0bf6180c3578423005e03f413345fb856a0abc7e795b11f9103f6301887512aa1b6c36c80fd0e5a3f5a07ec7731f963f3407e86751fb903f6946830d1f9d016e2e586af009200bc02d80f70c0603f4215c87512aa3f5c36c87291fb503f6301842a80b7172c07e86af08420124017801100b63f5430180810bf621bc21545fb8bbe18ec20488fb10d6203c2718515085e3f4a215d2f304ce3f74157864d1f91016e2e5805b0c761abc01784090c064b1c21592f32b7a55fc4378875038a225c47d886b12aa0bf417d84e509c61b6c36c875d02a60d5c2cf87750a82061438194a310a510ae2e5860300b618ec357802f081210ac4b5932b10de21dc43a889711f621ac427895505f6138c96986db0db20d5c34181c50fca1854955442b805e172c301805b055e10ac82895411cfa416a215c5cb084219347f88ff30e5211bc696842986f61d1a02dc5fb0c06016c07e85df0c761abc2108011081224144b4886909c61b6428a844b0d0610ac2148d230d1e12d2341c4210022177c28a844b207e19347f682af2076150499545fb805e180c5274151810254ea02dc5fb0c761abc204815100b621aa0a8c86f01930ae44b5405b80b600bc2fd953d01fa177c35784210022102447d84e509c6145422580c902a2203c217903704e70ae42fd8b9d12d505460408ffd203e) (ReplayFast.packedGroup 6 0x12862d385ab011e128228dc51b1c993abe2d285a71ac616bc7264ea38b4e16ac9744e9f928a561271bc5a90b4e1abc3588e49120638da74cc45d08a63c72747c8cf08293a362a98ed89cab023405d4e0b8a0e382a719c13d0171228607f86b9114136de176866e929b50cc20d45b38d5e1b62007c00f085636dc7198e570b6625347fc8f748b6716a42d586170c2a16ca6f3d37b1e9125362d385ab0bf2253472a863b093125365ec8de712993956204886b0d721abc76683171f5d38f602988189c67003c6db8e330856190c5ec8de70bf2565c01d85f91d1d38ce0078bd91b6e38d45ec803b1bce3abc2158e3d1caa3aa471985f90fbe1f3435586a11d1a1724747c95310f24bc2746c5a50b4e15e42bd8d949cab10ac2fc8bd90b4a169c2d584990b3218ec28187731d323a9c23492d09c6700ec2fc85a70b5638ca71ec1bb00763dcc42185a70b56126c03c80aa9c6738cc43b887310864b8c0558079094218ecacb4e33807617e49784de785720abc7574db79092003a490c2b51241016625280588b8311b44c145b39e924dec744400f8b66003c2818db70b8137462e786d88b83170421585f925d6236443c881b0855170621585030bf213e478b85051e6a3c7435785c09b6f00f40188dc89b4f19341544d3988d24e2250fc2450fee0fd453d93788b67027411682290b4a086c6da8e4d031e03bc0728ab51b5e14ec578415188da36d2007c09d0436088c00781511c9e07d42d9491d8b5216ac30b86151c664dec72145b39cba10ac3e685a50fb639343a08729123a16c65f685771ad9146e23a8db482a3003c6db81510a3616c427e87cd0fb61d042d9893f8b4a16a448e92891ada04c42bb8bec923b169c6b345b38b4e3da42a98d668b6336dc00781510a3613f421585b10e523da42a9809d045a086c2d38ddd01de039457745b18b4a169c7c98f7b0aa6358c2d485a70a72356228dc42b1ec6156428d87291ea915663e687db0e81146e7aa85a50b5e35b226ec5a90b56185c30a8e7726f63ce2216c4dd085a203a28cc5a90b56185c30a84859ce24dec78540a5923a02920a8cdb7001e0544788842b1e6a3c743948da70fb61f343a085a50b52166c2d385ab1b9211d42428e7126f63c2c23e8d311a8634fc69c84ad095616cc2d885590aae146c28c9310890b3c7423a8f350e5217d430b8635128e25546e8850882a31f6c00787cd0e8236dc21585f7007a4bac467929f127e054439484851bba014c50f80e51e8d12162158d811eaa54a46ee4151890a05426c0c5a90b5639fc9bd8f42927f10ac49f86170c2a100a49fc42b1f2611a401e85f725d6236441d87db0f9a1d040a88509127e17846c0842708ee2544a878df29b0316a42d595791e9912162fb85cf0c2e1854201803d270e4baa201c5a90b563a349bd8f4c82a300f42fb84030b4e379c7b18f9325d6233c950815110d6359c2d285a90b5612146c08d790aee14ec5fa81311d9524fe2d485a7127d05462d485a70ba21ab40a8893f1ef5379e01e85f725d623544aa85090bee37462d485a7020e13cc35686d89b6f003c2158f571f3e02042fa8bdd1b6e374479192eb11a225147c08729298537462158f9f0bea1f343ed84fd1eda1d047c087291ba211d46f04dd197ba101c2d285a90b4e16ac6e885171e8a4dec7418de100a618d44a18949101e20e426e8ebf00e537462d48d5e9b6f00c46f04bdd8b5216ac30b8615174b3a0c9bd8f44883b1934337400f8856003c7278e47083a02044a688fb0bf200ec49088771086235c05592eb039e390471e84fb062a39242718e36929b21bc490c5f9103f00ec133441d801e393c723841d103e395a475c03b1035207e40f82b51c79207e30387a1055e56a471a44e38aa6558a20ec081085617cc320841d1c9213ec720803d25d6233c46c88d3254221149718ba4883b1904215855302a223ac9508901129a558c71b82b90be64acc3be83151c79003e215850709fe107440f807f12423e047b68f571e46102432285f7007a4bac46788d911f60c5c76380ff0d72138c007886b0a2e013430793151e892486215850709fe107440f807f12423d3c7aa8f110bee00f497588cf11b223ec5ee85d11b6e0c5c7604db789fe3d3c2048f550b5216ac07f84e3001e145c79c937b1cee014c6e84bdd91f6102403f83171d8203fc35c84e3001e21ac28b804d0c1e4c5479c49218c8a248478b85531b6d24862fb803d25d60abc5ee481f9d323a7c7518ea90bee00f42a992eb119e23ecab183171d1d107627f8507103e248420e8f171e223c8c2a986411b6f054447589012ac60c5c75c441d8856100c20e82b917b92e9624682b9010254d2490c42b1ebe3e6c7ba8f2f0aa617dc01e92eb119e23ecab183171d99207e303842b1242141c27f881f013a086c11185a703f236dc78b8f111e463bd42a981cf174936de01d85f925d62f7601d85f925bd207e01d85f9056a207c77a8f011df63be42a992eb119e23ecab183171d6924863d095a8903f1e8430395a8885710ac7c347ab92e224ea215c7ab11b221e440f842b1e521814134481f88563ffc79447ab88563ca43d58fff082d10ae40f842b0a0e3e1c72a81751bcd24765ee807080b3016430d8432903f207c21585a50b523e1c2a085471ab5207e21581690f9a16942d487db1b6e3e1a02bc6b110a2)) (q (ReplayFast.packedGroup 6 0x3b160d6856c9d831f643e986cd26e13af675e847308b240e275ed25908b64122228c45108ce116c9234451a07611448164eb980be08ba757ceaf15e2130c6a84eaf899a12fc5754e9b9d3613342658af29d372bc42678d6a9d330a041a64e8187da4b2c4c94e7b9d023a6473d845920613a6674c8e8188ce3a0274cce7b20553a2607a8db89d0311cc22d92489cf71194228903c80db3a740364e778b56034c1174e73847a0602738c25d081a189495449cf8aee16ea4e6c9cd139e17ba556c237048208f45564e698e36517c6ad854716dd174e29c85d29ccb249c47f4d918b3a16846c84e618d1e17ba72ec7d32545395e11c87f72849373604682a89b671f2c3e987a49a6b1fe43a04bf7849610025c9c6f10e8d2d860ce823903ad20f611b93ee8f8b0d541a98b928ba71fbca48447d89ea3e02216c6b105f51016229938c8567100c202821b0446169c2d5847d09f6174c3e28e231ed2003c01c81150a0207d47c081cb123a4afc7aa8bd90936212475380791f1a0acc0558be717c610b441e47c588fa13ec3e28b610a023db25b0c4030a2e100c23e87c50a022fdc2d485ab1a9a1f7c3e684a5098a3d5c6d98d5c8f8b100c2e9847d0b4a16a410d82230ae61f1428b850703ea24746ad89518b52169c2bb8d58923b16a45f247c58ae6174c23e84fb0436088c70e800f022a07d408a81cb0452086c0c787c51bad174e23e840329961286213847e88fb100c20284dd1d3211f42fb8b61001e05442e984ff123a25447118f8d1ed23b1402186b9263a18ec32084a11ea9254648e8b6102a213fc23e895108063a642fb80430836233c46c88fb1076543c6eb8dbf0a2e539a4a8c5f708063a646e689512682252446b8414923b2d8448e4c39898a30e25b0c47d08063a642fb804127a911f62018e99084e08a42d285a90436169c78e8d35022a372423e818f02ea2d845b18b650a2e525478b86e909ee2dac2ba8f229b9b52f42014d359e3a100c74c842702a213fc78b85170a0a3c8c23e85a50b5216bc69a4db9807e4b141344997871e0d2a483d491120e25b244fc08d059a0a8a3e2c1751611146e3748740880717e428d81510806395c27e8d811cd21212201c51b001e227c6dc80350bf213742048dcd08061abc4cb8e730f8a34e64358e0c8f8b18ec25087c51e71265e6e684030d5e102428d8151001e227c02285f91b7213743ea87cd0b52169c2d5937b1a721c9c73b8e5d10d618ec3228e61011a0aa4732887711ae265c24285030c1219d405d83cd0f5139967338db89cbb36e401a85f91c1934e66e684030d5e102428d800f113e17e426e8e891cba21ac4a18d389cbb18ec32084a11ced3736204851b02a2373428384849b9b146c6dc85f909ba16a42d5846d132e174c46889451a724decac38f489a7336e42fc84dd2b0e3a22242c5a90b56121228dcd811b7200d42fc81751d02146c7f78e5701ee53b25eed2c31cc92e1ea56826892cf00fc963493f8f4219ba433c1ed10cd1f16322892d1d351b6601f82688c5703dca724615912e21ac17e863b0f89146e2d485ab1cb9137630a861709ba360228cc5c727aa171c2e7862b29c5137630a86170a36100c26e8d390a31137649f86150c2e146c20187290fb61f343a084dd02a204dc281896689bb24fc30a86170a36100c39487db0f9a1d0426e86d906f213d44b3c5a7171a16945c98bdd1dd62e5236cc6150c2e146c20187290b8e173c36c8967109e395c07b92991b7124fe5c386170c2a1f6c3e6851b0e82100c39481511a721464281893f17b934e639485c70b9e34e25c3c6150c2e373228dc6150c2e2e1c7388dcd0a3539c67388b869097197c4254e718c2e18546dc84750b8e00d41348877109e20e403980090a36399601f811c9b9b05d46dc4b878a32171c73444dd8c2e18547328e571c922e1c0a8800f113e36042e385cf1cd2146475184dd0a0e100c6e6896112d223ec43c8269000a13942a9850317b939a6021846927a939965c381510c2e18547248d810e62171c2e784ff09fa100c28c8d39808634e272ecebd26f639925c3c229043604540c886150c2e360472481770fb61f343a487310b4a16a4a2f8b869caf16a42d58e7b26f63cfa6e6c5c70b9e3d726dcc5a90b5637349bd8db89c9316a42d58ed726f639a244fc5a90b56227a71bc01b017538d618781509c17014c31a887b04ed32b604682a6923b0c5c0a848e38c9a24b244ec83b11c5174e37885d291330cbc65645d3923a174c0a8842b0a0e17e427f85191e2e39c418e8ed5062e3ae435c80ff065e0bec44c889d10fa21d413c800104d137de01a8053297d174e0a884ff123a174c2838f168ba716ac2d4937b123a174c0a8800f1c16141c76a85071e16169c3938f110856141479185531e3a16a42d387310a2e363248eceaf0855174e18e81508a37141c0a8c00f085637dc28d8e5702a2174c2fc8151123a536c720491d8b4e1c9c72385011c92393a0a8c44f02a2390436ac6092579174e72e8e370b4e003c6fb851b1cae1c9c7238407085617e448e8eaf1c8218240238e3510da174c4a289551c9a1ca431886d51d7f1a6c3b986729c6b169c0078df70a36395c3938e470c76191471a808d054e19c475ac2e7016d3abe2fc94da8a3710ac28d8eaf103600d46da4eaf8d4217e448e94ac9c9313ec72485531d5d) (q (ReplayFast.packedGroup 6 0x58762c587a4ac3715247b156198a9201ac0c15617827a07eab0ac5910f51292e3f88a4a9913030c0608c88914f224445356138e764cf2ad0d5a11a154aae2c892ab2b9e4dc2affd55529212afe11e8233157d0ce60a08338a7171f843ef95ff27160a12b08c5870f4957767578adea7e70564aff4add825e4b9a56bc2ff2bba0e8a569d3f30ccd2aee2688d06955f2aec557835906ae2b4a55dcadd15760d4c56b40678886019a74ece9d00e5041e0838508a8a310ec0334b7da192118486a46cd89fa1b32431c7d30fb2218a580cb0506aa2c024dfc9c306aa26fa525c7e51a3928c6525835314612d7e5be8b5f16c92df626584c116f92a763f087df021251421f8c7f507e129762a3854914b1275e52e8a9d0a8a275ab07c7f107e158365e78ccb076a3472b05c5771a0558263e987cb0b163f92b03c3af177d581630e844cac07034c25b53878fe24e1aa76cb3b06aa2d5a64cd4ed1931580601a881504c557fe03095e2a4b735cc2bd8beaa077496c23984592075496e827845b24b532ee37f8701197508e61228239047e2c12a53ce99294d57f6afe846908ea406aafed22308d64092afdced7267957e630e8444abe71754af95493aaca2dca99ed49326791ceeacb873aabef2d541198bceabb31b04aec55f59a0e34142628cfeabe7175c34c55f18de636caaf1c7e10fa61f7c3e595e2abdf1f843ef95ed8116022411755eb808e02caaf4c05f0891579e32882a6abcb025411755e3a6ae0a129acc37926b157860ee80baabbf0bfc2ae95dd843a0d2aaedc4110816142271bc0111c6d5766ac3850ea9371bdca4d55d78e56413aaeac46d1f7d574e32882a4aba3242c46455cf8dca36caad0c5791a052e2629e8b8896bf13145af4a298b1a56824e1c9c306ae28a2ae6c6f70f4d572e09b95c986f2064a3d9c3670f65571e0cc83a6ab8b17842f3869892ef1c044bb4ac587422b141d155c183660a9a95ac21d256956fe0d583c905fe0e8aadec25d04c20d22ad9c7e10fbe077c09c94b9045d56c63238670ab5f00d440a8f389cc31a4c73055ab860e0e8aad0c4ef1d8956760db83d6ab3318bcabf46e18f961f641bd86e10e85565e208840d0a5917f62fe86da982f3c2460b558784c2104436585eeab0b078c05d558186060d2aabfc35501511ece18193ca8e77057c29947378e761ecc39b557d89d614b2abcc2530b8955de06f822eaae3024415355659a5215246b648638ae2087429a47838ea606743c1886303a94ef60a493bcaa9b0eec5d352ab8de64aaa969c37b25a554f61b29530aa77163c9df497792ee1cd2a9cc38f054931fe64184c718fd54d62618c4684b309642e2553185fe4b621a7c165069d14860a98520a9ff1f2c3ec874098c7318c1ab8c1486df0dbc3a1489d913a01c29bfd37f1a8215246ce54ed86b20d4c66254eb849239daa72c57b077629eaa71c5970f51537e1b2832aa987130462354bf85fe1572a5ec21d069d52d60a38336a963197c40954ad8dfe148aa51c1470301215611988550301526e1ea87a8a92b058c14252b980aa4ae4a914d0d89823432a42c399045d520e2a2854719f551fe38083570e71519e20f945f8df21832586c0351619515621b8698a87b50f40c05451821a08ba62dc53f18b5314e26084cb18a5486e3be877924355106239919ca86705941a64f779eee21baa12c03500763f1237ed05b24a6115492f461b8c361bf29f9c2150a654fbe10a8666a6574cac99353ed846e0eec4c7491b9236230a96ec03b25ba3a12001c03b25ba000a0edc19d288251520ecc1d903fe076a100c03f04cd061e3e987cb2af9060e0c3820103054a6607a9298a7c72d7467883591a594f561c783d6a7a30f2405d53c1a43a405c2369200a77b08f49e853bb8cba342a9cfc65d1a5d4e260db83a6a6034c0403b52b78e024adc7b1487b8c2e565443d8632a5e31fc411e92f0a70f0fc4aaa8738a5571f4c3e592aaa6ff15142a38d46a69720c403853418e02051c9884c75802231d299dcb230a722c82995c5470a82315a993cb2518c614ec62d531d8116078405d530386264b62978d4a129aa0fc296fc355162d4b4e3e587d90dde1d0a968c54316394b1e0f880b8a58b165c05c52bb88c211b49254a7ba6f229ec48f52b9a69601c2955c5910f494a4602a8f46a51b1cac9385289821613ca056c137065502a63808738800702b400180a8a4b34c044c147ab8f561ce2924c97112b10b6616c8698a48f023405b504798a2307c1d78c2a9ff3228c7fc5041aa9a047a81cc3a5290e06cc05d502b849207ca0e2c1c508353ffe08f800d01553fe64b68734958b02541534abd957a2b141da8ace80db00d403648a1881222827ebc5ff2a713ebe35c95709f0f09049cf4e8184823a0228cc0430a313dee2f99586830b14f40c24f75806256727b9c5f729bd3d8e11d94849ebb0fa495c49cf8472273a5b0c57716c124fe303893e880b17dc202427387ca09ca7a7c0392b553d362f995309e9317ccacc4e8787c23a1a74cc1611d313d0e1db93a69e7300d4ad14f35808655da797c3b529693ca61e7947e9e2308dc9e0491f8fee247a785c0d3261d3bee2d392908b8317dc2e04cdd99c2131c66e4ef5808e4e6a775c6051fad3b6630094f48ac3158424f4ed78e2e5142765c58d1d950cde38083369d9b1624a164ecb89d2) (ReplayFast.packedGroup 6 0x61e3e987cb0f4e061cafbc6e526e12c4e1d68b12abe72944af7ca6b099629baae6c68f2422580a59dcb3b1a59570689584671fb52c3e5878feb08ca3fca587c473161d56ce1588fb2966b0d5459a5599855e46fa416c82d1f8955960298814a78b0ac49e2550780a6538e2ff8815806a205413440bd895e02f2894d12902e647eaa6fd1a9055a48920aac15503294c064c180372601518e1569236a2e701540299172a7e71814948504b80b6412a9e3c07f055e541a9cac03f1fa14e2e2ff8268a6ff409c92092251b8300dc6e085c0992b32545e7537585623f9a9aac2b12311321e6438bcb18520ec46634239ac4608e296fc35916e5146e60b8b1a81531f2c3ec851b0151332e5f584c117c5325666583b1185d321e64383b7075a3072643cb9f07562efa054d5cb01512c4e0cd940c96030d5c64a4a9d982e4b7c5924a3187960e92497cb01162502a65e28a9d0dee0f541e583a905da0b8417480a90fa61f2c3d285731462162c682892f169a151c684492f87520f2c1ea82391a0a342468387ed0b7624bc4598c2b18e22f346648d03051a4f1a518c7cb0fa602a43d2857305c20bb4174858b0fb228c4460962326ea4d546438ce5989e151c58f4c87a6fe151c6b38ce5273a321a9bfcb7116864e74596535591664d529bac7d914622304459936126ab312c6b18ce128ee320a54ec0a9153908e611c95f6a60f0ae485c52ffa1760abc8cf52dd875a0edc60f4bc58f964e8a5dcc3b119912ea65dc8ba907562f12580c3591601346600b80250175330e37b87a496730a347e54a9d8fa61f2cae64a31ac462a743f8928e8f8b1f146618359167126fe4df8a309a1f17e45a34d0d8fea0fd267cc60529a533ce2628d22966714cc99e49c386aa0d6459949bf937e0d644e14ca5994a131464f4cc199820d4c5c84c9188aa432a5abc25d05112c3e23391a6849f093c58784cb098a33ca587ccf9097e343a127cd191a1a33da054cb5705da0b8432386712be602a4127930725ba2c3a054c64705da19c437a8b570152074e1ea813d065502a617681d305d202a43238671107a319e3048480907b341468384cb19e102a6054864705da19c437a82e12be61f2c12b85c3260a1e8c41e40a98c8e0bb4338860925a60b84af98b5703a60ba432d86790512578c008801b00ca02ec23d8e7b260a2d2c67d8c9104ae0d5c0544b5783a60bb4174837b06ca0de41a886470cb619e4338860918ce12046848b57015349240544b5796ae2d2c2658b54a493151c2a48cf68153341c67887ed0c5e324c05492490d494b761ea82490fa61f2c2ea85db0bba1bd419582890f520c8c09381df2b660d049c541d385da074c1ea86470ce21bd43e987cb29c52f0e4ad86a497672ecc5e183ab174d4b463fa86a49b3b05d48814c7b8c2e3b9a611cb250a8a310a5ffc7f50d4a257c9d24bb9876e0eb46114bb3876e0eb46104b8f86ca56f45c74b47855e4b725a2d3732b824d4a588c215044a03ba0e9c2ed05c2191c33895f303a6093c9838379161f0a249f9818d2bde04cc05d41d38c8e0bb4338860925a6319c0e9848128c52a76b118a9d06a22c3caef935528ca4e946ce4b0f9626330ca3283b7182e2c9254ec3ed07ea1fd45ff41d385da191c33886090902074c63382e105da191c33895f301a6182437a865b0fb22c3c3d18b1106a20d641aa8a9d168a0d2c10a80ee968b0c4c2894b11a5a62c445a294930a862d725a2c5472ac92c4637a8b11161d2cbe66b8d3b28ee31ea588c513063201ba587c7f105d2588c37a82ed0fa61f2c3ec87a90ae62cbc1a8835906aa0cac54e81152bbe2c3c588928f119221849ba8b4296230edc1d68b18961f2c1c5888b0e965f1f4c3e586f50f524b4c597836529be01bc97f933c965f1fc4174962307ea231c4ad87d30f961ea42b982ed0cf22cbc5a38bb7076e57f46948b3b8a8e2d72597c8c9126a23144b887f10b7634a465795991ad5074e32382ed0ce21824240864705da19c40e9835106aa0d640768c6705c257cc06986090dea176454e883d0f46144c3f087d30fbe0c4c022810125b202ec98e8509011e15bc2794b1189962c4254ecb311672132c59d41d381da191c1708cad05d2319cb1182ed0ce257cc06986090dea4b4c2ec85d50cb6074c3d18a9d06ca1204037933d2606144a54ec0ed05c22a74289451d8dfe147254ec319008a0a2498e938a83a720f424081d2907b0d94a6f8289064601141a095ef0175074e3e987cb0f5215cc3f883f5118e256c4648861126a23144b888a510ae027433c9609153a4dcc1948115008a02ecaf78141165e2d1c41e81d32c422d125a3cb470d4a11bc5ed8547160d2d1e9bf8b10965f1fc42dd8181272a2e445978883168d2a763e982f1153a0e940cc96291766075c1db8bb7a92e151c9684bb397722ecc2658bb6ac531fc42dd8bb7272a0edc0eb53958fe2305461f959918c12ede58794b5176d319e3e5939497ff2ffc1db8c66ac4f18bc3524bb3960e52d45d94bb9962252d45dc5625881a102c23c5623847208f411b8b0e99db33b41d783bb178533b667683ad17f958862a3854919ad2eee088850e96272eec1a98b12953b2a74185561f86160ca2a3dd45d0b31330e3e28cc299df51ec6b84a31946227625e3ccef075e0eec5e34cef98020eb467754558c3a5152409c9451025))))) (q (q (q (ReplayFast.packedGroup 6 0x139c7908e5b0b46167c2d0859d1f4e3cb478d87290a96244c479892709a63afc2be568f808a02dab46c08f016d3e9e2d1859d0d42134c47a89291c5d105620a8fa69f5b234c2d1859d0d42134a20ac5a10b3a1ca420a8dfb0a953e9e2d1859d082a234447884d30d423e2a7cec8d309a53e4672d94da9ef3167c2ce858f0b2a358a47fc5a30b3e23fa7b0c6b105f1234e469841489bf1abc2cf85a109bd39962cf85a10d5e38bc73284de9c5f167c2ce8e2e9da31abc2cf85a111f6137a72dce5b1e3611c46e34e5b88ce118c6ed4e2f8eee15f22a6c0e52d0d13862d0859d02ea15342708df191f6243a273cdf11f4e139c72d968d1c5e23d448a8ed09e67022404792a29e0f168c2cf8641090d3b462d0859d1f2205d42a64e2fad1e3cccb4685a30b3e16842ce84d309aa1a6c35080e101ca3eb47178609017219cc33893b70ec2358c7658d5a8663168c2d0833091ff020424444e18b3e168407b84e089cf5a34b478f3311fe3d8427388ef0b46167426a8df12d1e3ccc2818f9d11fe3d8427389230b3e16742bf81bb01c2039405c8e2e89cf168c2cf85a1254223ec24384890ba2003427384fd1ef123feb478f330a0623fc7d68f071da15a4e2d1859f0b4216746b18d4f1ab220942df8437042a14ba768d68f1e6613f476894bb0b3e16746b1941d1ac93b4647f8ed0ad1b5a346f84ed19f223eb42d1859d1da23e9c350846f1a56348c6949563900e4bb2768d68f1e6613f47bc8fad0b3e1684ab188fd09be1ab47685563889e168c2ce88f109a63c1e3508fa69da33de47d68f9d0b3e1684270956301e23b44189830b1e0e1eb4967877d1ac123fe7ce968f1e66102c2cf85a10c12192c412844f09fa3de4b498e2f0bf6137cab186ad1da209842f79695297604f447f56958b3e168424c8d5908821c4c29648ff8b3e3de4ab18ed10b42137c35684e101e20c4c1858f07259e073c5f245fb8b46167c2ce88fd11fe23c449384d30bf615f2b49d68f1e66012430484fd104a192c205859d011e1c9c95380bb02523bec9db866d14d6504c016569183da4e6ab47cdf129b65a362388f90833f21fc0428299033e203ab45c6b905f55a2639884750c711236320848cad0f00c4038531b8d164c6ca3455ddabba34a42638d22ad0b574c77692a2ad07161c4c8568187ce1c343f152b78a924adaa3fc54928fd567e04c959eacfb0194b3e54c7a98e16fab3fc2530b7d49ee00b8025016d469e93d8284a347468c8d384611fd559f63128448acf71c4c2995457872e515a363c6c70d861f8ab3cc6090849234e47988d2acef1af435d87e2abff09043f895ff07e952be11a83bd0142075a9c8c765074d4d9e1208ee387724a3a76fc24107564a3a470c0cb26cd1ad67718edf045d15563fb824507ea23144b886ff0e7205249c8862f06b21bfc3fb82450b3a0f6c262869f143e0fd446288c110ae242449c8e73295a52bc35a855501ee0154470539186b24e424b9c8c5121252b42639523253625cab3ac7090e0e17ba7b1c24106a6508c7b15673a846060236ec80126fa1c1c36e8742ace31bfc2a08738acdf16442de566d8e161d02b35c70b25cb10dc9728225097559a64628a70a72352649c88a70a95b05242a094acaccf10dc23f5665879e2fdaa2cc23b28b1598e24984bcacc31fe43d2565f886e51e2b2ec35914e101de012849e80eb01dc0008074acb70f24a4355f9900616f2222c4452bf2596631087e2825b200c2e14123825a048c1f480d5045e06a49ef565784ba0b72b2ac241251d540e2d183e10d0a540c16553c384824f0c074405f80be12d2b29c6c10615372e2ea8dca80bf112c02f92a283b708d41de80a103b559463e987c70d55593e1b99322a8e716444c842078dd234d2101c3ab051a1fd434081ff0592080c103947283ff223444588b511820e340ff93a485670acc215412184a652ca08dc121000a046ab06c0531cda098a676cced2c1953d601994f485b3194416c4a4b8fde292a518c76514612afe11d8abeab031c44ac054b586ae52d2abec70f2af93b6601b8ed88f671c443d94a298ece28a2a9dc7632a7550ce38b9432a54b1034952470381ee1c0a99dc3210f420c9a995c7a30f3e0caa993d32726564ceab25d64b1ae159363f785baa78f00ec9e3564b9ad6151c5ba45b18b62359a97fd64525fd423615c82b1211959266238c4b098a3132b22c2b72c894b7661592dd17415666acc90deac8b0ae4158908aa4fb591493e84bf1aa53b5e21b8ed6ac8f42e4157919cac8b49f46b5563b8fa61f6429a9635843a15b2665cccb17ad536e30294daa78b325423184712011463e9e2963a9883095c982461fac6a343216cc61f05b130fe158918e9873310461c8c3eac8717e423080551029590609b8192ac7f42bc1579190ab670ae4ad9563d931a3fc2b1dd1b7055e435ab1cc1490a3d58de86f81c922853256808847324252ece5d98c94ac6b257c968563396be2d9ab18cfbd08a63f0a0c2c23d030933ce6798d2a9957021c655562f8c065592b16cba9186158ae15a82ad20e958a685a82af23313ece1568fb2ac4709541e89350ac431824ad8433d86560cf419456098bf249d29cec5f90bfe18149294b6587a23f9236dc6b10db52d0635786da96572d9458e8b4b16822cac9ce8b62abfb17e471e406d80a601b2afbc6f52bed) (ReplayFast.packedGroup 6 0x23ae25a84b70fa650ea469c5690ad61f4ca214863836e4f3a3b3c863096917ee3b3876b0bdd15f634592a289a7180c3bd8b40891f034c25d44158b4216746ad42938fb212bc29a4103882a0a4c08186a109ce168c2ce848f1ece137c47e88f109a5152e023808f0169123e2738729091e040a20ac10309ce1054394846f091f1a842fa9691122a251c31c441589ce040c2478f1b082a38842a584e70206123c78d80470d4202ac2d1859d1c5e249447884d3089e109220acddb09ce040c2478f1b082a23d44948e2f0a9713d47bf448f8bea11947d644158b46167423988d282070a4c20a854b091e139c2fa81030ae613d42be87292d222454488894712c618d42e780fc8afb3d9c26f89051d7624aa198c0db0059040e20580ab09ce15f43949691121e23ec26f83310a1a386c2fd8049104a23dc48c88eb087610dc21c88f30bde1d9c90785690206025c01648eb922e4a9c2b4856b0fa20874298433189ce15f4b48890f253e0cc4394840b015613f448988eb1c1d244e2058047257a11fc48988f709e213bc274891708763984799802c922f168c2d0859d1af257e46bb48f78b46167c39388f70b7a1f2c40194c71af9244e2d1859f11e610dc2748a7e91e716842ce8a872bf22a2a2bec40b0156139c7108ddb257a11fc2be84fd11d517ee94f88fb0662137c79e448f852610542a580ab09ce168c2ce848f0a0613f448b9693123217ec26f8dd51ece0394b4884d511e6244a48cc6490c9615a248bcf7f1ed65a446f884de891f0a4c20a854b122e139c48c892b091e5a447bf84f50afb399c2be8f669257376c6ef969109ea243c7688dd49233102c055857311d7168c2cf85a10b3a1434475891914c6356c6a68d590b7a10e427794471243192c2f749198b46167c21b84e91a9d23ae2cf85a111d5245e05584e70b3e168423f8425104a246448b857311d6143248cc05b09be3aec48249178b3e16842ce8d251a52349c27485851ed5234e07284d48a973e2c6f584e7052616842ce87290a96123e75d8918882b0a4c24788d309ce17d420a48ff8d4e1f8a47cc58b093d234e05584e70b4616842ce88ff11f2234c26a84d301c21a6c33895b10c76192c49080b9122e02845858be328522f92490c59f0b3a1654a9d8d62922f17d42d1859f1c2a121c9508e8e91a717d446948f989ce17d42d1859d0ce61a6c7ce48f78b46167c2d0859d1b1610dc6bd48e7a82e19ca247c2931b8e399c78d8877122e5a4427340ab81560a4c7c284711bc90a4e23784731bb502ae14984e70156123c49044d983e23bd2247ce6711f21a84473848f008e17c42d1859d10ee21c447b894509b218e407087292d1a3d4a473c5a30b3a3c1c26988f111cd2486149860909ce02ac6ed89210e52123c47c809d0b4608243db892b100e4c24a0f86ab0b7a20cc3ec87d30d1615cc96387410f4e36245fa8d110ef25032495c4e7052602ac6ed89210e5218242ce8d47125a24ac6a14d478b4616842ce8d771b2235063458d3790021aaa496c8012cd924ae2d1859d08fe10dc6a849218156139c394829311f21a8424785d50b4616842ce89211a82363cb338d7e9243011c2d0892108fe24aca7f86192966200c10b824d0e8202d463a870b011e53da495c5a30b423614b338d92924334dc6a388032cd923e630485f11f165a4448c88791bd6236e01a8268891f123c2cf85a1083e236c47d84df1c3623ae69284e91a4d236e2d0859d121e56b4710448f8c12123c2d1859d11d621dc47b84d501ca37aa2c0c4b12bd1123e2d1859d0d42134c47c887925e502ae14986090bae17c42738fa3091e38a405585811f2e39947b884fd083e394c0e58bd68b13140c72945818b3e167420f8d290b0a349a055c03b1f460ae40dd85811f2e162443b8b9d10863d6c05580790b1a127a2c4c03b019209ac72981ef1e0516060dd803b0572168c2cf859d0eee4a5c2c08f5b1256211443c94fb04d63ab47819343079a3142247c293008e18247d184e70b3e167424781bb0b123e5c3bb88db0b0201e404789231eb64a8424645898b3e16740f88f791e061de46b485891add236e2d1859f0b3a1ddc2c0892511e2236c26a448f8526011c3048fa30b46167c2ce80bb00f2023c7ad8641091e239c4788f2109a915f6768886e852715f47c884e71cb6175c2f88f1505263bcc4908e091e1623fc7bc82ad01723a5c070892d1b8e5594737492185263bcc7938e5b124221dc48b96949e173c9c2eb85f111fe0ab43398e970d3651ac49682bf1cde21ec6e348ff8b4616846248c372822311a149ce5b0be2168c2d087a3052623fc70492c7189230dc6238673086e3c2a47fc7a30b461674244887711ee3cb2244c03b04d10a4e3d18e5b0b4616742448f0f0ce61a6c26988ef11f60a4c70482af1d2e198c171931a8527175c14944898f46396c2eb85a30b3e538447f84870912382432280791d2e0a9c96382e70ce553863d185a30b3a239c4788f2daa3a134a78ac57d1f22139c72d85a30b3a3cb4a708f1511de134c3508f269e2b175c95088fb1e0e3c3c149c2931e2953867c88e091f22139c72d859d0b46538426a88f5122a3c9cb4ad6911e353c5626f8f14ad2316842ce95aca9c33e44a70457d9f2215f479354e181ca371a7d3c1bb1e43038405c4ebf9dce206c2e794e0924f0114b48457d9f22)) (q (ReplayFast.packedGroup 6 0x6c60da81b08207168c2ce8d510157040c37c80aa8207040c3e4820d2b2e08242778589040a12c43e587c701561674274945d082a0874248856d0bde140452c420d8b4216746ad82058412040c40587fd100e1684106820f1aba34046b0858501561b3c3de82050f6e1684b3f942b16de2f941ac83bb09663ea4b07420f841a040c40185a11abd083610489010205082608187c90156167c104820d041e245c29a880b06a21f2435d858916c60d6467a420f8b3a167c0818209041a083c2d08d8b06a21f24055833717164cbc27f8192866f16742cf8d3b0b42362c0558357197a4b3c27d8e5a841f167c2ce85a10b12362a106c1030b3e16842ce820f1b1608342c48d3a841b083c10481030b3e16742f2820d1b321ffc3fd8d1509663652106c5e504121afc4bc88cb12da228c10781030f8e167c102820d0b3a1d9c68a83372c1d1d9e081859f0b3a20246ca865d18bd179610486bf12ea256c107810301561b3c3e187bd0b3e08343db859d0bca589c6ca45e58ff620246cc85e51a291afe05586cf0f821edc39a846f0e6517963e3896d12de228c4b28781066f0ea41dd83af17f233a494095bf05e20cdc65e420f922e040c403859f041e17942c48d3c8bcb040c3e480ab0a6b396c27d85010bca14c2259c0ab0d9e1f0410287b70d422492107c1030b3e162469381031016082405586cf0f82167c10287b70c5e1ccc4bc88cb07ea340a104c10311ee202c25983510a6a1f243e187bd0b3e082410788030ffa366c68b86bb171a0d4c65f92d9286654c4178826d04f633ac64683af071622dc44882ca8d77056c129967f032213e499744b3820612cc29ac59f0b4216746c588031b1912ce25981030f9602ac2cf859d1b2e59ac39f8d3b1dd211bc77044b38206167c4018d6689631b9c0554415896a12c4951429391e212ea081c0ab122a105414984b30d7e1aec08188f3086e14d448285308a6b02ac2cf859d12c634ea081c0ab09661afc20a859b020612bc47e44b381561be420a84b30ece0a4c48a80ab0b36167429a84e90a0223f421b8a588ecf1044207840d0ecd14d673084ef121e17ec2f78491254608ac49087e289670a4c20a89150156167c2ce84f70a0223f421b8e5b1a750a4e2ce8293122a23d2149c415052613a44694293882a2454149821f0966513429a42938922105448a80ab0b3a244c14987d30d7a12ec21b8a6b081e02ac2ce85ef0c162a0a149c415052610dc25d84e92c750a4e2cd80ab082a0a4c4898491081e2a2c2f7860b150d2a2e00b85dd084a2a1a149c6bf0ada087411082932ced2a1e20a89150b3a13a42b6821d052612ec21b8a839cb634a252cce5b14b12a062fd85ef092215ba53fd4cd007e03d49944415882a24562de89150b0a245a48ac5bd0cce085410b8a7f2752161448a4a7f8b7a02ac4b1c5011cb5251e0db876f074524ae30386aa924b0fd4aaa873292431f4429384b08a6b034c11582250b361f8c29a840d088210dc055859d14d617ec30386ab1d3634a229ac5350aca12d2489c693088212ea26fc40f0c0e2482081d6770d7e1aec11385308157137c08183310156040c26f89018f9223ae2c2945d0bcb08542df45898f961f2497244ef8bc21794220890e89c3095c24bc5850b7d02ae2d185a11a9a125c08184df015616842c295db0b7a16fca2388070426085c12b8491241e12ec5318aed1aba17bc26784391a49125e08184df0f960cc62c285bc8207244c24b890109be02ac2d0859d0816040c198843708762a1c27884ef084200b4730849301ae4a8a198c40b0b4216742748a8709e213bc21084f51cc223ac25d84930661040e24b89010156040c26f840b089e16842ce8f8508fe37947b884e1086e10ec21c8e53150e17ec281804911a615b424981b0892f240426f81030156168c2d0859d1aee2a045418913124a113c2748421092e10f42fd8f851bca3dc42b484e10b11249648985a30b3a2a0c54085a11aee240422784df020602ac2748421092e10fc21e85fb1f0a37947b884e11ca6140c2b68097036306c401649138902240224bc4e92afa523c29787d10e2608740af85ef092e15c2487ce61096a12ec24882252cf617ba482c21d044a39742b8490182063e146f284710b3a34a2258c21f096215c226fc59d09be23d247ec52f0a5a08943ec84ba89cf0d5c95b44df922e168c2cf8d4f122623f429882150cce201c3e582252b2e14b448881030156139c2cf84372546243c7b884df1202235468f8fa3124a17ac24a815f005e241495e8c40920b040c48284191e4d24969088c4092271f243ec8667042e24949518912924b23f43e48667042a14bc20693a30e261c3c3ec80ab0b3e01dc3258913086e1aac487407780ee17ba47ec8fd122f167c2d08d5892231ff4b3748fd8b4623f447b8917086e244248bc9170b7e246627a8478922f168c2cf8215042e14cc3ec891691fb23dc2cf88fd100e243c12b85bf09ea241469349178976353a482c103120923f647b88fd082202ac2cf859b0b424e8c333890f0432244c34586c7254612ec6ac8a670a4e110476e87e2922b167c69349138b4624462cf8d4e921f349c57784cf1ac924167c284631e4d23f610b8667100e167c47e8d270b46167c2678d4f01a62bba47ec59f1ac923de2ce88f58b3e358a479c4b5096e1f64478c2250a69) (q (ReplayFast.packedGroup 6 0x291c522802c9027272c4e4802c8307060c11e94228f8703fcb4547c18bf209923dec64b093d1ede2f585dd0ce91d9e15690968b47168c62883af183d168e1dc83ab19cd146e2d1851a8ddb18142fc91fe814700ec13394f901451b7e01d82b92b8519b62f585dd0cd91afe2ea844a8d7730ac6278359163d174e12f9656891b20041b8874889071c341a5440986020d1a14ad08d23520abc86241ffab0609da0a5c1ff02961f5c3e7821904420f9c1f486bb0dbe3bc470394d103da54043768e9505620a347958bad0ba622a478f856f0b8631b42bb8c6e83ff052c6d4814f07b20f9c1f483e3052a3adc2048c03181e07fc70394d12a02045474a8385070e0b04778831f03da3cc45cd86030d6208dc13281d110de217444b882b01f20bea0ffc03b04c64f5c1f183e70812303c1f48c03052a3adc0a583e510de21cc95092e3090603d471f86bf1d2a4d0ca7e82a51e1a3cac31d85ff2b264ecc24686611f960ebc3a981fe8d7f102414a8eb702960e1477883191b8a3b4c113821907ce3c640ca817d162d120e01d93d707ce1024501848288130a5475b814b1b52053c1ec83e905e60cbc76984091de20c6418d8e3f29a23cc401f93d712d621bc35f8483080e27fc7868f411d2a0de41bd838707120b0c16089bd143608f43f893408907120c0a746bf829e0fa41f18a0b180e09bc407440982960bd417983e507d20f8c1c28e95268653f4a8082a51e1a3cac703863b080e17fc979803b276621bc43c83af2ac2301a14ac14b029e0f941f383e907c639d45948f130076102435f8e3f061e0c4ca8a83171da63bc435685e71e620a9430182631d2a21bc43a89550ece1edc14a8c068f6f0ebc1aa86d68ecf0f9c1f18c0f075a0ebc5cd86d7025e3c2458b46bf87ce0f9473a8f1308122ca401d93d7029e03dc241d60d1b89052e0a783e507ce0fa435f814b1c7e534401f93d70dbe3014503826f04c621bc40780f501ee3adc73a8f1282971afc1f286ed07c6306c113821902960d4c1aa8b1929b230920a5c6bf029e0fa41f286ed180a09bc24193d70076281c131886f101e052c1f18c1b022a3b4c1bc837b063a3c9458c8c251e6208f43f887292ce5120e1f286bf0dda053c3eb87cf16523adc1978ed30906371401a83191de23ebc789831d09f23cc478f87a90ef6309a376c14f0d761b7c7788b291d6e0cbc37646bf87ca0f9c60686df1652534435f8eb68dbf027415c952d29fa3caa35fc6bf07ce0f9460686bb1de20c7c79895172ae51afe1f383e5181a1aec77886df0d7e3ada376c3191da51b7e1f283e71cea0c4c78980f71c7d1afe00280f51c7e0c7c79886032aea3d8235dc2b7055a3caca7e8e948ccb17fca9b92f28c2b304c6158355189d179630b86328ba7381c49394d08b470fac54e45a1847a090455c44ef8a8e133446289711212215c1ac84d10fde52b40a496710ba652642fa805512e512c6321866484f3185c19786351286226c44b827900120bea24bc84102390cde19b84970b4a16acb244337866e17e421543378d360cdc215849709ba18cc4a588791e72378219bc33709de3c8c3ef87cd089e1b5435543379bc238942588f9f0c060cdc7ab84970076099c43b884317b23aa4424897d1f3516760728b468a2f50d44c1433789623e7c3018e250102101c28b803b092e099c437880f066e003a258c4b10a2f16a42d5805300aa2e9221ac517086912c671285a11eae2f64754807f09623c8c27d8f6d081216722d0ce25080e02042588f230b3b167419b85a08b3b00ec24b8817107e4bda258c03b092e1814258898311b2211497b4497892e13bc79144b188da10aa24bc4971f0211c46f04497892e16a42d584b11f360adc2ff8f011bc216747a2937b1d06014c2838e4f2a1a0c6c772459d892e12c47cd82b91c4a3a8c7ab84a50b3a16862838e4e8b3b378427d8f6d1f02045411485a9043616ac0ba8517031e2dea258c49709f63db420484b11c4a00ec15782b51d523c045ec864d127e3d5c34d842b0566003c04085f909ba18cc19b89430bca203a258c4970a0e011c2ce84b11bc1167610d82231e0207dc15680bb011a3aa2258c4970a0e393c01f83370b4e1c9c7ab84fb1eda102430587a10ce656a434d8ea9010e10ac15985f909ba18cc0298812892f12c475482b1055e3e6c7128ea90b4e1c9c7ab8645080e3e7c24b86031bc200d42d044efa9b6119c6f044b19f3e2f647ab84b109de167471282b901023e6c326803f066e125c3018e0d17b23d5c2038897101e168c4ca8e830bcb014c6f045a387060e3c17e8ec68b3b3e7c277833709622f647ab8407092e180c04685a31d8e17942ce86148bcb00fc3018e0c8b47023401f8bd91eae101c24b8603071e0aa431d85a19a72167626e842a89df13bc25845358c0655045a044ef9c9e003c71284b3811a0114a8d44b19f3e180c3ea82231e020ad415b8e251f360234a35864d2b4a0aa415f8e83074610ac26e84b1096638d4772872b11ba3b9a259c44f08ca1b5479144b1892e180c19b803f04d236e443a83bd25b50cde07b80f5066d125e35886af066f3b1c7f78f6c841f3ddc133420d8f021eec35242098dda1b7c2f741b5863e0c6c0c84103862a4b62055c0ab0b46167c6a785a10b4602ac08181b509d23532102c7fd0b0e16f20dac497042616142b687c70b79) (ReplayFast.packedGroup 6 0x84acb87c90b86102c284802b0dee2a8a015c0210822102c00c8a8b081a14bc10a95970f92170c4e98ab9153e14242858317022a1b3c20787d10ad208743b987e5165227c44fa831f04660e8c3c1401980321044010840b026e142a00cc021165200840158019151226444fe85e90bc6176c2f689cd0816103c20889ed0a12142c54c8a8d0dee0c7418f831706b22a3c1dd91e723d6470c8f88bad23d912f60108b288057102c20684bd08ee00aa25ec5ed0bb617a42f185370a8a2732015ca570a76271a013c3bb1121008601084bd0a2a3032010d625097a006452a853d024229da00cd62500560084013801914aa14fc40944bd94ca2ae454584bd13d600ac0108027003229b440944bd881a565c20784110a5e08743e885710376306c2cc8a8b005600840138019102628ac119840d2b2e1f6420784110a5e089425e821d0fa215c41ef82150f922ae453b8a6914c229f42cf819d0fca1d4c2e293a314e626bc51180c32681306e2c88a8b00560084013801910262ae4536ca6d0a8e29da4eccab913b215142a48a9e93b32a2c55c89d30a8627621bac13706ea0c82606ca6d08161034532853708f229524f5c59313d528ae2068411293a28aa4dfc351137d301e8c982af216130163f583ee83ab08dc0ce81d4980751b47974bf9814250325fac2230fc52eb6021860517592f1615c90a8975b4d3c2714ba58e1a0d225cdc1ab073d2e2e01d808127e926fe20089be96f700d4543c5ff29e11146205840d08a22a1a451c2ff06920d1c3e888a2950f589452a448d8e1a1232511c6810cfe288c5438a60968f49640394a938fa21e9a4fec021003200ac013881693e327c454989fc9683084c2004b298816104409e850a962f092c1e9935095272a4c5514a99881610443788508952715dc54c4a3d9f663ee23c1ca93147a0ed43c149f193e215e42bd8a9293e327d42ba89f095731c2cacb4a9d85fe0c8a545c40d0822056c2974a878d2e103420780dd09792a0e10e821503ed296615682b72379291e34584b48f5f03743d74a1b85fe120a507d11b2242154c88e4a0b84960f3c0fb4a078c0e19c2501c7990f1e1f8a377c6ef0e8d27fe3c88e628c8f191c32487e2939757b4abb45618c96158430384df0dc619d24dec341290925f63fc874892eb3394625497382224b3a4b7c091012619624b6c7d90f961d2224ac0d7092925ae946926c92c71f24298493f8a8e29ea492c7ff2b15245e32a83a2922b00f420d48f7800e0a5a454c0d3019a127244cc6b105f907162fb861703891d662f29162892b125495147258d1658122b1d37b08f109e63588278869f1c5c1a74431886e123a1ecc76d074d0cd630b952a858705f4a8742c180a610c2153c625050e4b6414242758ca6158c24f41bf8132195c15341a5875a4e9a0cfc68b088612ea0c8c2a301ae5a1208fc353281503ce28081f6810b021476193b11eca03cc7be81911dfa047c72583171f1e134c301896910f209d4132411f810a3b0c9d88f6501e63df40c88efd039a03dc01f811f258221d413a94cc8323021476193b101e60c54189850c81e7021476193b11eca089c1158219044203cc7c781911dfa0c4c1868e4b0d6a180c07b891729dd06460798f8f010a3b0c9d88f6518e6052c0cf8f890ef2140c72586af0321067e07981a5033e31cc0a58609010a3b0c1f283e70cea19cc2f3830b05da552a0d2c0f31f1e021476193b11eca31cc0a58e1f0a06392c01c8f4f258221d447b419f9f1e021476193b11eca31cc0a585031c961abc3b981918c0600fca8440f398e614040a5408583223bf4639814b07ca0fa413a80851d4a53f477682a52a023e247a8863b1c3e17fc01d93b31b4a1de47be85011f1d02160c88efd04ea053c6d5822707ca08ac1ec821904420f9c1f483e3070a281c60d8c05181a0b041618333066a0cbc13786b506f20dec6ec8b191f06309401a823d10361fc443783f5118a23244608857042224e40c08085033e06fc0798759034909d615b82ad122a3e220c8c227045608641108191063e0c6435a87251f1209d415c82b11c3e5404752472584320884113822b03220c6435a831f1f1e180c13a94fd1d4a31cc0a5814f055e387c0f686d50172113c07095651bb109d63ee87cf0e8a0f9c1f181370a3506463928e1f03223e24a7e8ea5055e283c3928e1f03223e24a7e8ea5055e01fc72580f5007e053cb068dd883231c9470f8e4b007e053c1f283e925e60ae42ff886f11323a9477682a505463d4431d8079080e064413a831b1f1d22663928e1f1bb24bcc43b884312f91c9672580f5007e0f941f1889903220c6c7c786b112d6180c392419185e2089c115821904420f9c1f186b503220c9c378851a913354047528e4b01ea31cc0a5814f044e08ac10c822107ce0ac47c488a91efa249427d95691cd60c6c7b28f510d6a154c44c49259c963e3c3018c730296540475282b11f121b54227814f1bb236e47d3956492434ec4287491782e6376248ad4fd1d49244e15c8eea84eb225c35880f510d6203c13a842c921f16a4a014905a7fe0c2a2b0c5130ac2143a480c52b089923de30195b491eb023c25ccbc5097123ce64c8b9691e32dcc469cff716d9228e10e83a291231fac0ce8579281921761d693a7033651ba422c7692b55210615180912bc91b7e2ff86de902f)))) (q (q (ReplayFast.packedGroup 6 0xbb42ee85eb0ce24bfa147c27100d227cc14783ab13ca0dccb11428f84be174c17689f704ba4524340899b05d227947f494650406014c460875b0eae0a3c44580c505910a3e12f8261230609748a4919d1fd2185c2fc803510ca21b440e887d05e6516a138c025002e02cc09089e70343098412e825f076245248c1908b014226a45d689a5065e29a2090c017004a02cc130825f00d24dcc4f1908b13ce02844d640698ba62834090828d0342097c3db92ff233e01a493d4121824228da034ca0d00d21974137c2ed14dd04860d08069141a098412f89eb073e102c0d58271024228b44f082370af2224415c874a82430dd4130825f07421f1c1cf81ab13d601a40908573272e22842bd828e8243098412f839f035609bc04e837504e201a43f5819907421d344f581a1281a04841768a9482431fac9f28785048a08f44c589f31372232c09083ef06aa27e2137c26f06eb283413880690fd6098412f839f04260e843e3874d035627ac0d08025002e02cc4d09645118625943c285730b860dd4450c9ef0aea27ca1bac78513b20a3e2bc8a9084e3098412f839f033206ac20589eb034201a450683750ba60f84012825d002e292451389e50b3e15e413889a90166277405085ed20ee0ccc84d427184de098412f839f03563462137c1a1141a17742f5825f1b6e4bfa0d0c069141a0dd4130825f07720ef454c8b9b13c901a6506837504c2097c526806907560edc5218b9b13f501a603489b706ea293450685dd0bd6097c0d0835106ca0de41bd8a3313b62aa411e87f12c1e231445b8a211542507c33793b714e5068613085d3141a0684146828f06461bc413083230642290c27f840b14660dd452685d304ba2aa41aa85072386455c8f691e704e2181445041a186ea2934130825d04be45248c19187065e28cc4bb936f15520d644ed4069941a174c1ba8a4d04c203044ea8a4307560a340348a3312ee2aa43f88edf1182222c45982c90f760e340cd89fb06ca29b2034c5d3141a0dd412f8a4d13aa290c1d5828d1d2609848c1825d22920904060899f07c20cbc137833305e60fb48c388c906f208447f4919d13b606840348e6d1ccd27561ba8a4d0482174c06080e1141a0f84130802504ba097c00b89eb073e102c0d58a97033228cc05989fb0b3e0edc050907721360cbc199956d07d926863f596551e2226824dac0352c1926ce1bc832092ef098412e8371174923a64748caa910317142cc46b98d7222047d7440b84c2097412f83a1073e1f44a5e4377a2920ac48b4437585d2174c13085dd0bd6097c5d68aa706ea0bac5178377081628943378a010cba0ecc146919e86ef2a9c1ba8bad05d627842ee80250bd6097c00b866f016628041de92fe86eb2a9c130837305d64c8c1bb837506420c8c08a86cf136626d44ea8aa5153608ec0a383570a8e1f944bb49b386e609841908377027a0dd499182eb154e177401285eb04be005c33780b315564bfc1de918f157226ca553c9b7175a28cc1758aa706ea2ca25d6c26104ba0dac1a48347168f1f245a0c21508012ca64ed823b06ee2aa42e980c11682290c5948a1c96831fb42e9868107c2098412f89eb07420e7c54b874d0332167c9a04b2993b60ddc554835704761fb42e9828d263e223c1b988b72646288455049b384c2097c1de83b31476102c4f9437584c20dd21bbc26106ee26ca55cc9b90a8e27e2510c9db0a8e2aa24d8c3ab13451a3637487468ba7288434682e11362174c26382e313692a161b283468ba7174c1718a848d1b1a3451082e315360b844d84a8d8fd64d9a4d9c6f1064526c63468a210ba62a344d889b29557268c2688a14936313144d8495fa5a2257c5c24aa389e6143254acaa313ee2a9c4488a9495471fd455189fb152e0674a064aa38cba277c4488a1293c7278c4ef83ad1409278e1d583b713c52a7e1208d0c9533282452683b314692a3e05083bd11211a3651082e1135a288412e825f151a29bc34682dd042e1712546ca210ba62a2e2648a5e8ba7037434b85d295130bb43384a7d8bba17ac3384a77855e3fa2539cd1925fd29b609e832094d309842ee85eb04be0dcc19182eb230e1bdc158866f23e929963f3865d0f01298609e832893d706dc4f54a5784c2097c1e593728f13095c2b985be8d231a4416e47878f121ec43c34a5586c65992515c28d0d024e3c3524a238fa21f241e18b41074522de380814710ae22944b88181296a1cd408a94aa910f068c3ae838d057a221c45b49fd99de35b24fac60508ce55924f8c6e90fa234d24f6c3a3073e106e32a8cac805714ec01541198082046420d49eb84c2097c3b783a693bb08dc11a89a893b315ec3c249d38b124bb24e7d2150562462a4e6c8010e81271e9ba9016937f20043a1482dab6620b2456c8ad10e126be3e987a890bf11b48d6478387b60674ab745ed8182217ca5745e9878a2fda2f1c037168d176e38083550e6914563e887a889cf52c403944bd8fda18bc2734451847a3432208c65b27c9103e3fe9396881b1fbc4e7440b878a2e6a015c1491ce500861e4944880331144205840d081e10440108019293a565c2978ab915161f243e882150b8615a44ec85090a1612f437b831f063a27c401589bf23e247f4200860513fa0ee4a69402b805600645458ab913ba151c555402b881a104400c852f042a) (ReplayFast.packedGroup 6 0x88c0fb85a70b564ba44f28a0d1c863bdc79f81cd257d28362b9821b044607dc2528a098b4a169c2d58d4f1aa215dc5f149e5844615cc10d81f70b4a16ac7238ef9039a26b65f48be3098a2faa4ccc83913b525de304867092a30f540fb48ff80225522449c9511239104620886aa8f6f030c9fe45878b0e4e5a3bad62b22920abc83b4521ac0e2f2a199c77516060ebc58241038636040a0d2c7050a4105ae1b18a2315ae0d2c3e38b40824b1aa447f40f9a1c60abc8e040b381ae036c092402986160c544104017935a01a44bb83d513ce28344bb8a57146e0284014806912ee0f4452b83d5004a005c05981a51412174c06083a907c2098412f828d03362bf48438dff112617fc4308847042207444cc80f902d653ba0d2ca090ba603041f0826104ba097c3db81a513ca28d4050828d112637fc843907504220ccc0a08a85144d2826120823513c925de0148a789127174c14680690752224c45c881385921eec9ee47b780d225dc5044029805226b2102c37b172500a603483a90ba6283401482eb07860f3c5378a3713ce1d540cd944a805328343b987b724f608142e982bf0052007c012825f002e0bbc34586ab1002201c53a8a6b2b96204c2a3918e940b112c73d49f38a824ef24f7c247275e04c49ae49eb8a02120248dc3f705dd22d62bc891a902f085c3334205940a01a44f58a5707aa297c01280170052007c5068a37102e26b4263824100d20ea42e98a11051a1ec47e5888d116a4f74a3b819b13de08144f949eb940a01a44f583c914f2297c4d68029003e009400b8817146e283412087eb142127ae4f38a79140a26b40348029003e009400b881707ae27ac5338a8f1419281650282eb14dd284603483a90ba60a346f6928e940b2a2c4d64a0189d214ba4fdc4f10252142a4fcc0631d71076e2bc81da8b1f1ffc5b243d384961ffc1e981ad1df6163ca0249f781b600b24f1c0b120552786274945d0b164ad248dc19d2692246c9f649dfa42e59f24eec08d28d63ad4ad3411d811e011c05b86090c962a22000c0010012047231cc08b2bc118de3ec87cb0e85171e31c85c70c6d276e019955c84131874b2c40198032082203bc01900ed276600c8a808bf700642fd41b1803206c24eac01925a9069e00c81a68dbb006436e49c1803259d2091c0190245055600c815493770064afb41878032061a4dcc019171d26de00c92aa93670064a5349b1803239824d4c0191d81269e00c94b8934b00649ef4125803204921b6c01906d9268e00c933e934300649be499f80324dc24cec0192551055e00c815682bf00640af402d803200b22f7c0190bdd266e9f0878693171ddc2e4497787a22872497c2b1057241d2480c5771cad22de8a682af210500f601e8416914308845fa48918e362eda1bac5d906e921f61dc8c04854f0194153486d8ec65872432ceaf2bb920761b48a1a8eaf1884480419f81b6067a2d0c2450b4110260ae8408892b0234a2b440b8d1e125206ac019057e174c06a40578b3e015a1bac5e12bb10d3eae6848e865f0fac497412f86ae586a090c0db28a103fe1a992f0818b1fc4abf4069818a01a417689ac818b174c07f8a0d051a097c09780e124f6422c0728fe880d3283406280690b2a04bc12f85d301fe0a3412e9149024203842ee85eb0ce2467c2ff8fe900a657bc40a4135834604d2097c26104be01a49b98a0d025e0eac51b412f948a0ba409742f394d6131452f428f81a64a8a097c2f306ea0cbc1d5840b0b3e068c12085d301820f84130825d025e0a3c4dd8a190fe20d641fa88c90422051c0a48a01069e2842205c2f3065e0eac03481210ff6031450986f726ed0cbe1978a4486eb0cbc17989b113510bce130825f00d24dcc179828f14810bce130825f00d24dcc179812f13810cbe175812085e70314130825f00d24dcc19787ef05e50cbe205826104be01a49b989a702420dd41978a2488170314130825f00d24dcc1a88359162e28d2197c26104be01a49b9825d069e28e419787fb018a295451a95ff0d9e29821bac32f04c2097c0349373134e08ec090835705d628d41fa88b711890cbe062826104be01a49b9854705e7165451d412180d203147948120851f01a413086eb04e30dec19141a186ae22dc499412f818a098409789b2818b279c06289ad141a01a468c81a104c2097c9b985dd0bd60bcc51a89e315124bfa0d0c3eb05d20314130825f00d24dcc2e98025002e268c4d380b303410316062964f04c2097c0349373146e09c450680e1004a005c05982350ba6030412f80a12c8a2bf2138c0e104c2097c0349373146a174c0128017016628240d0c28d0341069651a819b13c9031650680c50ba60a3407fc26104be01a49b98a36818b03fc06282e905d6268c50a84d1142d03fe0628a1501fe0314130825f00d24dcc2e9827101c20bb450489df142e278c34081a51182222c16480c7099658047f4427184c2097c03493730ba628244ef89a313c6066c060946527422302090c5d3057e0bba07fc0c504c2097c034937314090316130825f00d24dcc2e98271133a28ec1478a3513c60484a32918301c2230444582ed147e1a0416480c7018a132c7f4803500e220c441d880f11b203d407f94e921ea465c27e9194851f098412f806926e60ba44d384d105d628fa138c28f04e23464179c25f0762)) (q (ReplayFast.packedGroup 6 0x23646d18db50a1e136c2ac86b10b36157c02b90368567003c19b85031b6a00fc15941d1801e0cdc11487cd0b4a16a410d87db089e07446e48503031e1d0499e41d188260742215c00f066e37cc2808dc903a2536a0a8c151085616942d4810e885708a410d8988856710ac26e87291dcd08b607a94ee82a311c43e687db0e8205440ba82b2844700d47734153845a08a43e685a50b52086c11187db094e04540c68153089e1ad4290c7492679054e10d8229094e370c11682230a42054c35a4521806a148476a86b9106e4b0436d951f1db51b6e00784f5066d1ae601a84b12a1e3922290c00f066e18149b28edb09ee3fbc777859b1d65129e2538e3a856710ac15985211ccd129e114821b032a003c19b85050a06129c76a8601889e536a2cdc6012709129e11682290f9a16942d4821b04461f6c3a284a6830305f40c0455f9b924c346f945598b52169c6df89031bad0746215846903a1149615c8cf88a432044258451f8a0a36d2258c0352a3112b601182a882a3003c19b850502a100f646a803c8957003c2828336894f4cf435a4403856212c21c2c041166e23320c0c22d0452086c111818086fb0e1435c42e78c061b6a0e8c4731b91071e0298473102906d6170946a834714845f041818d6a37740b98e4c82a705d40bb8dc2801f15cc3ea82290b4a086c11187db0b4e071c0c08d63001e136c7f785590752054c2ae84030b1e1bdc1738ce117d234140d183510a3e0d2c6b68caf29b20d4c5b941a3846e16942d38d630eba0f743e687db034635b43a185a50b4e358c2d58d510b52356c2cd837d16e605240e884ad07d9068e11b85a50b4e358c3ae83dd0b5635442d48d5b0b361bfc3f8960f1192230445f8939094e157a0a9c1810b4a15641d4800f1fde136c2d38d630b56354462585a91ab6071c114821b0b3628646b7813d079e0f243a98d0519c21fac0d181b510aa2dcca6c8d6d0dfe147c9ad8367195e21f40a988c51192230448488bf29ae1494255855e8a3f08a42d287db06a20d5428f485587b616942d38d630ea616ac6a885a91ab608a42cd87db0292074411e84ad131e0d441a9851f869632ba256c8c51192242445f82110a3e12b42af41b59fde08b411485a50b52086c11187db0de20c6c6b6834b036a39a44e186b48ab315cc10d82230ab22cf450c45598faa1f347f2400f8ae61f543e685591fca15640c085a50b4e358c2d48d5b038e08a43ed83a905ce0f541e88be91a0a1bdc4498115026e0c64189800f16e60d2c0a481d110aa0d4c65748938ab215cc3d9c6f70a1915660c085a50b4e358c2b982290436088c3ed85ab143204f450581f703ea3414974850d062a1bc418d8d6d069632bc1aa8e8d1db5155e1468ce085cf06740d18be9079a33820e8c1690b5216943ed89cd021d06062ab88930b4e07447e981490a76286450481c70ae61f543e685a50b1e1bdc11c87a907521ecc2ac891f118a23242638857030227cc5f38aef03823a1c1738c8093e7155c50487d514321f342b986f70f52169c2c787b3038e131c1e5857717422f04560947105ce2eba3d9d60b179915661a88a190f9a1f542b986f70f4a19ac334835306b208a43ed89bf137232ca2abc1d1038e1f343ed85a70ab20d444f988872cca155c1ac84230f6527ce2b984028ab315cc10d822313e62d4c2d387b30de215624f9c1c705d616a40e885a51cd21fbc2b9821b0446169c09e840303ee3844443855707521bfc11f89f3123e4e1c46284ef1212590ca564a1185da2b2a4f2caf70aea2bba201c7d50f9a526a0e8c40303a2071c4f28a090d0a0b8c5d744038806279611492fa923b0bb443247b3a95235d22abcd030aea342a201c1d1038e15cc3ea82290f9a1f6c50c89e708062fb42ab835105d62f341aa8bb50dee1ecc1a687a5050626822abc1d1038e155c3efc2eb1799155e50c85730faa1f342ab83a91fc9155e1ed891d1432100c5f686ff0fde14e42d38be70fbe1f342cd85ab123e23043558939105e155c7aa44038fb61ba44e641d1838e06ec2bb8a090b4e131c1768aee838f071c09b8403038e04542d285a713ca312c6b18d6b16e606741198a111a0a3d0c1db88c910c2003c0e84a11880606ec50a8a1893cb100c0dd89e48807100c09e81c6910f2e545b844038b4a169c5048a1117d1071e2b9821b0446169c44381f5141228442b982230436221c0fa8a1902a228243ef822d0b4a16a42d385ab1896358c6b58be90cfe07340e381cb1c0a286c32d882f141a385c2a985571c3a3fbc279802307a215746828da719c2080c5ff8c83094a0b741368402943715cc111821b110e07d450d8a198b4a169c50bca131ade358c2bc8be8942728745f7857517cd27962d38a18910f27942d385ab25d202742b987df045a16942d4821b0446286c9988a13261635bc6258d511ac63d7c2bc875317d207dc1d48a0b004234146708203110e320c14582dd094a379a509c5a50b4e15cc4f28a1b2662169c2d58a130aea285a509c5ab142528762bb857b1ad1286e3ea87cd198528665088a08942f13146a74a158faa15cc2c74a13898a355a4f2c5730faa1f3433989e50f520f5450689e50ae616a42d39543154528462628beb0aee3592506c5e70bb219c24f2c6730b4e15cc2d4821b0446181c3d0867103ee177c2f395431c6e13cc98a85730436) (q (ReplayFast.packedGroup 6 0x19a43fd866b0f222fc6388822e97bb02a41eb4bd98baa06025c7cb8f2c6211b46484aa980222aa25e8c001088d2ede1c792d8975b4144927846d24d92e96386836912f912163fc8484972b0d9c9e54b8fa17e430c2308fba96fb044c0164b658c922d4e3b485ee9683243c38985ee94bf297c6904b3d887a189a59bc4c719fd2ca65be8fbe962f11848644a8b992e2a2c68d4b038eda17ba526ca4d1fba05dc828496ba93e25aa56ed3391f6205dc7df4ad5a28644b42368fdc959b431c39590c28f3b1e741174ac3a6723eda55cd0a90e5242b2405c80b06ae324a555c10b03e21432554c20908911c4638a87110bdd2a9e2fd8aa5836215ba550c01929fd2a6eaa580b702ce1372329c653045d1cfe28087468e7b1cf439f822e953340ccb21924a88bb11d422e8fbc952f19342f74a958046059a548c39504512a3e3c8879b045d2a2e1ab8b5495130ef45ad4a49949229160be8a4481bf024406f4a6f97a20ec4666485f94de217c921872d2469217e395873124711bf62368ff088a71bf495d903308a640fa22ad1a308aa217c7f6445588a611547f94a858cea1d7c2f74a79950a29e48124a8594f2116c9144405880a47d2540d05b08ba40fa53cc45908e6407253ad0d52baa4302539d2a32cfa39ea537d1f723e61ca48f742798e5617d413c4a6d8f521f44313899c94d7157c2ac867494d3293490a4a67a1ee05cc8c44a37946e1f444be4a61811a27b41514a5f99360d5c5ad4a579cbe47a250eca1d2171295694891e8949b05f40b9913a94933f3c0bb9020948b05cc88f4a43a00e36748f74a419fe205cc87c4a3f84da053c23e83430abe17ba51dc08b2b0910162029240947309b40a7822902ae122a51bc6eb146b1fe43d34a33843e07de10b81f6944728bc5118bca945f0ee41db8be0823305d4a7a811911b2002441d89da945b118495c4a278f2a129a512c047016d288e1de8cfc9443014c30b952e943b1cac85e4a1b89ba02da246c8012666123450cc2c10509285621187470c0e2702504c1050059280e07680eb045127e62fc85ff21bd27ce5ee94cc939b2b1c56183551599272e9ea8326937b140419549b5931e21da2b6c1b10ad925ee265897a936717ec2b4498f8072213c4218ffe931704240b348f3993253b447949899a220d4c65c497b897e32da36cc6030db105360a6898a92bb057c29749058c9a54e2472c03b2b35235615c800e919b130425f8d9e912713045f8487d90fa433415791ae90fb0ac415c908e8b931df42e44855873a0aa2426cad5098e327a155c39d05552126040800e892f00e424b959a90830adc41bc2b521ad06be0d981af0059204604b849e901f16fc2de82152991202e1a9835919651f8e4d380ee831b085c9e9415b87ce0564114412382b6091c091818c8fb7039481447d586ce2b720b5c2ff078605aa3e6c9a30e13035416e46dd859a06fa363c06100ba08a221ac21f25ae4a1434784ba880b449491590270d8e20ec46c8435080a489221ac6c710624a7c0198173246e10d4745923109f64912363c05508c21b1a36dc5f525251b1e0b9803300e51ae61cc82288d6b1d941e387a88caf284c50f464790164e8a1b7c70d06dd18ae61b939f1a5516ae1b289b28937127424d86530ad916a638587488b4f1f64310828f089116962ff8264800300044fc420980020822092c0010249166e00089ca8abf000432345598002280a2aac0011379148600088408a3f000448241238002048a26ec0012bd912ae00086c6894f0004b3b444580021112245c001234d1216000968084e70004139447d80024ffa217c001254910ae000948886db00041b6410b8002042a20bc00128010cde000884c858300049ab42b380022392080c001020108be00087e284530004117421b80021b1c94441b78ff61bac4be87d10e121b743d34195a42e50820c0c00113f21122006c00d000a029a04cc001268606fc32b809904be011c9088ef5248e198c45494bb036e0924952947882a71734245415186b2155202bcd5515ea131c6b6400fa5e600eca824001801e0cdc0008057032a372202bc0011bba054400783370826054c6f9872d030213e402b4153808600040a88ddd02a6003c19b84f71bae105c46c88510c56147a0cac501000237740a982b31be506060008df302a6375c357842a82a7113c000815106a208a43e685a50b52086c3ed81950a423772000c7db02a20d443e681530e8a08a410d81950b4a16a4087815302a200d41a8800f066e3e4c4bd860329b609a478e88770a06213c0c08e4d000253020a9c153001e0cdc4bd850129b63c740a9c00f066e13dc0a8803508e212ac28094db1e2e054c7208837258218aa0a9c2c1058612120a8c153001e0cdc0a88ddd12f6129c78e842f01c214047c986032aca0a1c73f442f894e3c744bd8ddd006a169c2d5842f1c46039423e8f5517b2212424d918f1f1a01e47cc80a688fb039400783370b5614045758f93094a180cab28d80885f129c78e8ddd001e0cdc0238ea30a0236bc23e8f550a063e4c7b48e4d0d5e03dc3018407006a003c19b92c7248e3bfc7538645010e2574156886f136a21ac407842f1b01129e4bd94da83a321c44a2952282a305440e8442b9b92010c2af41d188561b3c0e882b329b6372202bc6cf03a20acc6e48043082e23544aa88cf112e) (ReplayFast.packedGroup 6 0x62592c58d18192c8661d8b2118b62c92590c53d0a922c82337c6070abe1e2c33744998c9e1262329c7f90e85193e327865296ff39b47244b5fac662d7c5bf84bf172139be4d8848e9cdb4b3457984c71aa5224e93e88928a6f14dc6944bbb820a2eea735c6550ca21cf2732cab516ea39862688b729cbb0f9c386855e987730ec58e85411885393672681be9cb7164cb0b4e4b8086392a72bce0f18512fc61f38bf09ca7434c0e491369c9f02a42ac4e1f8a6e387c5b94e4da8f2198a65cc32b19720c9a725c03b007e41a2724caf11aa213246b54e478fa602a464b4e418fa21f1c3a04cf39c822faa5fdd59f128e3bb2413c779104d2f6e6278b1f0a823122449ccf31a5115462a88bdb11262fea663c3bb198d25f64be8dca9c8b26c425d4e439aea34241dd8bec9c8335cc68388b51ac938fe0548a8e9c77313456584d1189538a610a81f2823311ac08c41b786f606da04ccf4101310b0e22f82c28b3f08dc2cf4d818c424a72602c4611b0127ee16b8c04880717fc20145db8fe2176a014c6c100511f562c689fa86eb179c1ba47698ed238a20acc1590fa91ad63ff86b48b0f1ff42c3475780c61d5a5c5c66b0cd20bb400b85ee858309b416045ed846a17b228bc0370a2d27164e296128f07101c5c5459f8b3e1e0a5fcc3b717f115561f385548ccb0ae433241518a8205420c3c069030d38d6ace8d8e9c63131c5b64e2f9c5e131c6aa854716d938be55a854715e930b656d8b371a092e8e5d18c2c97ab0bb400b8bd4999b143c289858d09e529761a595bd02ad275e666825d068d27462b884f50add27164eb8a5d13a2150c4e24a8b99f247ea3e2c7c51515043608682289c530c1c1d04e2580d2269a711c6c1074538862bd8d2e9c3f14fc6ad4ce782be14c265fc3ad19b52f564cf8cbe9697520c6738b4a934308fc5a64537934214dc2a28b6e93432f545ae490f8cd61fec4d0899d121d33a63fd826d029e09746744b41968208ba19cc70106712c6658c8b1a840f27041034c5d98ba30ba70ec32707960c2a70dc0af016200b257fcaff1635385e6258c2b18a253945d04e15846e0fd25d5cbab077631aa041c3ad010533d63b28cf496332c9c1d78b1898bb55346324ba397460eec62e4e11824e04e40164aff964e0eec57f4e0f988a0eec5cf4e0da04211cc91a4e0999f2406a703c7f107dd38160238a3a9c071aac6bec6870d120062611c1a71af922464488c23292d37feaf88dfe8583053c1604dffab9e267a6fcc1e1140530f66228c29173e009c61e4df38636144a6f8c6ab15431a245504ded8bea28826f5c25701dd379e0d8856a9bcb0ad415690929bc347bc15a90a89bbf42cc15791949b8b53f46e24ddd87560edc5e04ddb85fe0e7a6ecd221055a2c3a6ebd1e9200e590c8f94dd5a14a0abc8c34dc9a3360abc85b4dc7ac520ad415690909b8b380c1578e908197032ca81494d837a3032318c5f7129a18c26e1c3d7172b0bfc5ca4dbf8fe22c4a6dcd31b28d2006c2264db78e26189a6dac5ef167b1c4c59e4daf8136069c0d983d69b57462415790a69b531ba4b304da7856e0ac48ce4da38f9e1f843554d9f85620adc8a44d9d8bf228826bccd791fe9366e15882b7288136668c382b123e9365e3e495b69b2b541c8b14d918bbe11326c7c3d705fe0e9a6c6c2b921a9362e15882b9212936062fc8d809b130ac415b8fe89b0b07841c883d69b0300d495c4d7f806a28823b3d2ff056a1d9a420c841216935f60d783d69af735ec92f8473207d35ee22c845b20b535e615690269aef518c8db4d69808e02ea6b3c43f0059351e0768a0300021d5a6a1d15b2412483402cc64500b122c61eb830d1901016604384a51162016269ed191055a47d269dd14d055a45a2668c2b11fd92f5629d8d24979319541524bbd99a22f245de83b317a934e632a822e906f20dc91b4d359f6e0ae480b4d1f856a42ba68dc2b70572429235cc3e70d71345e15c8fbe9a2b4144936964324b91ae60b286b925b13446b1f82b9056242225e2cbc5242932f615282a30bae32f25e4c3ab07722f22664c3331629168e2d18cc90766342a668c3b7077a0ec46684ce9850633a25aacb5519fa0ecc6634cf58ff61e9a5aac3b90756336a598cb5516d22cc41aa8b4a99d7129c23e83288d931b241914ce98cd219ac4ce8bf0994f1e44324867496c7349c63b8d2919e251c46694b55a9ba0d4c1ac8ca693ff09b40a7828513fe2862583cb552492346a4e1cb6b16962c1c0138b629017391440589c31699202e4058e3099cf150c5ac4ce582ee05f47e44ccd8e220d2a56ec379064d2b0e56e8ac2998719243b84cbf8cb217ba64bcc9707ad1ce63f6873896070e9c3b48b028c73011431c4cbd8026109265cc2ff07ad2f763e983a717b932de04693d129e52d4e1868319022525ce4b992d885670f9411782b316a532ce095802c993f56eca734c9b8ed20e9a548ca910a4132664e087408e1f1fec387822e992f0c341d34c918fba089c599808493ab02bc4ea4c8d837e0a3a613c655184d32063b79388953707a454d4c6f89ba02ea550c68715412a5600d8a9498db078426e859b002202da387c20908961c3c4d04c5f9cbe4b642e54c27872e0a92612d0d50e5643621b7c80506dd306e000844a981b09240fa479d8f261e72602cdf9042e55c42ef848a97eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc7aa950b002e1204304899c9eab120430495a71ea93d5eaa580b928120c2a1cdc39b045d2aee55d8ada9eab0cac1b982ef050e3ad45bf4f2b9e560bba54acde5152a1ef27a9c26d05113d4613d82ee9e9f536c8594ef7a9b6429a16dc2db2ae137964088ef70f7937266f28dc89e8b09eca194ddd8f923772313ca3106150486140816102410a0e38885ef13620a0c21c86269e832d941d249b98e2226e279fc47b1e7b397c1444f31a8aa14b2797c43d0a593cb67918e0c92bf1efc4af4f2ba5fa4dec16e4c7f98fe341a794c0150092587a793d5a11799395e72b830a9e4b08ac3f092a29e4711bc23890249e4310e434984b49e3f082423f47db8fb642f205aca3301693c760d885989e373c645bf44f18046044c278849e9e3327dc78bc9b12545241e25a84b700ba578a291c5410dfe05244838522901f3ab427a880e9d5b14b429787c927dd26763fe899d2c2939deb3e9217198d30764fb84ba836306c460e4543a926150c2a28b768d8b1884362417182e209925e8ce7717a1041e284810709e535266a4846508ce4172428c851023510d60f28eac820f041c28941f7897610d40fb484b909601ca78ac1cb039e448a62dcc5b1681315662a847a9e271ca436b4eb78c9a097c3128e5f16ca2fc2663c5cb259e397a65fc1e71d6d2ade2a4853d156d068e0d18cbf198e0e0c1da81a29a9340d423992549a8b35246a284c51a6524f6340893c8d331a6411749f781ae27da74dc05d0975331674d8cc49b2712ec06b87bc97e735745f98d5a935f1f2c4d745158f921452662d27f1a5532ee65d8cc50e0a364a6dbc4411b6d3c3e6ee853083cf11c4231846f2061077e0f381df04511a6616086989e1b25541734f0b8136057a107c617041d3c264ce87a89e0f181430185f924a9316e3e98c5a99fb5744a564cbf997e33f2759c7c91d653c0e0d6856a8f9b0c143e64eb38fa21f645a04e57ab8a33aa6eec7d10fb21f745a04d1daabe052a408c64b102133b610485ee98bb2d344439360934b2694973485583ca286a2cdc1eb03c6166a1d8c3b1077a336a256c09510a90e6e32a839b095a147a60ec5fb0ae12ee66ee8bb917992ff6029861719d901060208c5c97a71cb45e7c73121c101060208d1d077a2f3a020c3b9076e2ff201bc041006e3f3a5aac99d0f4d0d5664e8cf106aa34b20c6cbd31bd102ce059818c882f105c7594b15aae22a42431cc81037e218a544ca89162a2c12544c3b7151111162228e7a94eb29d45aa8fc308d23eea5aac46b08ea430a1d7cb55185230741d78c449447288c72b4bd397a636ea780c2ed27ce02e222ac45305621152701c2ed002e380a77fc0b9153702dc00d8a9a9dbb4a8c69080db0895304e6158353182535e690d921f0ef64862617cc2f16452c561dc8b149a730e6c76e4c2f985e0d4c60a4b9f973e0ed460e4b499b1235e2033c16300cd1b263648b4897a7190c543406781b6019a5d8d5011a723732197c32f17622c141ab8bd29dfb0bac9f14efb8d163cca61fcc3f24393be66258acb099a30da52fc3bd076e297a77bc09304513bce17181be9de3341496f8d6c9ddf312c62384c71595168e2d190469d5b04a40ee8001005936662788ec485670bb400b82b30fa2521a69ed35524012d6e69e82b71b312cfea6d91e687570eac5ad83b3167d387670e832a99db4d343194ccf8dc61bcc2f74cc98a1e14a475646fda36a1bf48d24bc788da33e25a4c3232a260caa0a6c5ff029a099a1d6ccf923cd0cce67683330a8e2f1a199c33319922d6c1d68b48978f2f1c6674ee9abae414a772c83301713b863cf8672915b0d8445682689dbf1ff43394edd8caa1dc276dc0d11bd53b56304867482ab01240aa4ed3a4d60ae48694ed187f6309c1174ec7842e4cda761c6a10b8d3b060f680b89d7755acaca4eb58d2e3ad275cc2b129b6469275bceb7209e11948164eb788e6119c9264d779aee0adc1589198962f2c5c7df4eb581ba0b72759d3f70bdd3ab628785130a4e51ea59dcb3b1a513aa61768e3281ab0a7c06a43ab87720eac5a44b478a5a2d1c2974d55845e082438c4d1f96ea19745bc4d1b9a36347c6aa4ea7a776341a752c3fb07f2309c0bd95d3251608bc1a28a909d470424185484b9096046a0edc65d0fce076a659c13f19652ae655c90b09d2f023474ac2d12bcd39b64d8828e9c3f141c2404b6181422d826aad0a5057247d25a5c255100a1002583cb4b160d14de63d85369a4326c425a4ccf9cda333c1da8d2098f7113c70f48dd91ba31ea6a6cd4d1aaa2db40c28cfe9d270ad486f4c5989963162748d0d5057249b2747d30724813a366948a1f19e1210606c87a88b7316e43a54837906e0ae44204e8ba46e1a8491a4c618b4231825c3c5f90c2e2e1a63fcadb099233fa348cc7f15a1035606a86909d073a0c6b54e879a022d342a08d088b3f05242cf4e838a762fcc6ae4e7f8c0649d23b3d6450ecd39ce87a90e52232016488d47258e4a1aaa24cc64f00ee10e424c4375861e0dd2736cbc717a539ae34b96049c930c442894e29843a38a2630c3f5143e23044458af119061edc6a84c55a42e4dea25fcc61097e3152500ca0126792ea60d885708e831f743e78740821b07a40f08228821304240864a6f975229bcb164c5b967a267261dc6890c4d30363868740964b06b45924b919cd6) (ReplayFast.packedGroup 6 0xb841b9837b06ca0d444e2807709e2112a424c94d189d13c6240832907aa13c4227840f06520f2c1ea83a92b960bb4070850d0d8638fc4248c57037e06442b488f10bf224fc32786a11ad5315e6778c569a3f572c1769649086e4c9a677c44f2b960bb40878cef086e326e49f88d2909306f422795cb081e08e417680e119360a2c0df8191273223c4afa89fd07da2324460893511163f242a38f7d10921a842fc90512aca45da64dc44f193616bc677d5cb05da03846b68c4b2c9620b46c586a11fa5326e176918f189e592421b894dab960bb46258c4d163e30ac0a88c4889e3572c07580ed1c6e011c2788c6e8897144c225807706520f2c4e282e106e60dec1b28cbd1299316662584cb1899253658895cb07aa103c11c83cb084e0ea41a882ed0a1a136c3618e3f107a0fb446288c91182242449a88b3129a315c4488d8d1675315e8c78a7a929b572c4a68c37231e2d8ca2e933c929b572c176894d1b1a22424a6d18f129a313ca2e851d18b2315a4a6cf990b62195c2658f7c8caf33846b18c8328ea312a03bc9c5050e0b84194837306f60d9403b8657129a120249fccef127e57d24a6c2ed284e20344a683d7037a19cc1a8841f0a1a136c3618cf307ae06fc4588c9b0931195e32b84809557018c0b3465781da03ac19495cb008e4c74501800109e1193e82b956522f513c65558fe50a19071e8b79565206501de1948373089625341eb81bd16222714143837b06ca0d44a1382ed107a224c406867301c2143426d86c319e612bc32784ab105213c42798a170d2601dc2f88657038e49ca32bd5cb05da18ac98584cb2c96195a679c2ed01c24eb450b85690bf233cc0e3d057038e45ea679c6a119e5112e19489c50a2603b402392bd263a175450180011a3e112a4e2c9c508fe103c054848f1c1927161b9837b08fe0ca417689c5037a2534a138893091e580c7268e469533412c7e249c595320bb433995cb01c2011ca138893091e580c3ec808f138a345668a903b0c552a66176867301c239ec31594db15313fb67448fdc8a6b490c29a922e909349b442490d49fcb14a40b34fd38bf21ca4ab291809b1b362c23a882c9a3f14a42864b179a2a347c6c682b9162d3f266a88fcb1905347e68a85ff057241f4ab28fbe95030bb40708a811a3e15246c8cd750cba35c2540cd911501347eae582ed1a3d2aae55595429f6727540af808d192d2a065408d149b23345423a845f24bd2a6654c92529153033c0698d91115134e623e8d39045d0a461488c349c4b45cc03846c38a4e1884361871883bf07bc71281de9f631f2c3e987a69f5f1ee43994fa985da03843158a231f51245eab889170a4121264249260855702544508655055523de32188f69f5b18bc39b4a7b989630ac5dc8a7a9f53409c92096432455065e302819684f347c48e49165247e09e491d4fa784ba01940164fa3806a399c73f4f9f856246ea6cdcd9b08e64902370c6e125a626c27a0c0691e813e76136814f28324d7c245469984da053c2af879b0f222a3c16a86989f3720b414a846d1b153e665b18c369f2f321c9a98a2285e70bcc1374bbfa4a611cc8194b9f9eb610721d8cb9f07622f841d98bbe973f2e7c622496781ea259a7c9c9f114693e4615182a5003636427c7c1bd25922f421bac6f706520dd42894f8d85c206fa7c5d3051c1b0bb4449466f8fa21f1c3374de79b1620b4230887c9803172c1444bab97560ee41db8c009b2b3bd471b8de686fb46cc91991d724d6499c321837c8ed7408491b8e0d1b2915a67c590da855352ec9a182a90ed615a27c5d2731092498a65ac4c119693c26339950b1e113e265a480750cbe21c47338da72481189e3398a0d2b4e189a7c2c6092b4d362e6c595989cff09a49c58e7e9f0730dc7c0d4c318993dfe339930b008248f27becbeb081a3592089c225022627da105c2b1213103a610580e89ef328a44ec4c6595b6287c5784c218562465260acc0f143e30525d3cd89204d0ed65d38c65076a308259ec689167913b601184ed19cd07ae05c81eb1435324e83c82af22951fa621b8d208343287c6858b4d1a121fa411f8a1f2c9a324c0d08b4c99db0ee49f248558172011442a4bbb8abe33b21bac50f0b160dd45dd84f29eef12ac6aa4b4f91621662582c011003a3daa556caad16092cd659a8b4e9e5f15ec57b4b7d85820a124f2c1a716f918c6021863085af279457840df85ae037a722c4391c893b8e89190f51f9e419c2fc859c960320e4004807293132c044c4437d855a0df2483c7af120d212615c8848836f01a40db4db781b6506a389c7131e5d1a4e3498db69b3316346cc45a9900616a2707c7eb1dc524961e3892493f7087c4fd42db8ca20b6a504c26114112a5e12f8a9684df09bc00b4a5b802e0bb452d4daf803636ba539c44f14e517b61f085ec9473097451c4a3f84c228fa6a3c7dd1a8d28be5178e0e92d70d444b5467b8cf619f44354f719ee242f26dac4eb1b691ad69f486b508393dc615791a09c1303947044f6d96ca521a52fc51b065f297c1974b0186b22c027b5c43b18393c2e10e82251e153da67af81cf039a41923e6c3070f993d9e1438eb505dd3d9674a822e9ec319349c04f5fa20647c40e590a49eab19cc4888f55141a005c2408609009219c4095864b1e352ee65dc92dc9eb719345a293e89eab)) (q (ReplayFast.packedGroup 6 0xdcc1a895cb0f5a25d470b4101849207e4093813903bd02ee010813d004201140808163061e1dac31c82ed0ce64d4c054877306e604541a880bb27363ccc706844f050e280c0a084810a0613f45dc95cb04720bb407088f12bea0fb4462885702fe00d429a8e670bf221bcab288fb22ca45448af84e322c1058e17688e68203008409e802101da03ac08086390ed60c3c17089ed14c2280c406837306ca01a402283512b960bb471b80bb02ce023c0b193ab090210ac28184fd1b2a1eb450b833319363dfa0b1c021008a02ec1b295cb01da03ac0808639140638dc0b3876b05c20a1c406837305da058c7d88f331125058e31c830f13da0bb4070894d0a52058c65f83b10c56409c8b489f52449058eae5863913da298403480450a064af46ca85f1142e0df4448833302c62d8a406c0210c720dcc18783650ed6095c0758a03020204f431c82e114c20a1c12b809d2b96038471b93a327e2059c3e488eb284e140c2408197197e3e5c58a8c3c8ed70c6401046cb8d9641ac72946cba23e42d40e592328d7f4d4c4a385988b4f287c41e452d8ce2192c73644d997d6111e2658be8822309247c540d9aaca45a205ec6bf084901de046942080430bb41b28077061a02f406c82490b2e501c01087ad141a0c2a06cc0bd00ee0c341b9837b06ca0d4406c82e10a5a13642408609282e06f405482ed0ce2569c313864b27ee044414784470a191366a0b81bd01520bb42d3851309b2393a2d3c609084a0054313452d861a0984a0b82e1162202a41b9837b0a56120429687ad28ce13d42d385d9ab96043a2d3d36312c62d52296d417162220dc54c80d327522122295c37b2b960bb429588910ece3234449452b85da20dc1bbcc59186d036605e80a900ee0c341b282ed282e0ddcaa18a0d01b20c2c170946b074a40e44108811008e0a3c24cc48111250dde1b980bd282e02a403b830d06f60d941a887ad2a8603641bb84811dea3814023828f017602341d282e1088f2ee4295442b9aee2a621bbc0bd00ee0c341b2954301b21e9c3e487ad2b96505c054837b050e03b41bb933d085632fc59d442b962e13d4296437781c20ddc7838cbf14f50dde1768ef506ed0e6e1db95f4838f132c53741639b362d2205ec077061a09841b9837b06ca0bb417081c7101a02f4124828703e603ac0848e1b02c611fc000843b0356395a0b1c163169d07ce12481f282c7092413095cb01d64af408485d91c360c2c215816300c64cf44e240bd838e0d441b2837b06e601dc18682e1050e111c240847f05da203433982612b96519c2d38b11037a02f42b9859909320e6c3e889d1037e1d9c278439b8b3251ec9938767037e0e6c3e989d089330bb433995cb01c21dac0d08040817b11fc176880d0a1a136c73a86cb0d86126441480bd27591266176880d0ce6126467945a78842572c0768e372a863bd46378aab0a521c4c78e850c888f01dc186836505c2071c1438b4f088e019e1bd8373129a0a1c176867306a2572c5888a81267a22443b38893037e32f403385a728f614c426d8cf295030bb4339837301c21dac41b8c591445253617686732b9627147d48a811121111e13082ed1c6e550c0238ef5257a00b42ec808d061640e43e98377851e224a0e3d3b706ca0dec1b98077061a0b8414393a30f92509c12b82ed0ce60984ae58377162231040e3847f0902108427a87e30a620c147c88b530ece2f6a0e3d4271bd631040678b1127461f241768673038e32fc27a8531129a111c5408836838f2c449d187c9284e095c17686731f52071c7c7898b89ea14c21bbd42727461f1c04e898b089e12042108e05017602341d285a316a6509c2b982ed0ce603845d38b4906ee2f640ba8f8897b3541c8924ba7989e2e846158dbf183d2d4e176867301c2168c3b5498ba7461f2ca13825713162c5c5a7ccbf038d2c5e77a92bd1c0a0a3c5ec4b15974e55941bb41f3837a07ca4c5ce3704ae0bb433995cb1f5239ec0238c6f101e262a581ce7d206929eea6d916d2aca40b2336cdcb0c1219b420e8b02927f24fca6d8c93278e55947f5493fa9b6324cab28fba8f3b20b42398d8a817b187405e479388e640ba32bcbdf19f634fc0138d4a83033e7c9394077850e0ca41bd836500ee060465f8481038e02a43ce941709b3383424786c30a1d071e78382ed01c219cc31594db038d112e2f39210830301dc2b9828705c20ca41d4837306f60d941a881810f460f541e580a90f3a1e4ca0b844b09b213c4295848f03223634ae58cef167514aeae582390ae60bb447895f5127e0fb446088b30b16195a278d5cb05da2244b249667264d13660de95cb282e08e42b982ed01c2136458b918f0d8606fc0c8857111e257d449f83ed28da195a26cd4170ae629ea225d5cb05da03ac26c8e372a86112c95181670a5611fc4494181865213c40c04863aaca41420c0c1bd16220bb4339857306520ea41a884f516a606044318249291650c47c5852108fe2a64677918e95330bb4b24486387ae218c2cc49c585da19cc0708d14830313d40de8b1124f20bb433980e104ae4e8c9db8c411bd61f1c1eb83a704be2c544d385df084206044a68b17150218ac54c8e250cbe21c47d1494d85da3e0a278d5cb01d603b40238a3b03e2346471b9543089632dc0b38fb3169e1f1c9d1444b808e28ec5014077850e) (q (ReplayFast.packedGroup 6 0x7245d040e7839a046a071c60311b5013e733886f253e21dc41c85f9006a21c44a2943910ea22bc44b84730156019c19a80a3041e013c30785cf0c22184c0bc807100e6038407280e701c60bbc03f82871c56433c1f590b11cbe05bc196835d05f20bec397838301f64fa49888389213105e6004804d05f60bf41968383050a4fa48a782af2109013e23983350146083c733886f253e21dc41c85f9006a21c44a2943911ae225c055865b00ce088c31982970d461a7c1c585d3102a01d40058009009e014417b83dd07064fa417a82fb0d5a1acc35b893b1282242445d94ad02f20abc48a91b1229e4f241c691ab0c4a0a9c645819925ea18244ec937a82f322241ee9085057a0a1c1c38c0702f2216a17ac3dd05ea5284380886b11561d6c4a042f785ee0bf41ef94a10e021adca27433587520ad4156909927d251a47ad80950cda536c53b429788e6028c107829708e617e40338e67044621dc4388839128a18cc34f838b00ea0cd4146914f050e464c0be91b887170384072807f050e24fa19ace6710ee20e443788970bf2205403a8009009e0bdc16588a729410a5e23980a30bf2019c14593e90706399c111886f10ee21c444b8839128a18cc34f82c7111e22344528885057a0394b4380750012528417b420f9ee22e7c30494db244d028e23985f901461f6cab240a384da11cc2fc807f01c2559203fc2ef07ee0a22033c07f22aa478c2fc8067200a00d423980530146428c0729687052e56bc5108831239e0abc15a82b90d36226c8c291cb23ca565497a8609057e1ad417740a3866a44048f1807f22aa185c80284730bf22a648e5820f0d3618cc43d894b057e21e479c82b7055a028c8f2420fa3c6401419a910100fe455401a8a992396011402980670bf20e2c15f820f055a491c8c2438b80fe019c177837305110cd68f1807f22aa401414cc47300a617e4a8686171cce37dc111886f10e205d444d894528b618cca5a87010d463fe2033d1e300ce11bc8ee4067a3ba038403f915523c6185c2fc8ecf200a00d402980711076252c31a83350e36019c8e3429781ca27d2051d46b230901fe8f180a3059a461415f85f9200a0a1c8e382df05c209ec14c90a300fe0abc40f886f10e221fc4a282970b9a11cc31a871b15250a6605182e1050e471c80282cd230a0a64880838b055a2a648e5438b8146401414391c705c20a648808ad306450a660b9954714f507462fc8f3908c20742051c299050e0c8c8e38b15214601fc8f185f903760f3c1e48b1701464014070838b05dd100e1438326853340148f18e6710ee20e414391c706460e2c14c80e12c86474415385cb089e120a14cc29905dd0e2e8f18e6710e225142fc869b2d12477214cc3a923c6399c43992e310de21fc58a90a300fe00ec1368ecf07860f441758b1717423a948c2867323ca190c2018a87053223544c6869d03361d541c5943f13252c5e15c82af23ca4fa48c24b15962a0a1c1914a7b94f6399a58ac28723c640141938a9983da2a647334ad383da3ce454cc877107202e4070831908e6471c241ca9900e90da61b4848280ff020403f91d50dba4612555d2c70f46505254cc17d23b92a4e07289cc95030b8ca344a7ba586046a53bc2ad056a0adc8d590c728d6495a537c7fb0d55299e39d84ed1acd29860168281061507de0fb92a6947b1f245494a0795b6133c68349ed84fe0b724e8c27d05dd27168a582b122dd268617782d3051106a672592ea817707e40d480ba92f7371c4244963a6f60a224a6ca671fd524864908328928f07d418c81f88faf1f3c3eb87a8809704e4025493f95722f3c86c48ebaa961c22424c1fb0d962e822c4c8490b11239e643884ba68e288a40bc23d0a821bfc1ac95528b1310dc2c488170975212621b87cb0fb22b4a277c4ef2cb921063258a06873b4b240b342ab8a420e74155865115892036a2b8f648533190c14c4785a0c60ac4838476b98063c42122c2451a0a08f45b94245848a26820b8c60302e11816301860524051afeae582ed16be093c1a986bf12f6329235fd5cb05da2d7c1a98cc1196a328a327cc63164518e63f5878482ab064c12981548be312d425d82251bc915a601a8e9c8abb397c74d82848a6b34ac56f84c91a4514ae420832889c704bca2994b4893300cc4254113843e044a215c693121d105e1948ceb0616105c9a38e628763488415a8a7486fb56548164333947a0ad453b41df897a30620bfc4210095059e1bd806682833dc43949646817701a47084067804202ec18c8b11037a040403382e1061e50542ae806906e604ac09f89a71bd60504281858b090232fc7cc414182560c64034813f134e37ac170830f282a3d6c1438b1101c214540a081671e0e376449f416789fa14c42ec8dc6828304ac18c8069027e269c6f5814109020bb41bb414185da283403486090ce2192c7368a9880cf02ec010814106321d9c17081bd00d20c3c095813f134e37ac03385030d7e1204ae9852a80cf04ac18c8069027e269c6f582e1061e1d9c5fd81bd05da019c306849900d206444228f1880cf0c643d6812b00d204fc4d38deb05c20c3c3b38bfb050e06f4ae582ed01c213f403388370ad6113c50b85690bf2193c350964a828302ec010831900d20bb4095813f134e37ac0a0850309020dda0a0c12b063201a409f89a71bd6) (ReplayFast.packedGroup 6 0x14440928a8f0ab31e2c36445118432170c75744f38d4e156201ec1e5064a00f4334866b0a221a9c17584f30ab333a4144451185da005c4e086e9137d13ce59881370dee0c9c1958511079639d201ed3c5186e13cc61b82ed15be196c17182eb18ee33c406082410ab216546948a711182222c4598583007915661768b0b1ded00f60dd94090ab2334c494803d15f9160e63b828b26363f2c69145598ee65024669828d28ee160c8c644f385da429c6d58b0b05c64c6c2ca8864864b12040bcc17905c61a9c23f84f3051105e61928503283a19a417680170cd6081c27e850703ca1fecae58287061e0c644d481790fae1ea45368c5b08721d9417193e9021e371c77743258ab20bb4192891106ca19a400b866b040e1bdcae586a7050e36d423f86c304e639d41948635151d1566176832512220d9433480170cd6081c37b95cb0ff614343d1878f0d4e13dc23f83290d8a18d42ac4325ab96195c33586a7122219a41768017040e1fec33685ef064a10f423f43259222005c10395cb0c6a17bc37b869912060c943c88f1e8d3317bc3b18f1e8cdb1fec25584eb0c69195e37b95cb0a1a1e8c192878f122219a417680170cd6081c3fd86a709ee2fc423f86c5024a18d608780848c6303946f646278bea5422279cce91cbd08863fd82ed002e4dec0328e710d162fc41718a1883cb0bb405c859703ca088410c8ea912a1086e226847e83cb1a9c17680b90b2e079436a8ea90dee144a0f2c48105da02e42cb87fb144a047402380892a76079450d8627043613cc09893590f421432313c5970cd619a41768017121e3acc3898a8f09fa2a0a279c2ed008e079450d80b90b2e189c7198a8283cb0bb405c811d2a7619a433585972a961fec10a81e503d205e42f0936309e61eca313c2ed0172005c5fa8a9a82f30bb400b8ccf02f1183e2fd88a1241d10ce96c8a3f2865054e950929f00aa12940a98432838f2ecc0e38c868bb30ab48df4349a6f60d222dccd4323210d1e0b0834687570eac58c45b18a0e1b3227fc4ff029731cc0a544ff84321f3c333808509fe089c3ee84fd0a62176227fc4ff0e81118e231841889ff021411387cf04321f7427f85050a0e14c42e1814b0de204dca6d844f2679166ea928fa08a7f35e48fb91f10eee47d229ecda32a6514b66b784ed8e96358a241caf715e216e457742db896a0b6c25b4401859a0a221a6c21d04422a4213cc7ff080107f621a81bd0137026c17d839d0fae07f428a8069086a0bb4633950b141a3c2433895a7133a120c3ff864b27ee4e640b3961708fe113c9bd844d16222ee41a6801d10be0c2c13c409b85f60e744d7851500d210d4176843113c2319c41795a70902108478584ed134e14cc04d8d66873b10d417687910f360e745ab92c905c2319c23f8a0d177614b438b8f3c8a5b319c1ce8b5705da2834241896308fd0e761ce843589020bb421a8a0d0c1219c42f5848308424c743cd852d06320a2434c8d4708fd14b621a848107aa550c176860908424c74227852d07ce189c0a7877301c2548429e8fa52c5e378a29ec14f0bf2206cab288751bde3c346de452d886a38fc24083d52a860bec210931d05da0e2c9cc8a0d0a5a1c5c0b38e1c8a5b550c1768a0d154510d617d853d01da14fc17d87d701d626bc03482ed0f8e0b84a35859b141a10d4240847f08420a9c81c852c886b01a42d8848f051e3ccc1958045086a4e6a2d8d37b08fd166e29f828884f316c413c453f85f61f5c0b3453d80d20bb46338f0883fb39040fe452d82123a8c530834109b90eb66ea83ac8a33572c17688f12bea0d644fe450f850a006c4ae448385da14b217dc4810842182428c847f00ca165c2c887a30f32120c200868d00d20bb4506838b2b4e39b417d8bb90a1d146624182888a1f217c4fe44f79e1e089c5a0440184aa1002241c7a30b2e059c110836505da4b2424095430c12140c313832888c3118415c82b720ed11868b482b521050ece01d82af1d090e2e3258976871308cc11b8b1a870f480435091fe866b343c8c442fd8642141c19142fb835e4d1a17cc0ab0cba1fb434083b30eaa0be43908a2a85f31d543f694d712ae25fc352872b0f0108c640382ed002e0bec118866b0f3e19a464c4231900e20cc17d8667042608c498485730cb60bf42c284f7070e0cd417c42fd900e4c2441986670426086417e874705da02e438d82310ae61a6c2c283870c120cd42878b0b14460c6485c90bd2166146431843878e8e30347208e632a7e196c54b8c971e820e1c7948424870f32fc17c42fd9cc654fc17680170c0e05bc4cf873d17250bee17d88070cce0864176801705fa19ac334878f0d4e2d0217ec8071066161498482fd0cce08c42b9865b05f3288c17c42fd85f60bf419a8e63100e199c10c821705da005c33a816f0c9615f465f84251552203a19ac609197d0bf617d88070cce086417680170cd619a43c78eb302490bee4038667046220ccabc93090ae60bb432d89110b0a2c8457d82fb05fa2a242a4853f1756344a17ec2fd0a9214fc6af42fd85fa0cd43a58b8917310cd65a8853d16b10bf65c1853d17190bee32b89c30a82349217ccd2f1a4e1d2c67842f791fe166c05c42f58a12209428642979b2620ba107c64b104a109433a801311f214320bcc16f0f5219d20b7c6491509046e15385ca81f7)))) (q (q (ReplayFast.packedGroup 6 0x1ad40e681c921b91ad685d81cb24791ace35892e08d5b07ec9b48ba08d4711cc34ec467218518c6239863083d728ec50181ea8d33419c891863121c91056ae08473082919b61768ac88cb3119c4c14657856e3082295c52b19b1077605781dd02ae280a31ac7b11f5d189e17682fb0ce5054e02a8152893b59241768eee8127024c4fb849c800b001413344d7811a135a307c03f0db253bc58088768b6721d44aa8877007e1abc38185b289e71e84279434d843e0d3217dc79f05f5160e27f8854803f007c2c1436d89fe0db22acc7fd0ab1037e06b966280bb017406f45f7a48e06d617681b48be3004c6d7458d93623b72130c2610f990f8e1f18ed08b1709244ea458380223daa2b4c5f51e25159e5448afe8abb33e485345598ec65842297c75315c514ae66a84c519ad145e1198235046e2ac2288c511240e116c80a451188b211cc80544ed876e375a0dac64d0ce6542c0da81bd09da0a2417095a5132a006ca5f828489ef3da47af90ab0392443a276c4ed29fa059a279d4fd144e1b041688f5a89db181cad34135826a0ba41758373097d0f1e69785751a4d04d6174940f186e2b7c1d483c719a60b7c1758c771a56134409a8d292d06349a25fd3231989120e304838b1cd911f647984cb0f8911b662984be885710ac6a244458a6214bc3108448885723346c384cb1b05105e3049556882b3f6c2328fd086eb1a845bd42c181ca4352139c47108de4052110c8010e4907fe4038724836f0f2466941a3a66625b432c40a388da17dc1104021804206da027d20f13b100867ef8273228e068c010838b226900868a280211e7221dc42180a303fe41ca010d145004209cc8a380a320e6068c15782b521fa449c32682cd2a72013a0a9c081006203940a9934a84e7451413982c1222909ce8a283510d4209ca192c47301e1028e8a2832501461a8430491468147011c0d186a10146451a192d14504e60b06143802084e744f48a281a3222a064c3a3873102fa2e5a110cf47000e145a0d1c1a3036f45147ef8dc1225d068e1109073036e43f40d191470d360b8c0df91350c821992110c1b721fa0bb4107c047248d06de0d191470c863f7c34d82b116f5068e7ef914500420b8c8a28fdf08e61aa435382870bf2068c89886251cbe399c43b88d71fbe0c9c51f8609130644ba0d1d1451fbe11cc0db90730d36548c4a1929f2b22128c25281a2836f45147ef869b0042039460291310c4a06da103c17d0ad106de8a281b708e63f7a0dbc1b7013a0abc15a90fd224e0b348a289051fbe0a9c6dc804e836f17e472c881f10ee210c46b8915225e06dc89a81ff91ca03947ef41b78c120974325838b0cea1a9c487822081e317e435092ad0cc9028e36a811d0ce628343388435122217ac03fd54b1e35008601a847321e2185c2fc8053004241cc0728a212b5e01c434d82b51062226c13b82bf0145008687886170042451c7a58f7a804343c46e0912f008e00d423986170bf2014c304811d13ba44d487e8407010e0164898807f055a008415f887b03fe1a6c07895b10e1101fe239803500a656bcad180e110de02e495093b71956128c7774021851204743048e59224e329c0108a25017201fc044810d0afa1d5c09241a3aa2244d20d0c0e508e2206209fc13f06f60dcc1b282ed06f20d4401e82e3050e083c0d08593197e0bb434d8b0b1e6a536c83c8b87218506861768351041e15cc0db858d10ca4c6c45888210342068c5858f4e836f15cc32d82ed10ca4c6c10381e703420ea40db420f8ae64b1ca3580b90b260684103cb3b1d1906860f38dd90342312a09fc6a705c61824212801500260044280850309ea0dec1b9836505da0de41a88573007a196c00b86751cc6083ca3486490d5204fc2248f252546105410f8217082e325c33383a92cb6081c7cc8b0709061334a4942079f3206de1228c65099a35bc2768d04827f1824731850109ea083ca9f84b5027e29ac38c8ead10c904fe10c8667192100f617680170ff619a43358325007a209421280110d4e0bac09f84f50f1e16442cb858b040e13dc995837904b64cf4042870f0be2219209fc3250cd600f421282e30d4e005400888250ff604fc144826d19d2053c50c89ff0f1614aa09fc287064a19ac01e842500261a9c00a81e5104a49e43fd877305da1bdc1bc836506f614ac3c8830d07aa5074432813f036e0bd40428f7720762c2c86a90d9213a1ac431341b78cd619a43fd82ed002e37745a086931e4a2e2c307849e827f19ac99e82f50d2613ac5c5412b95ea2ad456d818515d900f601e87a3036e162c2cb85910f1e1e7c192866b0cd21fec17680170d4e0bac5f88273065602b419184f9025604fc12d84f7267a021423e8a951e322192139c2eb0d4e0b8c01e87a30f1e1e7c19281e50cd619a43fd82ed002e09cc1ba8921168109ce2cb830f197e2d145858c871e9d00f60f2803d07aa585a01ed41d05da0c9437b86a70cd600f410f8865254620442b382f4807b0794192803d02960dec1bc828705d60b8c65f86f70d4e0bb45858865263609cc518933d190e144c18c90b484e70bb400b842a807b00f427986a7088a0b0413985110f221562288cd1d02490b063fd84f30d4e0b8c3e8828905821572222c3250ff619a4335803d09e60bb400b85110fa21f746ee84448a231fec35382ed04e6) (ReplayFast.packedGroup 6 0xbc6fc451f805e306a27fc02f18dd13ce017873c891b00bc24644dd805e1b1a255c02f14d5129e0178a02800300bc0004125805e049224bc02f0abd122e0178520885f00bc28f441d805e13721f8c02f09550fa601784a687cf00bc24543e5805e10ba085c02f02150cde0178336845f00bc1174229805e08a2192c19d12010a46a2e84e92c69020e5de8082823f08f408f40839742020c148430b923a224a16dc23329450ace68b905084572ad45ba94731cc1089e1f8891f1ad5086611b95cb1699082626784c115d5059e3fc86e9005e1c2c0b3874483d7150c59d41e5834e03ca08bc0f50392045a0eac2bb2631065672f92cf26f5054e2278a0480ff51e40df82da806f448c7e7807f224a00dc8338095864a4fe4979403782a6446c01b9117012a063e023968c82a701fc89286a11f9e00dc88b80950c822dec33282b120ce083c87a409582a6025407580ed1f9e00d422780e100fe449489186a11b3a30148729119031e0ac487a808d0dba0b3414381950546397c35c937a831f01fc89285ff01c22c3452282872205054e03f91250bfe3f3c01a906705720b84771881f037e2e7488d40959f9e572c17680e100fe449488f847122461a845b38a45220601fc89285f3050e35fc872407f9f9e01a404a906702a6182408e80470daa17dc87a818f22420754881807f05da1aa435380b911fe02dc4198f33093a00f41718e630d220acc553828d19ba0b5a03fc047023a18240348a0d2c4219cc488868d00fe244408e828f04f214620eac09520ce054c08e80690c12011c36a818f224217dc87a81d52a165884339816f122240e40f285af223d07966258ce1051a0a1c64182e111d50756017809520ce054c08e80690c12011c36a818f0bee43d4891847305da1aa435380b911fe02dc7998833034e127401e828705c6398c33a8e730d222a9c7a0855f089a0a3466f8527141d063e017847f03d6189c05c954b0b2e54fc3398e631e321aa40b787571775054e88b8037806e448a04ac09d1dc60254010912308e6063c30481d52236054c88c95a71ec2448c2398031013a1a6c35486a70afa1a649bd82cd0c4a0a1c0ebc4331cbd0756779838a812b03948918473031e18242fc8031013a3b8c04a9119145a054c34d838b223502560179123012a4394510869b0cde1074279879504122a5a04ac64d00d256943128995012a17bc5b28e22831f448c6e09116806f3f3c2e088d910f200dc40d418d805e059a0a7c14f056a0ae4922414fa1c60adc85e40e980d6216442380e928b103de2bc8753033a08dc46488c310c222fc4b281d503ae4ee42ad863901ee197424b414b85e2571a043cb7116ea2c2455a81db16f1021631a878080cf0f8449e405b92e63e9a02cc72b004100be3cc802f0296079428382270f9e08643ee850109f6170c2988085031e0dec99e402f87ca0fa4017805b00ce01647d582b9056238b4a798eb080cf37bc02c8fab1f4a3ce44388945029e185c7bd405b80ce00bc02d8de3006a01647d0859b031a021c133418d87ca0fa415c82b11c4e53cc755408790e64b8c033808724ee3e52043c14b0a0613d4728853d0109016e017805b010e36b402c8de900760f941f4865b0d420ae436f818d1dda373a043c14f0c2e021423a822a80b7053c30b806700b6021c042822b8e52088a043c4ff03ca052c36a814f1b6237a436c8871128a1a842f2405b88de021202cc1e52cf2052a017c7cd0f8a052c024801303ca089c3f087cf04321f74355802f0f7a1ea43a0402f805e052c02380490d36016c3e787e10d5653f4115857d00b1016e0a78df51ca236c4318802080b3019c0a58047005e053c02c805b01ea09a44388879128a021c30b85e508e637bc6e78dbb0d62101c3228868810f052c023814f1c4e378c7ac8eab00a60abc3c140678bf239e202dc14f1c0236f4764863100cd01660a58047002a00440f2814f07ca0f9c9d8830b010e0c342f0805b0eb6112402980591eb2074479b4059829e1e0c07b8ea11e763af402c47cd8f8a196c6d14741a8ba02140c7874126791f163d487c48a7b16cc7b7408782960124023802f029e36b47168e271bea384c6fe8e190bea14f432286af010d1f160a5804703ca08647c58cc48f57180c307405b8296016c6e9453d81ea03dc70093b11c3107e628181f88767262459a8b8083cb13fc227814f03ca14f407095210766053c30b85f9103655944388e9f1bd10ece7d095071bc507961d981e52a6619cc37b843483cb0ecc0a5811d09fe053c1f283e70d360bb40f28a250172552ca9f807903760c2c3d58e511eb23b2401f80f5080e41040298de28f5713fc227814f0bf217944a588792a42206a1d9c44f029e1eac96483b32a661a6c7138035170d1eceae5880a87674b24a9987ab01ca00c40a78053089e01c441a883f259214f434d83b28f6300f420b43b3a9fa0394018814f1b3a0ecc75547aba59214f46d692c91bc6113ca7e8dbb2a661a6c3d5894b10f217e4157881e8f57053c2fc85e48a2f145c55f8aac8f531f3c10c86668f333d4c0a7479181ea045a3adc2b51b8a3c12398c7f51c291cbe39595888e430adc15690fa8caf195ca6f470f9bba339a35ac6b5224a41c40e791408e0711d44ed46cda70645a2364c3df0e021eaa362c7771ae5021e2038087262d1ade29c964c8d6b)) (q (ReplayFast.packedGroup 6 0x3afa0e8c4a503a2441226ccfcd222203942529105012a444c30482890bf2138c60291070b3a136487982e30d4e1aa475b93e889c71a6c26cc5f9094a441404a91130c121674ad390f2894b3f3420984a4845f1e5411744bdab0e275a0e8d1131f9a4444350809520ca011c0e8910705122d5c0328411221219041ba8b7b21e60adc92384011caa440c1068e5e83a3074460282b101c2491c87944a5894a119c88244a5a9b64412250d529094a23a446f444d88e61e021bac64505620dd2208c047011e0194312825d1dea02dc2af81a701da22a41708a3886af0d0472f82e105c628347ab8672854303942ff881f103221dc00395268367020c0d988450bde0a849fb434980361a0a11dc24104762c6a1a3d2d9089a18841a442f985da005c37386f9133d0b961a88746830f1a9c0c341e383c602c40578157094d0b261408346841b14840ae8e1a81770924a0380691c3602ec0fd41d386a21bdc0e941519cd23b5c0f540dd83360a3440940298ee61a6c3398b1f0cba00e45a68f11118622141de8151156a02e404380a109920af485d8b6d05de0a2c1eb80dd0d2e22c46408d1128fa0c1401487471015054658f865d007208645a683bd02a24f943dd8bff1e22230c4b287870d9e232449a820d16e64de4394842916ed083658f865d007208645a683bd02a24f943a58b710fd63c444618965299e2d0c3a687730d3619cc2c28257247a4eb42e182e1037e200c71a88b1101648620a8c5730af6509c5b941458b0a50720a1d2cb151904be01e8dff01d300f4537409f85da0bac56d403981d22f3430784110fe2027c01c8be5047a06141fa8bd7118a242425094ac81d32e8410682e506e6104401c8be50dfe1fb4272932305be0f0c5d78bc10d02030414682c9112a0f441f087970eaa2fba04fc411013e2f340978bb501d22fac16f816b175e2f045d082f917de0ba4a398508825f10441ab860e81d31f7c04fc41106b2183a01cc15117ae00e45f484cd09b20bb45604039825e0bb4560815117ae104425e8bcd2b962c241ac87f1047a0fd4464854901d2231442b9619007251640a2814313d22e8404f9040825f12f45e684112b962c241ac87f1047a0fd4462897102a22f5c2a4812f176a1c5c4f38beb099e3eb45608ccb0d9e095c069818d1bd64b6474c88f5021200b402393c4897b05445eb930917d2132c172c2eb17d504be0a8860f17ae10441ab812f17d61524380862f0e7225e44658451179a12f4106c2e9158104be208814707be0bb4560812f0476138c42982f1111608343da87f10fca2f345f782e5175e2e8406082c90fb60a2c146819927222f02106c41105da2b042a48f630fbd05460a88ac1041a2fa4263966717c50836488820c82a30bb40a887cb086226b4a0b820d97de08345d0415188220bb45f587ed2b962c249d189ad08620ba45e680a902a1183eae58b088b9f140465f441197da0dec5c98bec84b31974676420d841a2fac176957904b21714a0e88071582145c5e682150ae6161454683db0fd60ee45f388c10ea6173c3c686790821173e37d85bb8a62111e27a8480841b16245f18447179a572c1068b08888f16245f1864709922b02106c65d047a0ee42648ac1284e15cc2c2874b17cd054611e83591a1a232449a8be9088e151c26285bb142605445eb8be317ca10dc27488fc810b1f9c1068971010a1ccc4c387bf178508363f38959130a0832284cac109cb13445f444d39a4e22d45eb449b8bea183a07ec729007e1b6477388750b9e255407e40058c061abc269855312c225a447d8879000a1392234c2ed002e2a821f8d2d70935041e28483f1020d117e22f846b08d2416a22fd25308ea40ca22ec45d2196117c7e14847821a14a4285483f8636143241acfc5056e3ee2418d33d2bf65254599482fa42a2f145bd482b82ea29fa40dc8750ba24b6a40ac035272910be19383c9085d204626683c6868b2b047978af084a70d14114415b84a6056a407cd9f1a7520360de83a488db11b461c42cf859e0a8a2afc0eb0abd174e1768017133d0b4615f85d3134502ae16895d280cf02ac03346c981561b222f6c0ab0bd91f86055943c8fbb02aca6b4211815608423edc0ab10551e5e05589408f1b02ac49c46f58f2e1e3411746e58dca1bd44d847d7941229723e7d4db15991f367788c2d00ae0d647188ab484371bc410d470788fe0c2a10dc80105da005c38386d5144a24dcb3688ff15423ccc10d47c5821a0f5a383ce410d4e0bb409287070e1602e4aa587c51e6602dc0228ccc8f8b02e424094b710c9072e6228acf00d62c9a064c1cb136a03223d8c7b107151ef60ba80e68b67180c2d94435886a1b523d4c0d30abe50c219fc345067e0a22311c62312f90b9e3bb82e68f3333e480447118e2204923c0c4a50f011e0e1248e1113c60ca4084802c8f03564402a889c85ab0b54177475b9a3613dc5d04757a5c63d223a2c2b90f091d0640d8e7e8d2b0bbc34a89ec83bb30cc58d8c31097a303a017c02f03b91cf60178ea28dbf00bca7542f7805e0bda155c02f05551b1e0178c6c8d3300bc752466f805e2032080c02f020118e601789168c6b00bc69c4627805e2e422f0c02f1dfd166e0178bd08b1700bc50d4579805e3552084c02f0211157e017858a821b00bc086455b805e393a2a1c02f151d14f60178cea8a43) (q (ReplayFast.packedGroup 6 0x26c339950b0c1256c43d085430382283438c847f0a6a0f441774535a5fa51f2254c67301361bdc7aa44358ce6026c2aa41c18e8e1c2c1b9855b08fd05b610494c71989026e304838b2b620a3ca0a82e105d2572c7c29417048a1d541ba809b2bea23c424e83db086a00c40e8933502da05d480690130b5e35446b58c830952343414688c919c20844a0481c1007110d634685348137141c04d84350379026e304809b10491d56a0a87458dee0632384c08d2bd5177641a82b9056a409a2c0c023011a1c22097c2ed002e04ba2b0c75710e512fe28184be881f0dd420741dfa51e4e9424f418b959e2c9c6228c6903be31aa0c4c189031608a204bc9f7005a025c951451f8c161b042e940dd911622cc06e410b80623ae4526406183e207a40f681030ac2147c023818f257a532c29080eb0bba143425580610216386a2b0c1f128560ba4662451fab9607c40f481e103da15842c088470a3d15860f881ed1cf6158437885128ac350ac5988df3084707ac018410385da4b1ca0e818f011e219c08e8561197e365c175874503260a2421182e30eaa4cf441881031cbd1d566cb842327c600c23a2c31b0ac30bb4963818f011e219c289411d811e249c08e874505da00f400b8e630ac11d1632586710bba542c08e8927011e1582310c64b0c4219d2231c9c708c6083c3994463a02e271c15b90070e8a3f3401f938b10ee235c046803101d603b41708cad069a118c2ef9009008e28e41444745938e405c15b84b3200d1cce6399008812f025c114405ba866016c39d4535ab960bb447889fd06b20ba4afa42098a6a08246a984c315e51c466628a4710c91c065088c4c8dff3e1424046db8fe21fb461846d9ac8e0ab415a9094867716bc6e440e39aee491c41b4051a17217d485286cf143a0c8c1788fb902fa11d40718035044653046fb887710ea21c4456861300a220e4457894500ea0d7cb448241067653549d246d59d1e1abe15b8e92893705d423a849a8cd711d436d422f8f1608ba334c507006d15b60fd93690071156e7b38f2a897f12fc00b84810c12105c73184fd136619cca0e813d142e0bac34d86752b52156c2278287063215b4041830f255d156e71984bf863a06321abc35706ea156c3d1879f265619a43a384bf166119a62818cbe897f0bac25f455b8f4601a43c7855b0cd619a4388455b86ea15563d1879f1eaa164466243758f3e1d1c1ba44119cda0c2a1bac3570f4609e43cf855b0f660c8c1a1828886af0dd43cf874700620d5cae5859116750dd63cf803d0f460bec7aa43578b22113c1ab93c509ea0e2c1448e770a210d5e227830986161a2c074406fab962d72018d011242600c490a86a1192a01bc7a99159012a42a4184920b0c820dd45bd918b056e023416691ef05460e3c08d92052a524a6c7a643098dba15544e78a8a80df00c490a806f241612042aa8095215101be01892150c82104424086a1105e0dd40239247231500c67a9915906ae42a4072803108fe01bc687918a80df18940378a970c9a019416689951cbe0c241a3931b0ce100c61ab90a901ca00c464a8f5322b217e4357918b0dba10040da920b159211346f09205120a317a357c59d21510d5e64a8f5322b2238c8c585f906ae1b5435791ef055a2a2a357cf5322b201bc2fc83570daa47ec01a88e3231609742e088cf11b2234494f92a110762514a1c92050b9659f42518cab2416192c25786751bba150a1abc8e323161044240816308fe289405c804703761abc15691ef0a4207b41ab81d11d124712357ceef1df638ea2aac06f031e4af4208d213202211fc240828905c2019472f86af242a025485480ed01d6104490583752316023403b82a30aaa0d1a357c481242603840da918b0d06343c8544683a82a1bdc21a4679890214042df4087810e2c7a323c247026253122b2c7f910d9127e3f887eb1b410aa63a28785055e43ea13ac49f04ea15941548f5c8c8b38440fa459f8c8a348c5ae80391a4e33c456f8d251a5e030c2cf46458256130c6a6463180ae30b452587cd18c1162e1c59621096902d605781570219022607580890169148629081e90b1518be7ee81cd20ad188601e86708c1f00fc15b8da48aa72bb469284cd1ab512ae0c6828885330bb495e85dd0baa011c47f954b031e11244fb857c81930ae406440f1a5e64fe4078424d85720a820b1c60f007a11fc63384810c1e50742e282170d4e201c25582e3082e15f42fb828908fe058c9848c670902183ca0e85c5042e1a9c40384ab05c6105c2be85f72b5218843e8824d0172084c281869b089e325c93c8f41010600dc280862f06520bc42a9916b20520a64921455381fa154c812462fa472458c91a90b50c624082307c62f0c1e4bd476f85bc8c5f19cc3fe879f0b79183e0b18f548bef4dec29381948b8719cc77087a31ea915b68b2923b216e408ca17803b1b3910d617684350ce5154e0ba87aa8a135514958870889c7226c44b954f28b50e3664f87c28337066c10888b9071913664008df0894b24bc45b44a1a9de21dc0048998867f0cfc5be41d189b24194252910503a2182408e9109008e17dc8798fcd22221284883910d05120974032862502de138c28084fb221e15b488585af0aa6358ca0e84e5922219ca271c4a5220a136483281d10daa3f34888910d006a17e422780210e52) (ReplayFast.packedGroup 6 0xa663b18b1f04062d340398b7502a200e47a188c51212024c5bb86f7139202a4a228431160a123c2498b6f084e32cc28e84db0a1908ae218965f086e1f646d9868f12323cc2101c07305d208aa0a8c6f70b2a27241ea80a9019609240699305160a02c405781a70f05032e03988f0812705440658093168505463748151031a1d1a0a8c09316861d9401c87f900e62dd455a86e902a2058c2ac87a5124a2dc42b98b4d163e06743fa8bf882a301cc73240cb8eca0f3437482af1469024e049859713e20abc6d440938dd20abc2b28b710eba024c7c9803900e62dd41e88b1f169a080c42e8b2d11e20a2c75a82870e8d024e3fc81630dd216444f887a480e70bac5a6807316e61fdc049835105962ddc4058299021e1c8c0a894372a623d14a198b6d16e22d0c596826d0eba032a14cc093059601cc1768299007a1fec97687cc85332c7c5bc809305320b2c405835102f201cc5b98b4d05da2ad44e484c707722db49b08c5d1dae15cca4681ad14521f5423b813d199a10e437c804e85970d445c9409380e62dcc1768ab5098e2db434580e913920a640398b73169a0b2c50f857305da2ad42638b6d291a221c24081ad241e504c0088421083e59445528f791b3212440498e44859701cc5b9829905da0b2c0878e2f13a610dc008847685972724550880105321aac157c01109010a660398b7305da2ad42668b5c84df0ee458f407380e62db4ab1816305da2ad40398b6d05c62cb4060956300222c7c98d8b4d05322ddc3f88b5d04de0abc05c942d15563762157c3b107521a8c9e1426f80e62db4ab18011163e196c1768ab5169a090404e80a1076200e41d4942d0b2a3b342b98b790e962dc2039c2ed156a130c1768ab5169a090414c8b77055e05e41a895511182222c00880c309461fc434d8b1f05c64f9c596826f007202e4470828b1b161d9c0508f8700a627e42f2894910720c6493c8072855f0abc2408b5c855f0bb42618ab485330abc4e482cb05c60a62165c8071be10abe4e4816309b10a661768ab516ba0a642618b6d0436004498d8b1f161e0abc34e8fc285330bb455a8b5d09862db410d801108ca11cc98d8b1f1f760abc5874283876e028415e41c182ea07420ccc65d163d05e65c981790332572c0e0847f03d509be55a8b2d0f6e2db20e0c0312b960bac0bc8b9308fe40ec9f141b1a5da24720ccc2ed100e3b94abc8011100e0bac171869b04de2e4c0e081b10506202c355965127ce06644db8d8f04261712141c1c103620b8c0088d110333201c35586872a720be40cc832683830044ab182eb05c61a6c5c98b1f189e311c3808c2b181608ec06183592aa21a14460888b1ea60b2a0d8c80705d62e4c0088d1b0ece202c0d880ab0d5506c654e82ff0a0e0c820ccc503283905e6b20817905c60a2472f82eb05da2e4c0088199061607ac14c85cb006254c477893e3032213348c78aca83330044b288d9705c60a2472f869b04de107c21085ab0332102c14186e7060616c4193419983321fec3e581790022594417182891cbe189403282eb05da1a6c5c9819526f6015c3e683470a5213ec27e95872a6200c4a4f832b0c7625bc3e28665157106660bc82e30512397c312806500224bb4355872506160654343816528ce12f20bcc01105c60a24ab1941d09ea06520a0c82d1a2205cc154401180222e4c1bd801081372e1c83b401183820d4404d82e305d6066417680110d3609bc35486a70c1205e421087b12b5219d4a9f84bf0362058c32484970df60504367837906ca0c441228579255e1fa42d18eef00ae30b43488e072aa62304717888b1aa22ce467041418cea125c32481631cc654fcad483650af21b0c6c087e9087e1434777805717520bdc2cc8dc71eda168c0a041c181360b8c0cc80110d521a9c30481c10a0e05e473181b106420a240328a3f0509070604d82e303320044354860902f219d424b81b10512397c1a18322836311fc0084199840a00440b1842101360bb40e08e632a7e1824175869b04de05b465381250c42066438c95cb06ca043c01887cd08123c620ccc01102c6026c17681c12a7e182433a95a905c60bac34d826f194e049431083a90fd21c5c7778057149606c4ae5869107c230b402b880b048a0fbc01888c51192230471788a5111635445788b73195e322459c8147296a338410882f103320f620d8c1c10022058c04d82eb05da54fc30486210d3609bc3f48057149630b47778ca7024a1c5c2108e632b520b8c1d4865b06a212fc18d83ef08fe2324361843f1b0224d40d8850d0ae6166497d82452cb60bd4717852c85eb30b434893790aae18c20e0c03d013505b61768609194e049435382eb05c600f430495a908fe182433a8621194e397c2fb80650686102c9518a25043e085c6c78e110c8a1404201401182da026c34d826f0c1220940c9842500221aa435382ed05d60b8c07487b1051254fc731848d050a28fc219811b0b1a1c449db941d0b0a167a0b6c609257a209404d816d038204fc17a897b283a30dc19d8d2885eb15b4238897a8383182421280131502026a0b6c609194e026c092803d0636398ca9f8621040a0d9409f871905ea149c523813f283a0c2a04dc609013656c41c5843502da058c04d80170c120e2c50684a9038114d60b18a0d0c120e2c00b84a98fd22dfa0e0c4a91f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40088f3509020a1c16b869b01360714704866c838b1b643ba81c51bbd0bee1b28e7485f32c2c04dc09b21710bde01e82d685b743545c3907c85af0bdc16d848105ae182400b84e50dfe2dfc506950b2c4205bc2c58f6707fe0e041b5857885ef0b6c24082d70a69067621b819c85eb1ca433542db89ca331416bc09309ca06343038a7d141a210420842cf909a328a165c24f0aa20eec21542bb866611cc36c42af89a2193a0ccc80503310aae0a08028853317fc0ba84a127150a4e05984ba851b051c3f042758492087c06680cf0c8909be11e8cfd2aa1097e2eb85e70c963482117c7c12ace5334895422b955e23cc26483b2843719542564219906e37346bb420b8572082a101c2a3176e397a0fec5ff2c1107d65248a42836f376c04141ad8dee19ca0d4c49d073626b2049d4150dee06a4a0a82fb012614520d4d415015208bc0fe41a58a2a0dd451e419f87f20bba0cec4b52c4211da0ccc9c10e9106160ce85ec82b74cb4763815a82cf023433741618bf22ff207bce0501ee325a0aec72902e10546400821b1c0656e209dc53929224db435b4135a93e25ac0184051a17a014485a412b837e434207dc2bb01f504a63948030823f0adc983410b8bea1cba081c2cd0d310406009858081ef011c26b40df8fea127a06dc6e90ac9024604882ce8087010c40a40bf8466086200fc2130699007600e801e817b084c15540bb83d21b1a012c0250be1027e176848281271e841ce406f882606a2033c63904510186080902a80bf1174594404f84be189a015c73d065100062d68061009e0bb4ae5805f0ec6024c03782e9107a00041a993e300ce3272000c04f05da16b42b9806100be024c0008bd705d220f4695806f061616bc39888c5121202a437b848f084e00ac08a850d09b613a4b1c8d24805701842d6804f0b5e0004049806f05da2f5c174883d1a561cc4462885700560b6c69294371939024e2d6804f05da03dc02795cb05da132c5ba805f00c2024c65883532cd2013c17684cb00c2017c0498cb12b962dd42da85af10ae24244b8811f2b960bb45ba847308b651fc9e68d7102ce3572049c4cb0ec60bb404994371ab9024eae582ed09962dd40c28d7100cf02a4242405f8002013c176805f0996496a02fc0011c422f5a000c04f05da019c2d6830b00c216bc2b981ad0dbe000424787d31d8a3b2c6cc84db00be05841bb80bb0996357465881a5121a232c049809f1ae502ee2d6830b009e0004247857300c206b43e98d9905da019c1bb86df00be058476284db1d9616bc64e8d25034a243446580931a5e027e1f980f6812716b41e981d314e220f2033c5ad2be500062d6830b0ae6018402780d3012612bc12481ad000202ec248849305da019c26595ef1c221ea402f8b250cee172c05e8d99092a1dbc1bb827519c632141468b0e80cf15cc2d6830b00c2013c06980930b6a16bc528806681274a8c3e993be80cf0bb46958249035a0004213830b0dbe124c24884af0f52017c2e58d251b3205743a68c9d04ea4f343828c771216019a02fce1b2861013e2d68573198a04bc2d6830b198a005c03085b50b6e16bc2b98093099a34bc2bd8039013e154c02f804f084e0bac1a88cf107ea231448493cd193a0d9c01484ef06e234b2027c05f0616005c66281ad0d1651e425d871101be31dc05f821701b6384451981f5013a063c61b804f0cb604d46788afd036d013e6cb945f050e30ec027405f8616005c662809f035a1a2c094810b00be300425d82171466040c0fa410b8616005c662809f02f204a4345812b0976037c11280db134a30dc03f8e63021600a2094c68b025204ec6008c1c812701842d68345198a005c1858573013e024c0bc8017013e2b7c6008e7a8257005c600809f835a1a2c0cf84e91d9615ac3e887c709260a4c70884410bf624ac28640938b5a33140498adf06f20dec095409387d6027a030c5ad00c2024c40882ed05ad01860a882e902a20bb403084cb1aca15dc01c82490b5a0c2c0698573107a0b841bb8c8528e2338ca0483cd00ee4d120a8c5ad0ae60542030c5ad0b5e15cc6938577007201840a8c12f19890186528806081ef0ba441e406183a60c2c069806100624a8c25b861d0d1e333c0c640938b5a0f1c265933080c3567c12482ed01de1c9c90880b10bbe17ac1bb8d77016a0182043cd91189d00a60398b7501262de407b8029010e2dcc0398b75098a024c5bc807316ea0664043807316da39940438b7304060a2c07b8b4d04920544069946511862214077809d057a2c7a101c203049208ac0438b7300e62dd4262930516d908ae0398b7501262de40cc809d010e03dc1228b4d16e6024c5bc807316ea08ac5968b1f0772220c7078b4311862594a408b7107922082115c2e1040701cc0438e6481ef021c03982e91cc9021e9db803901ee024c0398673156a080c5ba8b79163e021c05c865d0142161486e420381262de49db8573132201cc0148b7481ef4edc01c809316f24c245a683bb1e2201cc5ba80e1284e03dc2c28b7082a3024c1378b78812701cc5ba809316ba05442679417156905460498b5d00e62dd42658b72812724440398e6501261bdc0398151021e08ac478415181262ddc0a8803916e62c7c1018b4d00e62dd47a188c9126a0edc206936116e215cc14c88d2845708ac2188c672b61) (ReplayFast.packedGroup 6 0x71a191c6f90c1a041622e85d52b960bb403486090c16119c377832b0646041402487e304ae13f41bb883705c20fca233c60b0319117604994668767572c17688f306aa10d42608c410765116eaca811287130694329415787122e82017c045005e055c27f4457997e30da222c79324a1110626f8e6c886b572c176847d068d105e1968e5e881b35a42404231a16a48dc04a9020823f063c2894113809a110408f9241022610d208fd02504623cb408f4231881a40948b38053086a17fc01a804d082e099c43b88390462152c09e92351e5a276c01b42318bfe10348128035082e099c43992e3245a4bbc43b883910de4a848b38053009a48d47968e3d13b6132401b8cab0462467220bc40d204a459c02985ff006a01346d3823104d200dc43b8839246a3cb44ed440d9e5a10d4812804d023e011c20692471b4d103621a9025023e011c02692470bfe409401a826710e64b8c43b883910de047c21a919d2542409414391f3082e48b465592ef0992103403a411fa172047c1504441886a012c920902505c611043208643245a06fc8ce4441809a012c920869b16f6369c10786d4801300242f14417809a063a1b6c175006d013621a841721721a0c20b90b9204a038492080ed01d6110401b84451b4e0db40268f2d29c511162ff8435204a0384796881900aa48a42818507186e509c91a84291a3d11062ff9025006a4e2c43b88391e5a409407080752aca05cc8b3828723e5105e21a809d0022105a21ad0252446119ca6d44318096044a20bd24121721b548128f2d054110360be923487d3012c69e4337a13e0ae48f042a5866e0a921c9d06f0572450a1abc04b1a6d0cde19b83d6865f0ea4041856715ae0cbc60b41b1809606c214bc533052d0cf602592ec852f00c46888b2085270bb400b89b684bf005c55293bf18e908c609e90ea844b11d40ba8bfc82db012c3394097882234a2025c097009611fa059c45708de40f204bc01505da005c04b8231142a1a9c025830b02da089481d80b2844b12ec1128293140102ce04b830b00961a9c25d82ed002e0054059801500620bb400b80970462285477e423180960bb400b825f0615025e118840d012d08c6a0e804b046240ea04bc0150d524c84a0e82ed06ae199c109883301720bac51180970c9219341188b0b006242d46c78b30812f012c3548667042e4c3c00a9321283a0bb410a88330172025c1188030812f0054a0e82ed06ae3b54175804b012e181c1188b0b21aa430486487cf1ee5025e00b89b9012d08d611a82411795075e2978ae882db012c3458297148d030e06080c318f10496ab382630f8200ec861409796620ecc2618aae8097004424080151802012c00a82888097005417186a90d4e049417582ed002e01940eb967d1cbe331c304860702ca25cc19e84f90b7a012c2c18013012e572cb0b825a809732fc19e871705da005c02d968f2a62012c5dc8b0b00a10496171816d002a0a242e58125198d05b6240801505120bb400b816c84e709cc018438b85c6397a092d67d0d16149c2a182e303ae049472f811b072650dc99241d78c4a005435386a905c6075a089c6731222331433989110c120e2c5bf8671242e19242e1858f05dd00f600a832708620b8c35386a907d2105c04980170c12005427d8421007a1ec40898675092e10ce23f85f70511105e2188501283a10cc3d0841705da0054144839d0e2110ce00a83208863005499d867283fb39ec20681fd084b1a6c69b95b914b635f2206c015172507f618586190411034630181fc819f572c65f8cf114a2033c694830b0822034c20692a2819f32fc25c8d2319e2572c014823d05da34ac9d288c1111637ac0688c7711c209b47e5828b044a087c12b88c512e2033c2cd8d250c3233c41768d2b0fea572c0148d2d27c659c440b86a10d9e06342dc40cf997e12e467895cb1bd6033c112861927c6509ca0b84451a5e136c9db858509a510460009360881f0bb47c0440d8dc207aa204d33d0061100e2a28a1e87f30c6c0c643978ee218d41cb832887eb00dc41b81750bb90fce663933d2bf6143a1f0c7f50db630ca1ecc2ed081e19ca1ead5cb16410f4e28187ac879b05d43c843c79a6e147cadc43b19c0e23144b885da873b59f490b811a86eb0dd4a0a411382263c5a1cdc2ed0c56021c2a48352844717e46e8822286e303d4273436b80622d6c448436783a20d8e0ba802886a7572c014434f83f61d6a1a6c17d00510d1eae593e2868b33945204343905a463c0be8d1086774144b1e8fbe866735dca79883686070adc81941e580d2011c0f242fb800e029a17cc721006d0bde63991e685af0d3c97441f78076570a0e2c0310e524062015c363005504fe1e58cf4802b0b5c0088481027e00440e28513063600520e2c319002b071409e82d70022120409f82d70d4e1aa429e82f7038a004417181fb28d607dc00a8cc31c922e6a00ac2f705ae07140fb864905c607eca358821002a3c0c17d83290c0e19d200ac2d70d4e1aa429e836505ee0bb4b469559002a587a0fbc1c503f60d941bd82d70d4e049417c93bf1d8a192c36181f685f30b5c0e281fb024a1aa4419836506f6004424082ed0e4e142c3618710838b0b5c01e8011197e0b5c008848105c60a1c17582ed0d36288c0e2946b1e6a0be20e2c2d705d600442408a2305da)) (q (ReplayFast.packedGroup 6 0x405c906921d006a11320a5d42504d104be1768c4d0d4242b4150901480bf18641ec828918820ba41709427025e052c23f834700be103c15c8d7a825f4e8c3e4942707b20a246f58c4105c204bc0a5d67d088e0652097c0311622572c23f8533052e0f5494589fb132e346a08fd1411fb244fc04a906c820b10040df40fb822601c485b40dd804e34aa062c6830861029e0828fb90076029c06e80fb0bba047c81381130bf203145ce82e3037e407a082c0a701ba0414107411f820a044c05380dd01f6409c3508c4d041e1772082c113014e037407d90270d420bb4626811301f6409c35085dd01d604141438fe109560c7401b803f1e5a2e1a082c0ed011a011cae582ed00d2401c17082e9051232b4a7985df147206bc1cc82c911e61bc413840fb836a10c2053c0a701bb406c91094da814f3fa408980a7204e10c407086831a1e3ee2053cfe91b12190c05381130bf21a84330895310f2080433440a7822617e47f486430d423624330894f128a40a40538f2d1d85029e394902080e3113c07880dd089e00ec04e902701ca01c405340f98e52088a038c0dd204e01c432f88711ccd029e06295af10ee001c42180a680e3027406e902701ca113c01d807500e2014c230828723ea05f411840dd812610c2063c03501ca0bec0d040c58bf23ce440f8fb881870ba4076834708fe3e9c0db83410839030610580f8812f04bc17692c480e700cc112406d956615045704067858a0b1c06080c70c2254ba013c073004e30dc02582e3018601b404b83eb068e03740334073804e030c04b8c370772012cb2882e300da0fac1a380c5022601cc144900716b6399c0df94f310de47acadf929f2a52295a039c0c3186e01cc01340c5804e30dc061806d012e0fac1a381ed018a00fc0e8807386f2019e04b869b00ce01ca062c02705c60f24a79806d012e0fac1a38c3729b603140bc83e8818b536c01381f1285a012c17183c929e607b40f0806d012e0fac1a380c30fd630dc1dc83ef118222cc46289712ca20bb434d836506f20a1c18d874110e2251407d8b870302031408f856e818b2cbc2ba85af1942031469f40fb804e07c4a1682ed012e168402582e3079253cc03683eb068e030c3f58c3707720fbc46288a5118259444e28047031e097c59580fb22f245fc3bb917c81f71a6c2fc86330b8e184c30894a10fba323a013c2ed0172030c0258105050e025c61b83b90d36052c07d80272b96052c082831924f20a1c34d82db00da07aa0a5c2ed16150416036809707d60d1c61b804b05da041405c8d10820b30dc144806d012e0fac1a380272b961024176825b01861fac1dc83ef118a229402582e30ee606fc0a581051a35052e13683d7072a0e3ca9e839d13f601fc1148af906720b3a013c807012e030c1768b0b0072009c1988d2681bb0de4098824702b20a24688948b02f5030e0ab80c3009629bc34d8a5b136d030e0ab81c300960b8cab1806d012e0fac1a383db05da28bc5748c451a962f8463e8d331c0e09040618685118a23244608e81114a222c06e826d0f6e336cb28828905160d941bc8ca916d6051ca5a814b0421070e2ca8d2e82af0c24697410580960bb45ad8709167d03ee2ee8035013503361218235276e33da04bc2eb19e101b6025842480cf34ac0338801036252dc033cd2b077205a49f381eb012d00b6016800f0511018615b82b52189003e58881bd00c2572c1768015001e1d9c03682e905c2063418e831100ce095c47881a907e901b600a800f0ece06f4170818d032206fc18883a30fa60a3a007cb11037a01845d082ed189a0d9400a8351005a572c07082e905c206341bd8157063a0c4408280cd03fa093c350936b0bfe03ec83790ed039e070c007806d182a01ec04f40fb81f64352127d27904c621dc41c963704aa43bc1278fdc84ab07243668fc5049f014c239807083fb005408980370d421b3481384732bf903361768c4d002a06f458880e1019904161768c4d002a06f458880e109e2033612b941700ce0e7c04181130d42467c9e390ba813f0f7c146402d820a06dc1b28b11020a06dcac0862500d2027c04994670bde0b845c982e900ca1204210802d019a102c0ca84fd09ea0d3c6f58518805b01a40168cb306020c8204fc2e117262c4408281b72b0206f417480612b960bb4034811b2cfa0bfc6208191038e07f404f836b1e5a0d1a0fed221068e0eb20dbc2e11cbd041623f8105036e0a1c58881bd00c20bb4070806903fa2d2c12a846d0aa2093c35f84ec84ab1b8424741fd962206f403080e104f24c1403f8255086a07f213cc2ed08da09e42a84105836e0a1c0828b11037a018417680692b0239bc23f846d0aa20aec13cc323077a0edc2158279049d0c8e0708dd714f20ba41a342bb85da15445a58369174a207412782f1059610ac53c876b0a5506de1438105037a2c4403482571db60c8c4dc82bb08fe06da15dc06705fe122a0dbcc4126462c440de806105da03840fe81b7068e0aec20741b7a6460da44018ba50e1a39743a181b70ece0c5c08984050d423132191c257050e4c8c0de84dd1db637ac588806105da038414289fb08fe07f419183b30c461d9a191d3230c3218520fecdd70a22239a082c287020a117458881bd00c20bb40708323036a181c73d83d905d20fcc31b848f03f90fce1a38dd71096) (q (ReplayFast.packedGroup 6 0x16c18d81e4805f003c1248f8b00ee00b4a65818c801f0ba4019802f005a06340078065002a0bb41fc86f90dee1b9c0348e6d00824c2c77a937e80670bb41748065035200b4143927d005e063400a80e107f21bdc08980a70bf24c2c06c402fab9600a4019802d009a027401796671c7100be032802d06a20bb4174802f0002100c41e409d8a760134016818d06a20ba401c80a91a12539437b8d74809b00e42a387ef047e00cc016818d0d9e01941a882ed013a593409d8933126225c44b287370e6a0134b3382e90b4d013638d804d0f721fbc016818d0d9e028c350877f1ac1028e01682ed06ca32ea04ec033005a06343678351000215ec2bb847f087210dc21380a31ac2356453186f30dc617bc2488e6c806700b40c680330dee0272019c02d06a2063436780652b960bb44788707084e02a44fe80a30a8e01dc27d85070a0226b4119927d002a038489b926924d64134933964d00661a842f9893314422294a508311071a475a054c37b0059028e3f78522813b019417689ad0af6529203bc481197e00ba032d41705d20194a13402f85da00bc695406580ca0fe4016406585da01dc04e80651a55027601685cf031901de04e80771a1600e479683bd1855027603b80391e5a0edc1dd8c5080ef00bc032c02d00bf27ac0c6405b831a00b2017c05b09c200ba02dc05f0fea0f6c02d802f04ae00b41a895cb00ca34bc03b80291a4e348c11e84510ea619fc46088c30c3e1e344b28c370772096453285730e3a04b4696407780b60bb4315406580b60bb403b862b00c901de02d8d2e80cb00bc3c480d3005e00b41748c4100be016c1a8818d05c21b3c03b809300ca288a049c99b170901961d483af06222e6a02fc2e919e1016ea0b802f805e0c2a026c745005900be017800f805a0fe4007402f85da57cc01682e906a2572c694804d016202bc0008e8d03d600bc29b404d85d20bb441e8d290fe6027401682e9002a0d44ae582ed14e223244308029000200e47468b1303d614dc669870b0de20ddc1db832503b2349c08a81750ede036ca4780a7052203dc664402f8abe1c2c221873a805b2e4c174802d0752016c02f95cb05da3bc4017883d03d61042017d5cb00b60ba435d805f0a320b840178029005a024c03280a306260bfc02640a380be016c174851900ca2c4404995cb0d760b84017802906961f6414781bf06850196016828916ae00bc02f805b05d21464090844f01a60b8403b820d2a8612040238ef5263a030c5ee828e809b06440a0402f85d2572c017805a805b016c01695cb05d200be5c9880a805b016cae5802d03a60ba40348029005e07cc05880af0b561f44adf85a303e900be1248139024e1f8c057802e805b028c06780652bbe3a640268093146e02a4174806900b6017cae5851900522ee40538173005a00dc7998cb280cb0194051404d819e028c174805b00be0bb45d28347009a071caef88a305fe54c438a828105fa054a026c05b05d2028c0678ba5068e029c239804c819f028c174805b00be033c21a86eb0711033e04980a305d2016cae58a371015028e06780a3014e0ba402d95cb05c205b45c981130d764a0c069802d00ee35da067c05b17260ba402f851881470ba402f82ed03520ba4041805b2b96028c067832f0fb20a3c52f82e105fe06fc1d040cf85d2020c3e9876d0ede0a3c908802c81474ccc174808300b6028c067828f2b96159c02f8f8d10420e841d282ff037a1c9c6098599142e2962067c0690fa612bc347869725a62b141838e6c81470ba404180692b96028c247807f0fb21f4c3b4832f25a639ba051c0a305d2017c17684790595028e174808300be0bb40d49603091e01fc77a87d31019016e5c9811d1726033c07680a3008e0b8402f95cb0062043c23f843d087e10dc5ab8289050a10cc1538341083a016a067c28905c2024c0678d351726044402f95cb006211fc0878e5f26060d9a067cb9300be572c06741119726028c0088111023b017cae5842282230b8402f95cb0512044407680eb006211fc278810f1cbe2d6c0b286b90915044602f8d1b09e200c2067c9750061028e17493c50222056409780a3019e06d404994db201246243028035023a47e40bd84a31956293c476417bacfa0a22088c11105ed056608880e102b2479c05393c527e647a20acc0cf00be028c08e96030e0d04be08880cf025e1e84a0a412f819e4f145ab828905c204bc37680e123ce2954053412f8c0e024cb3e811b0c4a1b042204111819e4f140da809329b646241568c368147028c1d4802c8147033c049805f278a0444ae5805f04720b8406781b50126196c17680e11a5604bc2ae8c290f3230243408bff01460cd2097c0cf036a536c6d540cf85da4f140678c4d19f20e1a067c0cf278a04bca6d8d3c825f03ac07682e100be01dca79830b05c20a2479f86b90ac5033e1748289025e344468d86dd07521204067412fa78a04bc67c920082af37343288bb082130bb45f940658dee069202fc28904ba0b84174805f02ae397c30c8065284e505c0f185030a0232e2032c28900be095c1708cbf01d6055c72f806505d20974240967d1802046c1a388f50f5201dc0b28109094e0f6422b8b5b1b0a0e442c381b882af509c02f8375282e095ca5982e908fe161416b81571af60e6c81d415785da03841a3862b2412) (ReplayFast.packedGroup 6 0x113c05d814d03fe083a0a6d535005902ee1718027089e0a240bc804b029a201c0ff967d08a6115415c82b7171e044c093841b01760cfc0b3414d85d6009c227828902f2012c185868b278a077473d835701d20e2c0a68029250e02e46e186d4829b00bc0b483591de213340264149989613340164027804e04160bc8480813317fc0fb403f808e03aa002c03f000a057c0a990090022405c80a86a10292404c2598fb71a6a00ec0a681c4807f057c0a990090022405c80a86a10292074401f81050cca3edc04c900d08c617cc2b08266820b054c804801102be405c32081052019057e0af8fb7000a06140f181d0830b054c8048011138e405c7f38643007e40543508a8682bf054c8048011202e3f9c32190150d421992002c1852032054c8048011202e057c80681492026029c30782b703a2001427e900e830b054c8048011202e057c80681492026029c0c2860f03a106160a985072011057e0af818503a107162839018830b052480981532012004480b81790a0e40643d686c50d4240520afc149022a054c804818f0ad905260a990090022405c80a86a10291054e209873282931cfc2808179038a35c20a2c7291db237ec2a7402f805e24440af402f8402076c0af82e318e2054c6809579005230ac0a481450072342c0178d031e4e0612100c15f27ce076e0ed82010071076e0b681bb03b6054c0178c2b01723a9c05090d72b963a1a0edc1db016a11a41ab41db85c6341c615815f100616f4a5b803902be00bc48885851a16076c6814201a76e057a0a9c1531a0e057c0ff8cff005e130c0ee8cf10b8a507410a85ba82a7057c34d815304021624678415f9a0a00bc0af802f1a0a1334678423389fa064a0afcb370026057a106c1a5041908c620080b4817b087405e422b80961c92114c04b17a904be1a2933480db04bc03642278d360f82112c0150ecd088602595b8819b0904066413f809604fa108c04b0525082e02586aa83ff012cab141f5809659420eec04b1b2d072e217832a81530774054419b87ba066a0d9c3a9036502f600f80bc835b012c0ff419d8096088205dc0bb017106062ff92f310364ed20b7c3b509a206020b0c7ed0d49041e083816c82b32ae45e98c24827300e462780a10099041e025810718ce04ea083c04b2a16004409b86712b6205bc325813b023a05640e5819d288a1e6c0834137809606b2086c6bd0eda028a02cc05903a103de0868e368163012c34d882d1b1605842524013ab9612040bc804b2ac6274c6a0810f0902004c227828700961a2c34d80231e6603ba011d27905b6008c072802d1d2217e451080f122ed008e82780f120a100766248c2b04de313a009c0130d1600740964013867a20244038137027a02c407b87fb0f8e012c6a0868b0026008c06b81390afa10dcabd84931772285c440810f246503de0fa868b003a0cf43fd880901ee0c643e387c905c60a2423f8e5f0fae035c2be81bf027a363a0fac68b003a004c09641e78276599c08e410183ce12040f3800103ea0a1c09380b903e204f402380ef0a42040423f8e6b0a5220fa0f3c001027602e40f881e90b7d00061bd80152ca202e40f8813d06ca000423f81e7008e148418d8047031e082c286852912062b740c641e7890200061b280b903e207a49f5809707ee0ea400a8351004e0c2c3458f3301de079c6398445177e00046b78d05195e35b43bb83b0801f003c962406d801e01b2107c00f1df1075e00781d6841b003c34a420b801e097a00bc01713c9082600b8a668333005c0cc4201801e281a0fec00f0455067e007819e83eb003c48d41f3801e1c420f1c00f1d810786007870881c7003c071418b801e062a0c7c00f031d074e00785088397003c2e141b3802e06ca0e3c00f0395070e00782d4837b005c37241b9801e145a0dbc0170e1d06d60078208835f005c0d741a9801e3d420d3c00f1c6502ee00780ba834b003c4d0416f802e05ba0d0c00f13a1055600b8154832b003c7b3418d801e17820c0c00f157905ee00b8db482cb003c71d405d801e01720afc00f157505660078f5482a7003c63f413b801e331209cc017183904be0078ab6825b005c6594127801e23fa091c00f13990486007869080af003c02b411d801e2dfa088c00f1c5d04260078c2c81ef005c61140ef801e2892076c0170245006600b801881d7003c92340e1802e137a06dc017034d0366007954a81a7005c4dd40cf801e4b1a061c00f28c102de00780b68173003c05c40b5801e0bba058c00f04b502be00789aa8153003c56340a3802e17ba04ec00f15a101de0078ad880d3003c5644065801e2b9202fc00f15d5016e0078af0809b003c57a4033801e2b9a017c00f15b500b60078aca802f005c007c00f276e00bc0078249005a00cca1880ef05e6017c13a403385d200cc179800f01d602bc05895cb005200bc016835105da0914afa847f084e016c1d4810d016a0134113815f1d0635749ed8cb080b700bc0078249006611fc213807705da57d4016813d2b9600a41a8805b03ca10fc084826f0de227f2026c02f08fe00cc00780b105e602bc12480eb021a057c08481e103e20ea4ae58029005a0d4422888c312ca127409e82ed084e351c03183e504de581428689fd09e61b3c37a874d14ca355c2628d6e8067003c124802d027a00bc23f80770876)))) (q (q (ReplayFast.packedGroup 6 0x1df43bd905e81e34e3446c930101422142077cd2f0cba0372074c2bf00b5028e14f80a281c703c48184001800208c206fc0010419034e00081e6810f000404340c3800207f205ec001033d02ee0008c4c816b00040ef40b18002062a055c00101bd02a600080a8814b00040e14099800206d204bc0010351023600081a4810300040d0407980020652039c00102c901c6000813a80d7000408e406380020b6202ec0010185016e00080b480af00046b8404f80a61c0a025c2b90eee49dc2e88170807f14140c940398a020ca2015c53d0055009e00284750061008e5a484751aed006e2ee8475106d000617580008027017426e825316f9000617181dd03ea00e4031848108fe000440393e7283a199c1058213042a006c0098c971b1e3cf200dc063090200049f380b9100e199c109805b007207d4013801b074a020c038804b0d361d9c85d908b0c862dea00dc0810001004e74a801b131606b2000c06308fe120402d803903ba0b8c00080230c8e4cbc027801303c2015c0418b951cbe00fa02bc169089e009c34d85f9006a01c45fe9077050e08ca009c2e303ba00e4031847f0002008c323804f0172004c02587670939013e6e183791e79008e000806308fe004c9bd8022807f0004011c37905110006031847f0902004c22782e300f20a1c02780011f2200fc02b806b00e6043c025869b0632008a039c357033a006c74a406b83ea07740258837021e20041e380bd074500fe01f8480800301ac00080b880d7013c031804b00ae463c102810e80af004c24e4001809e01e4031847f0902004c171804703ea012c093849d0002067406d83a5021e0cca027c079050e018c240805b002600e40fa81dd004e012c34d804f0a62087410a849d00ae01ac0468001008e04f4071880f05f217e4039408d83ea00e4035828700c6016c227804b231e08944a381ef24f20aa40ba80b080d7325c05c822480af018c009849d03ba013c298821d08fe10fc03c8287167a120402d803903ea012c17181bf0ae200fc02b8a170b323b4c0148175023e0c6407d812d00cf107c0d940578376018c0ee804f0a62085410e80790902015c0fc8e2880af0c3418c9279050e016c031844f004e012c34d85f900ae03941268a2121de3a248a94057804e49e41438063089e1a6c2fc831b170e09a416d907b210a16cc830404f80c6004c02582e30242127403c8287167a0d44122806b0902016c22781f503ba009c34d841f084213f427d84eb041217e411080572aa2230444580670452023c02740678516023493c8b8700cd01e6082806280d7018c009810880b7018c0098079021200e4031807900d60814009804b093a016cae581110565016e02582e3002620b41458d6f00b6050c7e4406b80d600fc03c80630026012c04b8b490939025e035810102f101e6102803900c601ac403820b1e0255e40fa804b27ce199c1098079010220b464b86bb000902064038667042a5074031847f00d6082c0ee8e950036262c1154079814e020c422841f0ba501ae240806380d6018c0ff80270d360374239846f00960acc107406b80c61a6c06e868b00d63ccc0ff802708e6119402582e3041e03bc1819221177e0ac40008b0f0512080c600406b9e6603bc73d406380c6201c18540638d360374105814d0d12009c34d80dd08b211cc025806b1d2e2d2403c84492bd2018c07b407999a235ea035c687004e1a6c06e845908e6012c03c8d7b05723ef201cc03900d501e6344804b08920d24416406b8ff603a410881b0809f0304394918e8073113c3fd833d01d2025c013804b0d36034c0c3813f015600e4143831924f2013c5c384a48073113c3fd833d0072013e488849c807303a4069813f0156025c013804b0d363444060872b0b8e252c43c8e671059009e0138039017201e40274027804e00e40808113009601ac02380eb1b4e1762035c02700720404089804b00d60adc929406b8c02013a01cc039009e01ac03cc01327ce1272035c039009602ec36a82e300d601e41e482a280d7009c02580810daa0c3419b802700963f0c143908100a6013c00980bb0cc6434420386d51d22013c01a844f004e01ac18c906e81030ae4013804b050e013c00980bb0cc600e40dd844f24ca45f482d80350102014c07280a480d705d41b8405f8a06450a01cc04b05c6013c009869b007200b402f80e520b6199404c8643208a198c7f9405f80961a6c86f8fc316f6190c320812b212900e61758039017e00bc013828703ba012c171804f0026113c1a88d8b0daa1abc14581bf054a0fb446488c111862184445888500be02841418fc321a24204320805300d63f24abc80291d225074240850302bd01ae05084c716c2353c24393ad11da15cc41d8a1f13b60762027c027009e0de4014404f80d605a4027409d85723f0a035c14900720bac017823701720b8c013869b01ba0d4402581ff02a20edc6c583ed0516230444581530052017c050806b1f85017e04e8fcb00bd057e15c839302ea3f0a0a9c379004d05460ff869b029a03720a4c167004e0de4a16804f8616009c14381530d360374025802902be05240f58c7b02a21a4c496804f0175059e013837902a61a6c06e804b0052057c2c9837b03d5057e827806b005a3a4415b81010225054e025905b0d360374238926c8177012c6c54027804e) (ReplayFast.packedGroup 6 0x8c8df401f86360a22005c2df001600bc1dc801e801700bc005801f809a34ba005c0dd003e1c6c1a3803d153e230c4b280cd00aa0afc09d80010016018402291772aa6015c75d905080c30374005869f003e18a4316803d09a2015438d8347153e230c44288cb07b61fb438f87290f2e024c3a787530ea2294c435892300e215cc00085bd0b7e1f2c10b82dd05160a0c2bf400b80aa037400f871b068e00f454f88c712b60afc09d800102c2021433e86d10da6015c437889b0cf6002c13b917c80af007c369803d01ba1c6c1a38a9f1186221402a84c90002015c1458eb51a45015e24482bc807b015400f871b068e037403b80af00ae01944888d2f0772381c463895b007a01840b080850cfe1b44369867b11de1352030ce071196244469783db01ba1fb438f869f0e521e5c04981d70ae616f42df967f0f920854a2e806c807b007c06e8077077204ec0009177007a18b443140578b5a01c202ac0ef009b244403840458f72047201ec7ed07de23144b8895f0e71007e000803d003d00fe22f8bac807b0dec144403382760182013c13b013a416a012c13b21660ae4912401f80ae007c267804c803f00041448071122203bc09d8001003e416c7f185f9004a016c15f88dc804b0fdc08f80a6803f0dec085803300e2244469780ef01ba33ec06683b9016a13244618d31110a01e414580e50579004e00082888013016c15f86171c150006004891102da01fc00f8287001224442d68001007e1d9c4168027089e004c02d82d31b1600948c78343028a0a540aa8287003e1b3c009874700b6000401f92170089009e000813f003e1b3c14380091b161cac3a3918f068636345b4815b26120d5200fc06300fe000400f8295010e536a00fc08700c60004143801f00fe03044fc813f00122444416802710fa015401e80ef0a0e5434838403d850e007c03f800100c620b4013887d00aa021c4fc813f007a5434154402780020a1c03f8063004e00f40994027804e00fc4ef4087800201fc0318027007e113c4ef8de6804f0174004401f8002009c031801f01820c7c3b3403d801201fc0b1803c80ff0024166805c807b000470f80c0804f007c000802702760302013c027062a007c0048911000205b43b3401f80120b3400f932300b5009e1908027003e00f4031c12d001100f69ce800105523e6c416814101e20a52013c03d0002064c009805b059a0aaa009d3090013004c004801f859a006602d83c302050026004803f00d6485c02d8e5f04a20a1c00081070211004e08380010ece01ac00482cd1cbe016c0b581908013002403f806a8013002408380010ecd0026000803f001201ac0f987af120e12dc25a8f211b6e0a1c05e80d70fb2046423d80490fad0026166807f184e007c02d80bd00c60fec00983e28003000404584808003009c09b828700120b34000812729e500261438027007e00240d186ef0032066406f400981320a1c0458027063e021c00481d1068e2b5415880c30df900261438087011a0294045939d007e29cc00440c38326117c158812f005100261a389c71a7a00c40ba80090709021e0438099850e0264093889f01324c8c08381a705f22d6c5a48173026102660458027007e016c0408137013202e407693b7242e315418540b78992563a04cc05b059a00fc5ad8b490132485c065817d1aed026602d82cd16b6025c045803f242e030c2d48c550131022e013803f018a140405b80d3050e022c02d8097059a064c5ad8d77242e04acafc80c281a70a1c02380270172532c0f4808b012e4f640c6867901a5022e01380b7008e140404540b78a0e009e1438027034e0caa013c287010e016c16680b903da04ec0c98029025e0ac4526921f03a230fc018802701f900ae19583ff07fa00aa045c0b70172022c505405da612016a022c097018604fa01fc05d02761b7401f80b9008a0a1c18f8133828204c60c98028823304ec0a08f9d0051042e9848070807f011414386dd007e063c0f6813b032600a409782b1149a34f49e094da807f00fc143813b0dba27bc084c343005100fe022828700ba04ec36e81f103de050401f8028808b04ec36e8b490ece023c05b80b9031e01140dd939d0cae0be408c8d7680bb0a1c02e808f016e011405c80d90dba0cac06781e90212029404b808d03961f1cb2d83271cea1cf4762844a8213017404780b7008a0cac043c3cf017101760a186dd02761d9c189810b0f3a016c09f82bf012e02040608d8b0e5617e4084813100ba244404381ef2725021e043813b02720f5c850909707061ac40a594251dce21bc2e6887f112e556c14d41318dba04ec172813e821304ec6c583510e8e1f1c09d876706260304395805d1222202c099813102120f5a085c6dd07d604ec060813f1b161cac2fc876707a2042c196836f06ba021c45788750295042e36e82df0276362c4168e5f10fa030409f810b06a21cac1f5894b10460d0c1b0414382761b746c5813f06a220b48c7874703264a0a09fc2871a2104ee083812d922205b2095c2f9169205d40654127824e0f1405c412786e604860b580b9035617a43e383a505be32b42ef824b07ce0a22016c0bb055e00b208fc3a92c9d047638e8a64822333e49274109835e0e9a02cc1d1004201643969138820b09ac15b882681f70a1c02d931d1caa325c3e981d281ef)) (q (ReplayFast.packedGroup 6 0x17e400a8003063a014402582b5018e01248bb4051a1ae438c17a90828007399c43b8839109e17e401a800b0d6a014402582b501ca000a028d0d721420f34838404ba2d2012602984730a99010600e8287012a399c4388945006a00b43508473056e026a00ec101002a0c6c18c92790e8221d44aa801d0082002c82f905b200639f48284041803a0c6c00a831924f21d040208fdb1f86413c82e80c90b66415427a90488083007418d8015063249e43a0887512aa010415c800e8083002c7e38fb51cfa3efa017c86f1136009a00ec31b002a0c6493c874110ee213c005802f003a49b48f0929922850076017831b002a0c6493c874110e2251443b883910de226c1438373003a4604010804f24e1007600e849b004e45da017c31b002a0c6493c874110de226c1438373005e016c01e82b9057e113c020839305323a42020d59520fa421407e9060805f0c6c00a831924f21d04438894510ee210c06883a906f20dcc01680410092031c072859d25f23dd4937800d005201ec05f802e80934354415906e8083002c8ec80c7213d00ce01390ee805f21d44aa886f112e1ac444c842d028e17f40cd402d8d423dec2e68fd6804f03a4aca40238016025407290ff252a477a009c0e90025007687782f522750046837824d2285002e017800b0022008c00e830f06f2009c9db8072804f0314023802901d6019200ec00b005e0044011802700b60a24200827f04f604f4023808101b6036400e402786e604840d38bf704960cac3e480f303ca1b0410f8e990e79008e05c8010803b0cac013860b021a0e92008c02f002200541878311050e0dcc93c805b0e820afc437889b0046007472d8072803b00bc0088015050e0dcc02d82bf06220c3c93c874110de226c00e80238daa1774aca8460803b002c0178011061e0c44143837300b6005493c874110de226c15f836506f20dec1a882f11742008c0bf841f005201cc488801d0066390c0418541060e0c141308ba305a2035414e817b036d0076488800b083e05fc5d092790e8221bc44d82bf109243a427a861b005a00740208083060e028a020c45b014d0076389801c805b0afc130833b0106116a011c041041e02a448880b10776029c0898f232b2a458a008c02f0016004409e89bd03f50046005802f2c820a240008ba100220c5c28086cb09ee0d349b4401180160044005802f065613f4102964105120004011804900b6397cb278b47264e00b401840498a060154024800104da0b7c13f827d003e2824002853f183230d46358b27038e019c07f402380160a2400080d104ca21cc971802f0656140c02a84fd040a590417f8097259e593c011932710be014491b9239009648ca02cc1131d161d62019c36d014d00be0058011061a0a240008315062603441328875115e00bc00281d1006205d41a9402f83261d1c144801f07d600bc196828900024c24016402f86b60d7402c817302ee3ba200fc001005d006e2688c2e802745b41be924c8017004c00d801f00260b7c019831106f20d941bd800b06a20bc424080418176089c0348c111852310c58e823b27f652d2005c015089e002c1078911016248846a48779007d00ce00982df003e00cc18b8041015a0a240008cf91e0e099443a895504f60184002920323fe04a411140618e8e146a020c033062e004c144827b05be007c0568289000210a428d93c48067004c144827b04fe100416f82bf003e0cac3608cbf03260a24000803309022c72019ccf9045e21bc43f8033129a01044c080e123f1010667c80bb070e00ce3788c168027004c1b9805a8027007c009804100b50096019802480834c8c039402382de02ea00fc313062a007c0808cbf0262536c0118005205a05dc7e8401f861a007a015cfbb01c640ca00fc13b18e6064c178801f0052008e9899128803f010c0cb826910de21fc43b80051f7640cc7e89035205a008c0bb872d0302263c456877303760fac3b589cb2b1a3faa007c6a1017500260398013037601c400780b9089e0284000810700c6016c15f89f90082007c18c927906f20dec0308fbf1d2241f401580088083041c4fc805b057e000423085dd0daa21ec26886a1008242ea031c1bb00e202e408383f7106e0e041bf806080af2b0c098402b8e8221bc44d959520fa1ca4842400f8056003c02d800100d63ad490b83cb268500ae007805700e2113c0508107037602e4000814f0bba118441b89f90daa1ca4004400f87a2015c08389250ffe000451e87ad0512018c036802b001e1d9a015c7ff0f4e1d7c3b08fb1147a2494048821b00560624014406d820e1ffc3d38761124a086451e817500da1d9c16f8bc880db069c0ab82f880c717740ab8b4880af007c02b806300e101966bb8b4902ea0be2031c1bb00d606f4799840c80af01c402b86e9020e20dc030c47f021e10dc0354057ab920c7400940559222041c28383d2809b00a409793c7158500ae015892510520e5a022c17d038100f6005805a804f009c195402f812e146a013d6530641008e09d82b92065007e000801e80371204005c00b0036008c09d82b308e63a42011c01b0016008c2388026804711bc005401b801632fc0008289031e006c067804705be485c1858911285603ea00dc00b0276008c00d86d48047002c796800b02760adc01f8047056e002c09d82ad01d6) (q (ReplayFast.packedGroup 6 0x2e49ec8001034e0c82000c0b9005200041e780971825002609d800d089e000c14480010012049443b88d7000e53a4015400980060a240008007000a0024283874700e64c2404b8614801b00340018289000e0014005811b17260b7c00840098006001c002800b0642064c007802900ae2934097898d00120afc02e40098006002c190800f03260134144800100260f3c0048ba08027000c14480010176001c002809700350046ae5801e801b000c1448001000e11fc0068c36801f000c144840100310036059903a800f04ec00381a7001e003401a800305124e7401f800104d2536c0888877218a210c063400f800e141c00182890002003409a8747189d0036006848100060a240008c37197e0036001800b05fa003c0068007063e069c12680030e8e0a240008035271621bc43f801121c2004c15f827b08020b7c60b94c111ee4252008c875115e21dc41c90ad21aa0564161817d2196105c1af400f80060a24000800e801b11cc001844f17260a24000800b08e240ec139811b073a09ec16f818f0022048a003c003000e00340228a68801b000c0984007800e000c0c9800d0051004623882c0801b01140b98030800f17fc01a800305120004131887711ae1964006912b000607442ff8035051200041318877107221bc950913908e200440228207031e01d400380bb016e44ca006c03500060a24000800d04c5004e01a826310e22514001824d005a42b2008c03500060a24000826310e2251401680108007005c0098003002a00fca6d4017802a000c0099033006a0dcc143939d24a645bc0178268802731cc0098319002e029c15b8003063a40d40058ffb0d621de4818815d2059005e6398013034e004c18c8003004a00d49c58871128a21dc42185ff005a009486180c72499004e63980130006005c18d90310d42005400180a7060602ea00bc00b002e0404194401398e6007400185ff0016004c0ba8021045a4732010c01d0026000c021938b10ee20e4381849b00a6000c14391710636457415b800e8027000c021938b10de226c1b9828700250076001912b00864e2c437889b06e60a1c01390e6802f000c021938b10ee235c2ff8017003a029c03785ff00163f447fd89671f75007601180170006010c9c5887711ae17fc00e94f508d600dc29282b700410076011837906c6000c021938b10ee235c00e4021978e41ba00ec01d2255005e011831b00060a1c00b94db122629d200bc043271621d44aa800b002e40c45818ffa802f010c9c58871128a002c01080330572005c41591cc802f010c9c5887512aa005a019d0c3218e0bd483c4021a256008417a90e68047000c00a8023249a3a4477540238006008c81689131f7d008e143800300864e2c43b88d710de226c1b985c100250076021841508320254834401788ea00d414c80f90041000e00a800b050e007400180230066069c053800b0652005c01d905b20aa17fc01c403b801617e401d90030c5e3fb201dc5f9056e169443992e300723d248214039856e169443992e300161df49598fd500823ff2019c003034e00740058003004600cc089828706e600541948017007247848be926d24e6450c07a805302ea07344f98499089e00f201cc03500164e2c15b887325c600e401d91df105644fa01dc2b70bfe002c3be92b3226601048e940178c16011c0058ef5011e4af40448a8309f6005ca2883f0807317fc00591d92272010493440338006069c00a8287003a399c43b8839007200ec427886f11360dcc0248475006605d407384b122f5012600a8287003a399c43b8839007200ec00585f923b644ec020926a807700dc8b4804f246d00e600181a700760adc01c4041839a3a2201dc00b003a0ca401b80031cce21c44a285f9006a007414380152996113c14c80588073399c006c871128a00b2001c01d002a002c00180a70bba00e4800905b0bfe169443a8955001a0c74359905c8073005400e80030bba0de41bd837306a2002c3e0887512aa22f401c8fc5200600ec08a831d0a06417c35880a720ae1eb40e780f707820efc2b480ab0706060c1d5403b8016000c00a803920063f1400e85f9014e259c7ee4039802a007400185dd0f8221cc9718039001a0c7428180a70bba00ec350804a801b007400583290a02007400a8003001900e600a801d00061774053800b1f7e3ed40208039063a01247e3404180163ed400a85dd0f8221d44aa8fc105ce3f1c18e8040809704142e4905880830054006c5dd0d59000e00e8015001600d400186d50226098c43b884f108600348f090df24da012c020805e8097437c0899273039e3dd2011c5010a060ca2006c00d0a06007401c800d800600740898035002a1b541318877109e21d44aa804b0bfe21cc971884310de226c1438351001a0c740639175004649ba006c01d0006044c01a80150daa098c43b884f10ea255402582870bfe00d400a86d504c621dc42180c70019012e00590d521b6427c17390e1063a1ef483740238bfe00d40ea81050ef217342e8863d0c7e516c36b87ed0d9100361bc837303f606e401a80150daa098c43b884310de044c1a880e500464be47ba800d005201f403d8f1520fe072404f84e280931de4358815c808305d408b40038006140c001801d0073002c01c4003808200741438e6710e2251443b88431072) (ReplayFast.packedGroup 0 0x90006001c002800b0512)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35583 : (runProg 6 (evenMask 217) (s35583,get4 s35583 0) p35583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),(R (R Z6815 u68 68) u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4262 u86 86),Z7650,(R u15 Z727 15)⟩,⟨Z1655,Z5192,Z1655,Z1655⟩,⟨(R u49 Z2549 49),Z6050,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3521,(R Z6929 u116 116),(R u1 Z201 1)⟩,⟨(R u84 Z951 84),Z4634,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R Z5476 u38 38) u102 102),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z6278,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3703,Z7106,(R u65 Z434 65)⟩,⟨(R u90 Z1264 90),Z4908,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2179 106),(R (R Z5719 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3025 63),Z6520,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z588,Z3874,Z7397,Z588⟩,⟨(R u84 Z1438 84),Z5034,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2372 u38 38),Z5833,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3199,(R Z6676 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z6834 u68 68) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),(R (R Z4334 u38 38) u102 102),(R Z7692 u108 108),(R u79 Z749 79)⟩,⟨(R u106 Z1753 106),(R Z5359 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2634 113),(R Z6083 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3561,Z6969,Z261⟩,⟨Z1069,Z4718,Z1069,Z1069⟩,⟨Z1923,Z5612,Z1923,Z1923⟩,⟨(R u40 Z2871 40),Z6326,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3741,Z7124,(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4946 u86 86),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨Z3080,Z6555,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z632 15),Z3978,Z7443,(R u15 Z632 15)⟩,⟨Z1495,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5872,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z6702 u116 116),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R (R Z6858 u68 68) u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z4506,(R Z7730 u116 116),(R u15 Z766 15)⟩,⟨Z1808,(R Z5379 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3614,(R Z6996 u108 108),(R u15 Z308 15)⟩,⟨Z1141,(R (R Z4759 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u40 Z2036 40),Z5647,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2947 113),Z6420,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3774,Z7168,Z512⟩,⟨Z1381,Z4992,Z1381,Z1381⟩,⟨Z2252,Z5783,Z2252,Z2252⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6582 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z678,Z4074,Z7488,Z678⟩,⟨(R Z1526 u26 26),(R (R Z5129 u38 38) u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2503 u108 108),(R Z5982 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3242 63),(R Z6727 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6885,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4592 u38 38) u102 102),(R (R Z7809 u108 108) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5412 u86 86),Z1828,Z1828⟩,⟨(R Z2776 u38 38),Z6236,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z353,Z3647,(R Z7035 u116 116),Z353⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4862,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2105 u42 42),(R (R Z5676 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u90 Z2995 90),(R Z6475 u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z555 79),Z3842,Z7347,(R u79 Z555 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5015,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2326,(R (R Z5806 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6627,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,Z4138,(R Z7630 u116 116),Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6016 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R Z6768 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3299 127),(R Z6819 u68 68),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R Z4270 u86 86),Z7658,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6063,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3534,Z6934,(R u65 Z221 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z4680,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R Z1893 u38 38),Z5484,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6288,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,Z7110,(R u65 Z446 65)⟩,⟨Z1274,(R (R Z4912 u38 38) u102 102),Z1274,Z1274⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5723 u38 38) u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3049 127),Z6534,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z594,Z3878,Z7424,Z594⟩,⟨Z1465,Z5046,Z1465,Z1465⟩,⟨Z2378,Z5837,Z2378,Z2378⟩,⟨Z3203,(R Z6682 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z6838 u68 68),(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4428,(R Z7702 u116 116),(R u79 Z753 79)⟩,⟨Z1773,(R Z5363 u86 86),Z1773,Z1773⟩,⟨Z2652,(R Z6091 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z271 u38 38),Z3578,(R Z6977 u108 108),(R Z271 u38 38)⟩,⟨(R Z1074 u86 86),Z4730,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1981 40),Z5616,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u88 Z2900 88),Z6336,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u106 Z492 106),Z3746,(R Z7132 u108 108),(R u106 Z492 106)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4955,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2230,(R (R Z5757 u38 38) u102 102),Z2230,Z2230⟩,⟨Z3085,(R Z6560 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4006,Z7451,(R u79 Z646 79)⟩,⟨Z1500,(R Z5085 u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3226,(R Z6708 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R (R Z6871 u68 68) u116 116),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4534,(R Z7738 u116 116),(R u79 Z786 79)⟩,⟨Z1814,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6148,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3618,(R Z7004 u108 108),(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R Z4789 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2040 40),(R (R Z5654 u38 38) u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2956 113),(R Z6438 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3799,Z7296,(R u15 Z519 15)⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨Z2262,Z5787,Z2262,Z2262⟩,⟨(R (R Z3122 u108 108) u116 116),Z6596,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z688,(R (R Z4086 u38 38) u102 102),Z7584,Z688⟩,⟨(R u90 Z1532 90),Z5137,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2510 49),(R Z5992 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z6733 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z152,Z3463,Z6891,Z152⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4604 u38 38) u102 102),(R (R Z7843 u108 108) u116 116),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1832,(R Z5416 u86 86),Z1832,Z1832⟩,⟨Z2781,Z6248,Z2781,Z2781⟩⟩,⟨⟨(R Z374 u24 24),Z3665,(R Z7063 u108 108),(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4867,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2110 106),Z5698,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),(R Z6483 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z565,Z3849,Z7351,Z565⟩,⟨(R u90 Z1424 90),Z5019,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,(R (R Z5810 u38 38) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z6656 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R (R Z4155 u38 38) u102 102),Z7634,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5161 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6022 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6782 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z6824 u68 68) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4290 u86 86),(R Z7678 u108 108),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6068,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R Z6941 u108 108),(R u65 Z232 65)⟩,⟨Z1031,Z4694,Z1031,Z1031⟩,⟨Z1911,Z5598,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6306,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3726,(R Z7115 u116 116),(R u65 Z452 65)⟩,⟨(R u90 Z1318 90),Z4918,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2187 106),Z5730,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3057 127),Z6540,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z614 u108 108),Z3882,Z7432,(R Z614 u108 108)⟩,⟨Z1479,Z5051,Z1479,Z1479⟩,⟨(R u106 Z2386 106),Z5858,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3212,(R Z6687 u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R (R Z6845 u68 68) u116 116),(R u1 Z36 1)⟩,⟨Z758,Z4464,Z7721,Z758⟩,⟨Z1786,(R Z5370 u86 86),Z1786,Z1786⟩,⟨Z2668,Z6106,Z2668,Z2668⟩⟩,⟨⟨Z284,Z3587,Z6981,Z284⟩,⟨(R u18 Z1083 18),Z4740,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2016,(R (R Z5622 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6346,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3759,Z7144,(R u106 Z498 106)⟩,⟨Z1345,Z4981,Z1345,Z1345⟩,⟨(R Z2238 u108 108),Z5766,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,Z6566,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4018,Z7460,(R u79 Z657 79)⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨Z2466,(R Z5958 u68 68),Z2466,Z2466⟩,⟨(R u63 Z3232 63),(R Z6713 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,(R (R Z6876 u68 68) u108 108),(R u1 Z90 1)⟩,⟨(R u79 Z790 79),(R (R Z4554 u38 38) u102 102),(R Z7763 u116 116),(R u79 Z790 79)⟩,⟨(R u40 Z1819 40),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2739 113),(R Z6158 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3633,(R Z7013 u116 116),(R u79 Z334 79)⟩,⟨(R u88 Z1159 88),(R (R Z4804 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2050 40),Z5662,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2966,Z6447,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z530 15),Z3813,Z7321,(R u15 Z530 15)⟩,⟨Z1394,Z5006,Z1394,Z1394⟩,⟨Z2295,(R (R Z5792 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z6610 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,Z4106,Z7604,Z692⟩,⟨(R u90 Z1539 90),Z5145,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2518 49),(R Z6000 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z6738 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3489,Z6899,(R Z164 u20 20)⟩,⟨Z935,(R (R Z4611 u38 38) u102 102),(R Z7848 u108 108),Z935⟩,⟨(R u40 Z1836 40),(R (R Z5455 u38 38) u102 102),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6256,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3690,Z7067,Z406⟩,⟨Z1235,(R (R Z4872 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R (R Z5708 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6494,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z576,Z3860,Z7361,Z576⟩,⟨(R u84 Z1429 84),(R (R Z5024 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2347,(R (R Z5814 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3175,(R Z6663 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z717,Z4172,Z7639,Z717⟩,⟨Z1629,Z5168,Z1629,Z1629⟩,⟨Z2541,(R Z6027 u68 68),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R Z6828 u68 68),(R u65 Z23 65)⟩,⟨(R u79 Z745 79),(R Z4306 u86 86),Z7683,(R u79 Z745 79)⟩,⟨(R Z1735 u38 38),(R Z5351 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2607 49),Z6078,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,Z6945,(R u65 Z239 65)⟩,⟨(R Z1048 u17 17),Z4708,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1918 u102 102),Z5605,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,Z6312,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u42 42),Z3732,Z7119,(R Z481 u42 42)⟩,⟨(R u90 Z1326 90),(R Z4940 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2197,Z5747,Z2197,Z2197⟩,⟨Z3068,(R Z6550 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z618,Z3886,(R Z7439 u108 108),Z618⟩,⟨Z1490,Z5056,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z5865,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3217,(R Z6692 u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z6850 u68 68),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),Z4490,(R Z7726 u108 108),(R u15 Z762 15)⟩,⟨Z1797,(R Z5374 u86 86),Z1797,Z1797⟩,⟨(R Z2673 u20 20),Z6122,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3595,(R Z6989 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u18 Z1095 18),Z4747,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2027 u104 104),Z5630,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3765,(R (R Z7164 u108 108) u116 116),(R u90 Z502 90)⟩,⟨Z1366,Z4987,Z1366,Z1366⟩,⟨Z2248,Z5777,Z2248,Z2248⟩,⟨Z3096,Z6572,Z3096,Z3096⟩⟩,⟨⟨Z669,Z4050,(R Z7482 u108 108),Z669⟩,⟨Z1515,Z5124,Z1515,Z1515⟩,⟨(R u40 Z2472 40),(R Z5968 u68 68),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R u63 Z3237 63),(R Z6720 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R Z6880 u68 68),(R u1 Z104 1)⟩,⟨(R u79 Z794 79),Z4574,(R Z7784 u116 116),(R u79 Z794 79)⟩,⟨(R u40 Z1824 40),(R Z5405 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2750,Z6166,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z343 79),Z3641,(R Z7030 u108 108),(R u79 Z343 79)⟩,⟨Z1168,Z4849,Z1168,Z1168⟩,⟨(R u40 Z2055 40),Z5669,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6464,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z544 79),Z3828,(R Z7338 u108 108),(R u79 Z544 79)⟩,⟨Z1413,Z5010,Z1413,Z1413⟩,⟨Z2304,(R (R Z5802 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u63 Z3138 63),(R Z6618 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z696,Z4116,(R (R Z7624 u108 108) u116 116),Z696⟩,⟨Z1553,Z5149,Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R (R Z6010 u68 68) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6744 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z194,Z3496,Z6922,Z194⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4618 u38 38) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5465,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2806,Z6270,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z420 1),Z3696,(R Z7077 u108 108),(R u1 Z420 1)⟩,⟨(R (R Z1257 u17 17) u26 26),Z4881,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u106 Z2169 106),Z5714,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6504,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z582,Z3864,(R Z7392 u116 116),Z582⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5028 u38 38) u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2358,Z5826,Z2358,Z2358⟩,⟨Z3195,Z6671,Z3195,Z3195⟩⟩,⟨⟨Z721,Z4182,Z7644,Z721⟩,⟨(R u88 Z1646 88),Z5183,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6038,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),(R Z6807 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),(R Z6816 u68 68),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4263 u86 86),Z7651,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6058,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3527,Z6930,(R u1 Z206 1)⟩,⟨(R u84 Z952 84),Z4636,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R Z5477 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6280,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3704,Z7107,(R u65 Z437 65)⟩,⟨(R u90 Z1265 90),Z4909,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2180 106),(R (R Z5720 u38 38) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3035 63),(R Z6523 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z589,Z3875,Z7412,Z589⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨(R (R Z2373 u38 38) u42 42),Z5834,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3200,(R (R Z6678 u108 108) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z6835 u68 68),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R (R Z4336 u38 38) u102 102),(R Z7694 u116 116),(R u79 Z750 79)⟩,⟨(R u106 Z1758 106),(R Z5360 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2635 113),(R Z6084 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3572,Z6970,Z268⟩,⟨(R Z1070 u86 86),Z4720,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5613,Z1977,Z1977⟩,⟨(R u40 Z2876 40),Z6328,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z486,Z3742,(R Z7125 u116 116),Z486⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4948 u86 86),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2214,(R (R Z5753 u38 38) u102 102),Z2214,Z2214⟩,⟨Z3081,Z6556,Z3081,Z3081⟩⟩,⟨⟨(R u15 Z634 15),(R Z3986 u86 86),Z7444,(R u15 Z634 15)⟩,⟨Z1496,(R Z5082 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5874 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3223,(R Z6703 u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3378,(R Z6859 u68 68),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z767 15),Z4510,(R Z7731 u116 116),(R u15 Z767 15)⟩,⟨Z1809,(R Z5380 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3615,(R Z6998 u116 116),(R u15 Z309 15)⟩,⟨Z1142,(R Z4786 u86 86),Z1142,Z1142⟩,⟨(R u40 Z2037 40),Z5648,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2952 113),(R Z6430 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3793,(R Z7170 u116 116),(R u15 Z513 15)⟩,⟨Z1382,(R (R Z4993 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2259,Z5784,Z2259,Z2259⟩,⟨(R Z3119 u116 116),(R Z6584 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z679,Z4080,Z7567,Z679⟩,⟨(R u90 Z1527 90),Z5134,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2504 u104 104),(R Z5984 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3244 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6886,(R u65 Z129 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26),(R (R Z4598 u38 38) u102 102),(R Z7812 u116 116),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z1829 40),(R Z5413 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2777 u38 38),Z6242,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u40 Z360 40),Z3651,Z7036,(R u40 Z360 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4863,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2107 u42 42),(R (R Z5677 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6476 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3843,(R Z7348 u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1421 90),Z5016,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2329,(R (R Z5807 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3153 127),Z6628,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4142,(R Z7631 u116 116),Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5157 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6018 u68 68) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z6777 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3300 127),(R Z6820 u68 68),(R u1 Z11 1)⟩,⟨(R u15 Z735 15),(R Z4271 u86 86),(R Z7662 u108 108),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6064,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3536,Z6935,(R u65 Z225 65)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R Z1894 u38 38),Z5494,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6290,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z7112,(R u65 Z447 65)⟩,⟨Z1287,Z4915,Z1287,Z1287⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5724 u38 38) u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z603,Z3879,(R Z7429 u108 108),Z603⟩,⟨Z1470,Z5047,Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z5853,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,(R Z6683 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3342,(R Z6839 u68 68),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),(R (R Z4436 u38 38) u102 102),Z7703,(R u79 Z754 79)⟩,⟨Z1782,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1782,Z1782⟩,⟨Z2655,Z6097,Z2655,Z2655⟩⟩,⟨⟨(R Z272 u38 38),Z3579,Z6978,(R Z272 u38 38)⟩,⟨Z1075,Z4732,Z1075,Z1075⟩,⟨Z1989,(R (R Z5619 u38 38) u102 102),Z1989,Z1989⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6338 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z3749,(R Z7134 u116 116),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4956,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2235,(R (R Z5758 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4011,Z7452,(R u79 Z647 79)⟩,⟨Z1502,(R Z5086 u86 86),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5935 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3227,Z6710,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3413,(R Z6872 u68 68),(R (R Z87 u68 68) u82 82)⟩,⟨(R u79 Z787 79),Z4548,Z7739,(R u79 Z787 79)⟩,⟨Z1815,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R Z6150 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3619,(R Z7006 u116 116),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2047 40),Z5659,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2958 113),(R Z6440 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3800,Z7297,(R u15 Z524 15)⟩,⟨Z1390,Z5002,Z1390,Z1390⟩,⟨(R Z2263 u42 42),Z5788,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6598,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z689,(R (R Z4088 u38 38) u102 102),Z7587,Z689⟩,⟨(R u90 Z1533 90),Z5138,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),(R Z5994 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z6735 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z159,Z3465,(R Z6896 u108 108),Z159⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R Z4606 u38 38) u102 102),(R Z7844 u108 108),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z1833,(R Z5417 u86 86),Z1833,Z1833⟩,⟨Z2790,Z6250,Z2790,Z2790⟩⟩,⟨⟨(R u88 Z382 88),Z3666,Z7064,(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4868 u38 38) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2112 106),Z5700,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u90 Z3004 90),(R Z6484 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z567,Z3854,Z7352,Z567⟩,⟨(R u84 Z1425 84),Z5020,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2343,(R (R Z5811 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6659,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R (R Z4156 u38 38) u102 102),Z7635,Z712⟩,⟨Z1606,(R (R Z5162 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R Z6023 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z6783 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z6825 u68 68),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4294 u86 86),(R (R Z7679 u108 108) u116 116),(R u79 Z742 79)⟩,⟨Z1712,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6070,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,Z6942,(R u65 Z233 65)⟩,⟨Z1032,Z4696,Z1032,Z1032⟩,⟨Z1912,(R (R Z5599 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6307,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z3727,Z7116,Z455⟩,⟨(R u90 Z1320 90),Z4919,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5741,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3061 127),Z6546,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3883,Z7433,(R (R Z615 u68 68) u108 108)⟩,⟨Z1480,Z5052,Z1480,Z1480⟩,⟨(R u106 Z2387 106),Z5860,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3213,(R Z6688 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R Z6846 u68 68),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4466,(R Z7723 u108 108),(R u15 Z759 15)⟩,⟨Z1788,(R Z5371 u86 86),Z1788,Z1788⟩,⟨(R Z2670 u20 20),Z6108,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3589,Z6982,(R Z294 u86 86)⟩,⟨Z1086,Z4741,Z1086,Z1086⟩,⟨Z2019,(R (R Z5623 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u49 Z2927 49),Z6404,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3760,(R Z7149 u116 116),(R u90 Z499 90)⟩,⟨Z1355,(R (R Z4982 u38 38) u102 102),Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z5767,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z6567,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4034,(R Z7479 u108 108),(R u79 Z658 79)⟩,⟨Z1509,Z5117,Z1509,Z1509⟩,⟨Z2467,(R Z5959 u68 68),Z2467,Z2467⟩,⟨(R u63 Z3233 63),(R Z6716 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R (R Z6877 u68 68) u108 108),(R u1 Z91 1)⟩,⟨(R u79 Z791 79),(R (R Z4555 u38 38) u102 102),(R Z7766 u116 116),(R u79 Z791 79)⟩,⟨Z1821,(R Z5393 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R Z6159 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3635,(R Z7027 u108 108),(R u79 Z335 79)⟩,⟨(R u88 Z1161 88),Z4827,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5663 u38 38) u102 102),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2976,Z6454,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z3817,Z7330,(R u15 Z531 15)⟩,⟨Z1400,Z5007,Z1400,Z1400⟩,⟨Z2300,(R (R Z5793 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6611 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4108,(R Z7609 u116 116),Z693⟩,⟨Z1542,Z5146,Z1542,Z1542⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6006 u68 68),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3254 127),(R Z6739 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3491,Z6900,(R Z165 u20 20)⟩,⟨Z936,(R (R Z4612 u38 38) u102 102),(R Z7849 u116 116),Z936⟩,⟨(R u40 Z1837 40),Z5462,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6260,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3691,Z7070,(R u1 Z411 1)⟩,⟨Z1247,(R (R Z4873 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2135,Z5709,Z2135,Z2135⟩,⟨(R u106 Z3008 106),Z6495,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z579,Z3861,Z7368,Z579⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5025 u38 38) u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2348,(R (R Z5815 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3177,(R Z6664 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z718,Z4174,(R Z7640 u116 116),Z718⟩,⟨(R Z1630 u24 24),Z5169,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6028 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R Z6829 u68 68),(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R Z4307 u86 86),Z7684,(R u79 Z746 79)⟩,⟨(R Z1736 u42 42),(R Z5352 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),Z6079,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3557,Z6960,Z244⟩,⟨(R Z1049 u17 17),Z4710,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z1919 u102 102),Z5607,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,Z6316,Z2859,Z2859⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3735,Z7120,(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1327 90),(R Z4941 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨Z3071,(R Z6551 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z3903,Z7440,(R u15 Z621 15)⟩,⟨Z1491,(R Z5075 u86 86),Z1491,Z1491⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨Z3218,Z6696,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3359,(R (R Z6851 u68 68) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z763 15),Z4498,(R Z7727 u116 116),(R u15 Z763 15)⟩,⟨Z1798,(R Z5376 u86 86),Z1798,Z1798⟩,⟨Z2700,Z6124,Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3596,Z6990,(R (R Z298 u86 86) u102 102)⟩,⟨Z1096,Z4749,Z1096,Z1096⟩,⟨(R Z2028 u104 104),Z5640,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z6414,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3767,(R Z7165 u108 108),(R u106 Z503 106)⟩,⟨Z1367,Z4988,Z1367,Z1367⟩,⟨Z2249,Z5779,Z2249,Z2249⟩,⟨Z3097,Z6578,Z3097,Z3097⟩⟩,⟨⟨Z671,(R Z4058 u86 86),(R Z7483 u116 116),Z671⟩,⟨Z1516,Z5125,Z1516,Z1516⟩,⟨Z2477,(R Z5970 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3238 63),(R Z6721 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z113,Z3441,(R (R Z6881 u68 68) u116 116),Z113⟩,⟨Z810,Z4578,(R (R Z7788 u108 108) u116 116),Z810⟩,⟨(R u40 Z1825 40),(R Z5406 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2753,Z6167,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z344 79),Z3642,(R Z7031 u116 116),(R u79 Z344 79)⟩,⟨Z1171,(R (R Z4850 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),Z6472,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z545 79),Z3829,Z7341,(R u79 Z545 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5011,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2318,(R (R Z5803 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z6619 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z697,Z4118,(R Z7625 u108 108),Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5153,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3498,Z6926,(R u1 Z195 1)⟩,⟨(R u84 Z948 84),(R (R Z4619 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5469,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2808 63),Z6272,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3697,Z7080,(R u1 Z423 1)⟩,⟨(R (R Z1259 u17 17) u26 26),Z4892,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u106 Z2170 106),Z5715,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨Z583,Z3866,Z7393,Z583⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5030,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2364,Z5828,Z2364,Z2364⟩,⟨Z3196,Z6672,Z3196,Z3196⟩⟩,⟨⟨Z722,Z4186,(R Z7647 u108 108),Z722⟩,⟨(R u88 Z1647 88),Z5187,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2546 49),Z6040,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6808 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R Z6817 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4266 u86 86),(R Z7655 u108 108),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6060,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3528,Z6931,(R u1 Z211 1)⟩,⟨Z969,Z4638,Z969,Z969⟩,⟨Z1885,(R (R Z5478 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6282 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3706,Z7108,(R u65 Z440 65)⟩,⟨(R u90 Z1267 90),Z4910,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2181 106),(R (R Z5721 u38 38) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3037 63),Z6526,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,Z3876,Z7422,Z590⟩,⟨Z1452,Z5043,Z1452,Z1452⟩,⟨(R u106 Z2375 106),Z5835,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3201,(R (R Z6679 u108 108) u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R (R Z6836 u68 68) u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4422,Z7695,(R u79 Z751 79)⟩,⟨(R Z1761 u102 102),(R Z5361 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z6088,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3575,Z6971,(R Z269 u38 38)⟩,⟨(R Z1071 u86 86),Z4722,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1978 40),Z5614,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6330 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z489 106),Z3743,Z7126,(R u106 Z489 106)⟩,⟨(R u90 Z1337 90),(R Z4950 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2215,(R (R Z5755 u38 38) u102 102),Z2215,Z2215⟩,⟨Z3082,(R Z6558 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z643,Z3998,(R Z7448 u108 108),Z643⟩,⟨Z1497,(R Z5083 u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5891,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3224,(R Z6706 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R (R Z6860 u68 68) u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z768 15),(R (R Z4518 u38 38) u102 102),Z7732,(R u15 Z768 15)⟩,⟨Z1812,(R Z5381 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6138,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3616,Z6999,(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),(R Z4787 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2038 40),Z5650,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2953 113),(R Z6432 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3794,(R Z7171 u116 116),(R u15 Z517 15)⟩,⟨Z1387,Z4997,Z1387,Z1387⟩,⟨Z2260,Z5785,Z2260,Z2260⟩,⟨(R Z3120 u108 108),Z6588,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z682,Z4082,(R Z7573 u108 108),Z682⟩,⟨Z1529,Z5135,Z1529,Z1529⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5990 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3247 63),(R Z6729 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6889,(R u65 Z130 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26),(R (R Z4600 u38 38) u102 102),(R Z7815 u116 116),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z1830 40),(R Z5414 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2778 u38 38),Z6244,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u40 Z366 40),Z3661,Z7057,(R u40 Z366 40)⟩,⟨(R u88 Z1217 88),Z4864,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),(R (R Z5678 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z2998 90),Z6480,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),Z3847,Z7349,(R u79 Z557 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5017,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2338,(R (R Z5808 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6654 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4146,Z7632,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5159 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6780 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3316,(R Z6821 u68 68),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7665,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6066,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3538,Z6936,(R u65 Z226 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R Z1896 u38 38),Z5501,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6292,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3724,(R Z7113 u108 108),(R u65 Z449 65)⟩,⟨(R u90 Z1315 90),Z4916,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5728,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z612 u68 68),Z3880,Z7430,(R Z612 u68 68)⟩,⟨Z1471,Z5049,Z1471,Z1471⟩,⟨(R u106 Z2381 106),Z5855,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3210,(R Z6684 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3343,(R (R Z6843 u68 68) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4450,(R Z7709 u116 116),(R u79 Z755 79)⟩,⟨Z1783,(R Z5367 u86 86),Z1783,Z1783⟩,⟨Z2658,Z6098,Z2658,Z2658⟩⟩,⟨⟨(R Z273 u38 38),Z3582,(R Z6979 u116 116),(R Z273 u38 38)⟩,⟨(R u18 Z1081 18),Z4733,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1990,(R (R Z5620 u38 38) u102 102),Z1990,Z1990⟩,⟨Z2912,(R Z6339 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z496,Z3756,Z7135,Z496⟩,⟨Z1341,(R (R Z4957 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R (R Z5759 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,Z6563,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4014 u38 38) u102 102),(R Z7458 u116 116),(R u79 Z648 79)⟩,⟨Z1503,Z5089,Z1503,Z1503⟩,⟨Z2454,(R Z5954 u68 68),Z2454,Z2454⟩,⟨Z3228,Z6711,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R (R Z6874 u68 68) u108 108),Z88⟩,⟨(R u79 Z788 79),Z4550,(R (R Z7760 u108 108) u116 116),(R u79 Z788 79)⟩,⟨Z1817,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6152 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3620,Z7007,(R u79 Z328 79)⟩,⟨(R u88 Z1156 88),(R Z4797 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2048 40),Z5660,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2961,Z6444,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),Z3810,Z7305,(R u15 Z525 15)⟩,⟨Z1392,(R (R Z5003 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2264 u42 42),(R (R Z5790 u38 38) u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨Z690,Z4098,(R Z7594 u116 116),Z690⟩,⟨Z1536,(R (R Z5139 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z5996 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6736 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3467,Z6897,(R Z162 u20 20)⟩,⟨Z917,(R (R Z4608 u38 38) u102 102),(R (R Z7846 u108 108) u116 116),Z917⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R Z2800 u102 102),Z6254,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u88 Z393 88),Z3670,(R Z7065 u116 116),(R u88 Z393 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4870 u38 38) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2113 106),Z5704,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z6490,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z569,Z3858,(R Z7357 u108 108),Z569⟩,⟨Z1426,(R (R Z5021 u38 38) u102 102),Z1426,Z1426⟩,⟨Z2344,(R (R Z5812 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z6660,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z4168,Z7637,Z714⟩,⟨(R Z1627 u24 24),(R (R Z5163 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6025 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z6784 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R (R Z6826 u68 68) u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4298 u86 86),(R Z7680 u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5348 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2597 49),Z6071,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3543,(R Z6943 u116 116),(R u65 Z237 65)⟩,⟨Z1038,Z4698,Z1038,Z1038⟩,⟨Z1913,Z5600,Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6310,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z3729,Z7117,Z459⟩,⟨(R u90 Z1321 90),Z4920,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6547,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3884,Z7434,(R (R Z616 u68 68) u108 108)⟩,⟨Z1481,Z5053,Z1481,Z1481⟩,⟨Z2390,Z5863,Z2390,Z2390⟩,⟨Z3214,(R Z6690 u116 116),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3353,(R Z6847 u68 68),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z760 15),Z4470,(R (R Z7724 u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1789,(R Z5372 u86 86),Z1789,Z1789⟩,⟨(R Z2671 u20 20),Z6112,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z295 u102 102),Z3591,(R Z6987 u108 108),(R Z295 u102 102)⟩,⟨(R u18 Z1093 18),(R (R Z4742 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2024 u104 104),Z5628,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),Z6408,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3762,Z7151,(R u106 Z500 106)⟩,⟨Z1356,Z4983,Z1356,Z1356⟩,⟨Z2241,Z5775,Z2241,Z2241⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4038,(R (R Z7480 u108 108) u116 116),(R u79 Z659 79)⟩,⟨Z1510,(R (R Z5118 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u40 Z2468 40),(R Z5960 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3234 63),(R Z6718 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,(R (R Z6878 u68 68) u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z792 79),(R (R Z4556 u38 38) u102 102),(R Z7767 u116 116),(R u79 Z792 79)⟩,⟨Z1822,(R Z5394 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R Z6160 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3637,(R (R Z7028 u108 108) u116 116),(R u79 Z340 79)⟩,⟨(R u88 Z1162 88),Z4828,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5664,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R Z2986 u42 42),Z6456,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,Z7331,(R u79 Z539 79)⟩,⟨Z1401,Z5008,Z1401,Z1401⟩,⟨Z2301,(R (R Z5794 u38 38) u102 102),Z2301,Z2301⟩,⟨(R u63 Z3128 63),(R Z6612 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4110,Z7611,Z694⟩,⟨(R u90 Z1545 90),Z5147,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),(R Z6007 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z6740 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3493,Z6917,(R Z166 u20 20)⟩,⟨Z937,(R (R Z4614 u38 38) u102 102),(R Z7852 u116 116),Z937⟩,⟨Z1838,Z5463,Z1838,Z1838⟩,⟨(R (R Z2804 u86 86) u102 102),Z6262,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3692,Z7071,(R u1 Z414 1)⟩,⟨Z1248,(R (R Z4874 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u106 Z2167 106),Z5712,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u90 Z3009 90),Z6496,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z580,Z3862,(R (R Z7389 u108 108) u116 116),Z580⟩,⟨(R u90 Z1432 90),(R (R Z5026 u38 38) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2351,(R (R Z5816 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3188,Z6668,Z3188,Z3188⟩⟩,⟨⟨Z719,Z4176,Z7641,Z719⟩,⟨(R Z1631 u24 24),Z5170,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z6791 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z6830 u68 68),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4310 u86 86),(R Z7685 u116 116),(R u79 Z747 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5353 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6080,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3559,(R Z6966 u108 108),Z247⟩,⟨Z1063,Z4714,Z1063,Z1063⟩,⟨(R Z1920 u102 102),(R (R Z5608 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,Z6318,Z2860,Z2860⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3737,Z7122,(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1330 90),(R Z4942 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2210,Z5749,Z2210,Z2210⟩,⟨Z3073,(R Z6552 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),Z3927,(R Z7441 u116 116),(R u15 Z622 15)⟩,⟨Z1493,(R Z5077 u86 86),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5869,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,Z6699,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R (R Z6853 u68 68) u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z764 15),Z4500,Z7728,(R u15 Z764 15)⟩,⟨Z1799,(R Z5377 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2701 49),Z6128,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3602,Z6991,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1100 u24 24),(R Z4752 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2029,Z5643,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6416,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z3771,(R Z7166 u108 108),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1369,Z4990,Z1369,Z1369⟩,⟨Z2250,Z5780,Z2250,Z2250⟩,⟨Z3101,Z6579,Z3101,Z3101⟩⟩,⟨⟨Z676,(R Z4059 u86 86),Z7484,Z676⟩,⟨Z1520,Z5127,Z1520,Z1520⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5978 u68 68),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3239 63),(R Z6722 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R (R Z6882 u68 68) u116 116),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4582,(R Z7789 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1826,(R Z5407 u86 86),Z1826,Z1826⟩,⟨Z2768,Z6168,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3644,Z7032,(R u79 Z346 79)⟩,⟨Z1181,Z4857,Z1181,Z1181⟩,⟨Z2096,(R (R Z5672 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2992,(R Z6473 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z3830,Z7343,(R u79 Z550 79)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5012 u38 38) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2319,(R (R Z5804 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,Z4120,(R Z7626 u108 108),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z6746 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3500,(R Z6927 u108 108),(R u1 Z199 1)⟩,⟨(R u84 Z949 84),(R (R Z4620 u38 38) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5472,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u63 Z2811 63),(R Z6274 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3699,Z7081,(R u1 Z424 1)⟩,⟨(R (R Z1260 u17 17) u26 26),Z4899,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u106 Z2171 106),Z5716,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3023 63),(R Z6514 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z585,Z3868,(R Z7395 u116 116),Z585⟩,⟨(R u90 Z1436 90),Z5032,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5830,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3197,(R Z6674 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z723,Z4188,Z7648,Z723⟩,⟨(R u88 Z1649 88),Z5189,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2547 49),Z6042,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6810 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3298 127),(R Z6818 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4267 u86 86),(R Z7657 u116 116),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6062,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3531,Z6933,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4678,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1892 u38 38),(R (R Z5479 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),Z6286,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,Z7109,(R u65 Z441 65)⟩,⟨(R u90 Z1268 90),Z4911,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2182 106),(R (R Z5722 u38 38) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3045 127),Z6531,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z591,Z3877,Z7423,Z591⟩,⟨Z1464,Z5045,Z1464,Z1464⟩,⟨Z2377,Z5836,Z2377,Z2377⟩,⟨Z3202,(R (R Z6680 u108 108) u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,(R Z6837 u68 68),(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4426,Z7696,(R u79 Z752 79)⟩,⟨Z1765,(R Z5362 u86 86),Z1765,Z1765⟩,⟨(R Z2645 u116 116),(R Z6090 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3577,Z6972,(R Z270 u38 38)⟩,⟨(R Z1072 u86 86),Z4726,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1980 40),Z5615,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u88 Z2889 88),(R Z6332 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u90 Z491 90),Z3745,Z7127,(R u90 Z491 90)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4951 u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2229,(R (R Z5756 u38 38) u102 102),Z2229,Z2229⟩,⟨Z3084,(R Z6559 u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z645 79),Z4002,(R Z7450 u116 116),(R u79 Z645 79)⟩,⟨Z1499,(R Z5084 u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5914,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,(R Z6707 u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R Z6862 u68 68),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),(R (R Z4520 u38 38) u102 102),(R Z7736 u108 108),(R u79 Z785 79)⟩,⟨Z1813,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6140,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3617,Z7000,(R u15 Z317 15)⟩,⟨(R Z1151 u24 24),(R Z4788 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2039 40),Z5653,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2955 113),Z6436,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3797,Z7172,(R u15 Z518 15)⟩,⟨Z1388,Z4998,Z1388,Z1388⟩,⟨Z2261,Z5786,Z2261,Z2261⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6590 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z684,Z4084,Z7577,Z684⟩,⟨Z1530,Z5136,Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R Z5991 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6730 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3462,Z6890,(R Z139 u68 68)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z4602 u38 38) u102 102),(R Z7833 u108 108),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u40 Z1831 40),(R Z5415 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2779 u38 38),Z6246,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u40 Z371 40),Z3663,Z7058,(R u40 Z371 40)⟩,⟨(R u88 Z1218 88),Z4866,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,(R (R Z5679 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6482 u116 116),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z562,Z3848,(R Z7350 u116 116),Z562⟩,⟨(R u90 Z1423 90),Z5018,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2339,(R (R Z5809 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z6655 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R (R Z4154 u38 38) u102 102),Z7633,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5160 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6781 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3317,(R Z6823 u68 68),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z739 15),(R (R (R Z4279 u38 38) u86 86) u102 102),(R Z7673 u108 108),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6067,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3539,Z6937,(R u65 Z227 65)⟩,⟨Z1027,Z4692,Z1027,Z1027⟩,⟨Z1897,Z5588,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6300,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3725,Z7114,(R u65 Z450 65)⟩,⟨(R u90 Z1317 90),Z4917,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5729,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6539,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3881,(R Z7431 u116 116),(R (R Z613 u68 68) u108 108)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨Z2384,Z5857,Z2384,Z2384⟩,⟨Z3211,(R Z6686 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3345,(R Z6844 u68 68),Z35⟩,⟨(R u79 Z757 79),Z4458,(R Z7720 u116 116),(R u79 Z757 79)⟩,⟨Z1785,(R Z5369 u86 86),Z1785,Z1785⟩,⟨Z2664,Z6099,Z2664,Z2664⟩⟩,⟨⟨Z275,Z3585,Z6980,Z275⟩,⟨(R u18 Z1082 18),Z4738,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2015,(R (R Z5621 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6344,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3758,Z7136,(R u90 Z497 90)⟩,⟨Z1343,Z4962,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R (R Z5760 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3089,Z6564,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4016 u38 38) u102 102),Z7459,(R u79 Z656 79)⟩,⟨Z1504,(R (R Z5093 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u40 Z2465 40),(R Z5957 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3229,Z6712,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R (R (R Z6875 u68 68) u108 108) u116 116),(R u1 Z89 1)⟩,⟨(R u79 Z789 79),Z4551,(R Z7761 u108 108),(R u79 Z789 79)⟩,⟨Z1818,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6156,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3632,Z7008,(R u79 Z331 79)⟩,⟨(R u88 Z1158 88),(R Z4798 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2049 40),Z5661,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z529 15),Z3811,Z7306,(R u15 Z529 15)⟩,⟨Z1393,Z5004,Z1393,Z1393⟩,⟨(R Z2268 u42 42),(R (R Z5791 u38 38) u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u63 Z3125 63),Z6608,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,Z4100,Z7596,Z691⟩,⟨(R u90 Z1538 90),Z5144,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2515 49),(R Z5998 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6737 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z163,Z3488,(R Z6898 u116 116),Z163⟩,⟨Z934,(R (R Z4610 u38 38) u102 102),(R (R Z7847 u108 108) u116 116),Z934⟩,⟨(R u40 Z1835 40),Z5439,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2801 u86 86),Z6255,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3689,Z7066,(R (R Z401 u68 68) u104 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4871 u38 38) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5707,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u90 Z3006 90),Z6492,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z573,Z3859,Z7360,Z573⟩,⟨Z1427,(R (R Z5023 u38 38) u102 102),Z1427,Z1427⟩,⟨Z2345,(R (R Z5813 u38 38) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6662 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4170,(R Z7638 u108 108),Z716⟩,⟨(R Z1628 u24 24),(R (R Z5164 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6026 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R Z6785 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z6827 u68 68),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z4302 u86 86),(R Z7681 u108 108),(R u79 Z744 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5350 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6072,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3553,Z6944,(R u65 Z238 65)⟩,⟨(R Z1046 u17 17),Z4706,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1917,Z5604,Z1917,Z1917⟩,⟨(R u127 Z2852 127),Z6311,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3730,Z7118,(R Z480 u26 26)⟩,⟨(R u90 Z1324 90),(R Z4939 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6548,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3885,Z7438,(R (R Z617 u68 68) u108 108)⟩,⟨Z1482,Z5054,Z1482,Z1482⟩,⟨(R u106 Z2393 106),Z5864,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3216,(R Z6691 u116 116),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R Z6848 u68 68),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R (R Z4478 u38 38) u102 102),(R Z7725 u108 108),(R u15 Z761 15)⟩,⟨Z1796,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1796,Z1796⟩,⟨(R Z2672 u20 20),Z6120,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3594,Z6988,(R (R Z296 u86 86) u102 102)⟩,⟨(R u18 Z1094 18),Z4745,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2025 u104 104),Z5629,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),Z6410,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z3763,(R Z7163 u108 108),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1364,Z4986,Z1364,Z1364⟩,⟨Z2247,Z5776,Z2247,Z2247⟩,⟨Z3095,Z6570,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),Z4046,(R Z7481 u108 108),(R u79 Z660 79)⟩,⟨Z1514,Z5123,Z1514,Z1514⟩,⟨(R u40 Z2469 40),(R Z5966 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3235 63),(R Z6719 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R Z6879 u68 68),(R u1 Z100 1)⟩,⟨(R u79 Z793 79),Z4568,Z7768,(R u79 Z793 79)⟩,⟨(R u40 Z1823 40),(R Z5404 u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2745 113),Z6164,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3639,(R Z7029 u108 108),(R u79 Z341 79)⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5668,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R Z2987 u26 26),Z6460,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z3826,Z7332,(R u79 Z543 79)⟩,⟨Z1404,Z5009,Z1404,Z1404⟩,⟨Z2303,(R (R Z5795 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3137 63),Z6616,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z695,Z4114,(R Z7623 u108 108),Z695⟩,⟨(R Z1550 u86 86),(R (R Z5148 u38 38) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6008 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3495,Z6921,(R Z167 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4616 u38 38) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5464 u38 38) u102 102),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6264,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3694,Z7072,(R u1 Z415 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z4875 u38 38) u102 102),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u106 Z2168 106),Z5713,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6500,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z581,Z3863,(R Z7390 u108 108),Z581⟩,⟨(R u90 Z1433 90),(R (R Z5027 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2352,Z5824,Z2352,Z2352⟩,⟨Z3194,Z6670,Z3194,Z3194⟩⟩,⟨⟨Z720,Z4178,Z7642,Z720⟩,⟨(R u88 Z1643 88),Z5181,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2544 49),Z6032,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6792 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z6831 u68 68),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4327,Z7687,(R u79 Z748 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2633 113),(R Z6082 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z250,Z3560,(R Z6968 u116 116),Z250⟩,⟨Z1064,Z4716,Z1064,Z1064⟩,⟨(R Z1922 u102 102),Z5609,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u40 Z2865 40),Z6320,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3739,(R Z7123 u108 108),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1333 90),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2211,Z5750,Z2211,Z2211⟩,⟨Z3079,Z6554,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z630 15),Z3971,Z7442,(R u15 Z630 15)⟩,⟨Z1494,(R Z5078 u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5870,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z6700,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3375,(R Z6854 u68 68),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z765 15),Z4502,Z7729,(R u15 Z765 15)⟩,⟨Z1800,(R Z5378 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2705 49),Z6130,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z300,Z3613,Z6992,Z300⟩,⟨Z1129,Z4757,Z1129,Z1129⟩,⟨(R u40 Z2035 40),Z5645,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2946 113),Z6418,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3773,(R Z7167 u116 116),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨Z2251,Z5781,Z2251,Z2251⟩,⟨Z3110,Z6580,Z3110,Z3110⟩⟩,⟨⟨Z677,Z4072,(R Z7486 u116 116),Z677⟩,⟨(R Z1525 u26 26),Z5128,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5980 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z6726 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R Z6883 u68 68),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4590 u38 38) u102 102),(R Z7794 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1827,(R Z5408 u86 86),Z1827,Z1827⟩,⟨Z2775,Z6234,Z2775,Z2775⟩⟩,⟨⟨Z349,Z3645,(R Z7034 u116 116),Z349⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4859 u38 38) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2104 u42 42),(R (R Z5675 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2994 106),(R Z6474 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3832,Z7345,(R u79 Z551 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5013,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2321,(R (R Z5805 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u127 Z3151 127),Z6624,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R Z4126 u86 86),(R Z7627 u116 116),Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6015 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z6747 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3517,Z6928,(R u1 Z200 1)⟩,⟨(R u84 Z950 84),Z4630,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R Z5473 u38 38) u102 102),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6276 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3701,(R Z7104 u116 116),(R u1 Z426 1)⟩,⟨(R u90 Z1262 90),(R Z4905 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2172 106),(R (R Z5717 u38 38) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3024 63),(R Z6516 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,Z3873,(R Z7396 u116 116),Z586⟩,⟨(R u84 Z1437 84),Z5033,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5832,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3198,(R Z6675 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),(R Z4255 u86 86),(R Z7649 u116 116),(R u15 Z726 15)⟩,⟨(R u88 Z1650 88),Z5190,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6043,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3294 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35583 ok35583)
