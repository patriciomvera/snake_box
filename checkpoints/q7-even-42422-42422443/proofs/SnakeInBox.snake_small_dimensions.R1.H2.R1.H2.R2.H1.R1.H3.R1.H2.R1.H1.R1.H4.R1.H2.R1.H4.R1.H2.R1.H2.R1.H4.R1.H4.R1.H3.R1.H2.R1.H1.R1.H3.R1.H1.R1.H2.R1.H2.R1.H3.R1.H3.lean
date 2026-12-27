import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s17066 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116988373152940056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 81371108990996) (lf 101716168335497) (lf 101716168335497)) (node (lf 104576584825608357357961242) (lf 120953527566384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457297)) (node (node (lf 1946296333) (lf 9150359772062875484200) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 120953527591004) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990819) (lf 3359067)) (node (node (lf 3691192343) (lf 1135001672419442732) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 9002857859474782650376) (lf 33539064504349) (lf 33539064504349)) (lf 7852679251) (lf 136350381572148)) (node (node (lf 1269903) (lf 1117015860944044084) (lf 1269903) (lf 1269903)) (node (lf 7315628113) (lf 1098979474081218580) (lf 7315628113) (lf 7315628113)) (lf 16846250203) (lf 963849490866274320))) (node (node (node (lf 2483200005) (lf 7822176177757792567324) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 105014769352746) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241869853) (lf 990907372917112912) (lf 6241869853) (lf 6241869853)) (lf 3522847)) (node (node (lf 3154239495) (lf 1008898681950765096) (lf 3154239495) (lf 3154239495)) (node (lf 1089973376620322978) (lf 6272559592575707807752) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7449927719) (lf 3285391)) (node (node (lf 1946378259) (lf 9298276000423524368428) (lf 1946378259) (lf 1946378259)) (node (lf 103916332482716) (lf 666609713886167052) (lf 103916332482716) (lf 103916332482716)) (lf 139104933028083) (lf 1008885487810838544)) (node (node (lf 15100813469) (lf 1135030259721961544) (lf 15100813469) (lf 15100813469)) (node (lf 5436465169) (lf 801730896981262372) (lf 5436465169) (lf 5436465169)) (lf 1153060609606975708) (lf 1134986279256653840))) (node (node (node (lf 10134560903) (lf 9150359765465805717532) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 120959097602096) (lf 33538124898317) (lf 33538124898317)) (lf 121510733455517) (lf 3162419)) (node (node (lf 82209907429036952849072140) (lf 9298167911833444024360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1396180759362289686) (lf 6936714436824497684488) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 16712016101) (lf 3416479)) (node (node (lf 33537050976269) (lf 963865983540854830) (lf 33537050976269) (lf 33537050976269)) (node (lf 1867988) (lf 76971183046668) (lf 1867988) (lf 1867988)) (lf 16712130775) (lf 756683907067609104)) (node (node (lf 88255274414894044026257412) (lf 990896930509520904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 133605092909203) (lf 846766897147379748) (lf 133605092909203) (lf 133605092909203)) (lf 2105567) (lf 9150566924451595370512))) (node (node (node (lf 92368171745412) (lf 927827290380369948) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915460059277) (lf 1044943978019749958) (lf 103915460059277) (lf 103915460059277)) (lf 1827023) (lf 3162439)) (node (node (lf 1220629) (lf 954857684640104492) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 801715503818473480) (lf 67624059232307) (lf 67624059232307)) (lf 7449927727) (lf 774708756574732316)) (node (node (lf 8117288054694580748428) (lf 9150548926545760272430) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 1098955282677858316) (lf 57729259986953) (lf 57729259986953)) (lf 17249018089) (lf 9150359758868735950864)) (node (node (lf 8486285992611741450374) (lf 1004423672578670604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12618104422856248672278) (lf 990889780730806320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105597) (lf 783720896249823256)))) (node (node (node (node (lf 1335429) (lf 113254932742168) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 860285396368900132) (lf 128104447385737) (lf 128104447385737)) (node (lf 9224371956933029675210) (lf 990889780731052082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461)) (node (node (lf 95117487743115) (lf 9297942731852075089960) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288703017) (lf 127556167499880) (lf 3288703017) (lf 3288703017)) (lf 7047258149) (lf 3375457)) (node (node (lf 12282159251) (lf 9298086849239174463532) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 8117477194329896861704) (lf 8389107765) (lf 8389107765)) (lf 16443662515) (lf 123156241842248)) (node (node (lf 8191210140627507527822) (lf 1116992771199664182) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1495245659191197708) (lf 9003001981259928535060) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 70926889558125) (lf 819734301850910736))) (node (node (node (lf 11074117765) (lf 9150341751067296202780) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810658) (lf 990896932791222314) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 53332555767837) (lf 3309861)) (node (node (lf 11745239183) (lf 8043735271623384268840) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834789) (lf 6936642379230459625480) (lf 33538661834789) (lf 33538661834789)) (lf 15638257863) (lf 3309941)) (node (node (lf 6107127819) (lf 927837185984856110) (lf 6107127819) (lf 6107127819)) (node (lf 138551150084252) (lf 828752500785184780) (lf 138551150084252) (lf 138551150084252)) (lf 139104664461525) (lf 6346382602065745772560)) (node (node (lf 319523) (lf 860264503768612872) (lf 319523) (lf 319523)) (node (lf 6510223433) (lf 990882084149395492) (lf 6510223433) (lf 6510223433)) (lf 1139548161054572732) (lf 9150512881256066826256))) (node (node (node (lf 11208417415) (lf 7600842270470639566876) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 134153237332016) (lf 26941055082509) (lf 26941055082509)) (lf 139103322218653) (lf 3424567)) (node (node (lf 720655664502898824) (lf 6862972516317008347180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 8117306057544056471560) (lf 135802102669479) (lf 135802102669479)) (lf 1925227) (lf 3359103)) (node (node (lf 85835946946058649289785356) (lf 1135002771931070510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15302557828) (lf 9002812825677532119052) (lf 15302557828) (lf 15302557828)) (lf 16577650871) (lf 9150341744470226436112)) (node (node (lf 8412490009117514285188) (lf 1098983321566609416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135158293) (lf 990882085223497764) (lf 64327135158293) (lf 64327135158293)) (lf 2056383) (lf 9298275985030361579536))) (node (node (node (lf 5033271307) (lf 9298140883638609985564) (lf 5033271307) (lf 5033271307)) (node (lf 95119165653132) (lf 122609103372362) (lf 95119165653132) (lf 95119165653132)) (lf 106390194929471084095471648) (lf 3391821)) (node (node (lf 29138736029701) (lf 1116987273641361452) (lf 29138736029701) (lf 29138736029701)) (node (lf 103916399583387) (lf 990866690986606600) (lf 103916399583387) (lf 103916399583387)) (lf 1958095) (lf 783720904101576748)) (node (node (lf 8117414157133615890572) (lf 9150593962542034059310) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6107553867) (lf 7453250299084138692628) (lf 6107553867) (lf 6107553867)) (lf 9445854497302812360888) (lf 7600842263873569800208)) (node (node (lf 26940786663461) (lf 122604942622732) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798001593970114710) (lf 127555697705008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371) (lf 927836086473162776)))) (node (node (node (node (lf 1335435) (lf 1117005965339246616) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 990896932388569124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9224371956382669815962) (lf 1098981675520393276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490073)) (node (node (lf 95118293049477) (lf 1116985074618105896) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 5460866824533992112136) (lf 32439284441139) (lf 32439284441139)) (lf 16443580645) (lf 3490145)) (node (node (lf 14429905047) (lf 9298113870836938735660) (lf 14429905047) (lf 14429905047)) (node (lf 33538661785629) (lf 1044909887320621064) (lf 33538661785629) (lf 33538661785629)) (lf 9224480056519836713138) (lf 774698303697911824)) (node (node (lf 6509830173) (lf 9150512904345811009594) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 747687703466000420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852675792889672658288700) (lf 8264979093723850162192))) (node (node (node (lf 1351813) (lf 6715389547731715719196) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 105015306240048) (lf 1417261) (lf 1417261)) (lf 8389369941) (lf 3309863)) (node (node (lf 13892706439) (lf 8043744278822639026216) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 8559955857719852957704) (lf 64324987412501) (lf 64324987412501)) (lf 16577781927) (lf 3424633)) (node (node (lf 14698127515) (lf 1116988373152989230) (lf 14698127515) (lf 14698127515)) (node (lf 175925887369248) (lf 738667311950757900) (lf 175925887369248) (lf 175925887369248)) (lf 1135043461982748884) (lf 702640711539064848)) (node (node (lf 1368227) (lf 1004384089891045384) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 828760198977306660) (lf 1728595) (lf 1728595)) (lf 1056879) (lf 8265096187314162008080))) (node (node (node (lf 40133852274697) (lf 9150368772665060474908) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 990896933328093234) (lf 59926672416781) (lf 59926672416781)) (lf 1135030266232471708) (lf 3350935)) (node (node (lf 87970662154376) (lf 7895990184446622285868) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651925142) (lf 747672308155727880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040943819) (lf 774708755769425936)) (node (node (lf 85837127663781805736230924) (lf 9150512897748741242926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 1098979473544347660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1693423836756623464) (lf 6715389541134645952528)) (node (node (lf 56627600613383) (lf 860280996711710732) (lf 56627600613383) (lf 56627600613383)) (node (lf 1810645) (lf 990883183661023270) (lf 1810645) (lf 1810645)) (lf 9445859000902036996286) (lf 85766739034136))) (node (node (node (lf 13624254603) (lf 6715389554328785485864) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842871013457934) (lf 7248535632) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1892581) (lf 3490127)) (node (node (lf 83418980840616371454885892) (lf 9297978762848117375020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 8117369107938839773192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040714415) (lf 954857689941966892)) (node (node (lf 221199) (lf 1116994970222805044) (lf 221199) (lf 221199)) (node (lf 128656686538890) (lf 81369229557780) (lf 128656686538890) (lf 128656686538890)) (lf 8255332411) (lf 8264925050528321617936)) (node (node (lf 57727649128487) (lf 105013292957716) (lf 57727649128487) (lf 57727649128487)) (node (lf 16711950549) (lf 990895278289027120) (lf 16711950549) (lf 16711950549)) (lf 3293443) (lf 1008900880973791256)))) (node (node (node (node (lf 1409359877) (lf 6346436651858344083484) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 90167202013220) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332555816989) (lf 990895278289190972) (lf 53332555816989) (lf 53332555816989)) (lf 3490077)) (node (node (lf 1171471) (lf 9150422822457658785832) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 6936606350433440595976) (lf 133603213631667) (lf 133603213631667)) (lf 1876133) (lf 3228003)) (node (node (lf 1261021641035644936) (lf 8265123224305089069100) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399599773) (lf 1044909887589253128) (lf 103916399599773) (lf 103916399599773)) (lf 66528305913909) (lf 927820693310210064)) (node (node (lf 270353) (lf 1008919572671742024) (lf 270353) (lf 270353)) (node (lf 1071978770998018190) (lf 828755800930730020) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139105067049149) (lf 963849490866438160))) (node (node (node (lf 4764852231) (lf 7822194192156302082076) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 111063492804656) (lf 59926672416811) (lf 59926672416811)) (lf 123709890978005) (lf 3326251)) (node (node (lf 44531361882121) (lf 8265123222106065813544) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 6272631650169745866760) (lf 64324987297813) (lf 64324987297813)) (lf 13282196222757368004648) (lf 3187075)) (node (node (lf 14698373275) (lf 8264979110216524578862) (lf 14698373275) (lf 14698373275)) (node (lf 175930450772000) (lf 765688909715030028) (lf 175930450772000) (lf 175930450772000)) (lf 8121147479) (lf 9297861653864642740240)) (node (node (lf 88253503491431971867082756) (lf 860285394489851912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410953392339) (lf 1044936279626416164) (lf 120410953392339) (lf 120410953392339)) (lf 14093889000144529899614) (lf 8265105194513416765456))) (node (node (node (lf 92918464454791) (lf 1116978477548339228) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 1098983324385181746) (lf 59927477723149) (lf 59927477723149)) (lf 778319) (lf 3473729)) (node (node (lf 5570453523) (lf 819749693805723692) (lf 5570453523) (lf 5570453523)) (node (lf 16644513974) (lf 9002758780282980319240) (lf 16644513974) (lf 16644513974)) (lf 15772246187) (lf 1134996725959720976)) (node (node (lf 121508719763613) (lf 9150539919346505515054) (lf 121508719763613) (lf 121508719763613)) (node (lf 126457663250566) (lf 8117477196528920117260) (lf 126457663250566) (lf 126457663250566)) (lf 16712130745) (lf 7822194185559232315408)) (node (node (lf 100617059377319) (lf 909832137485139980) (lf 100617059377319) (lf 100617059377319)) (node (lf 1745045) (lf 101166479147050) (lf 1745045) (lf 1745045)) (lf 8658034785) (lf 981877083783626776))) (node (node (node (lf 13624500363) (lf 7822194198753371848744) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 115455969452114) (lf 131403384971407) (lf 131403384971407)) (lf 1925351) (lf 3342675)) (node (node (lf 116558232961156) (lf 9297996777246626889772) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124085) (lf 1098979473275912200) (lf 4094124085) (lf 4094124085)) (lf 2097390) (lf 1135001675037114412)) (node (node (lf 1319063) (lf 1117009263874179124) (lf 1319063) (lf 1319063)) (node (lf 5436432397) (lf 828760197903564820) (lf 5436432397) (lf 5436432397)) (lf 16980599003) (lf 837748699420852240)) (node (node (lf 57727112224777) (lf 1004413777510744084) (lf 57727112224777) (lf 57727112224777)) (node (lf 16644833492) (lf 120952453726256) (lf 16644833492) (lf 16644833492)) (lf 3211529) (lf 837765192095219736))))) (node (node (node (node (node (lf 1106053) (lf 1135002771930857496) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 122605479493652) (lf 128105521160359) (lf 128105521160359)) (node (lf 104576584825608357357895706) (lf 134148204101680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490065)) (node (node (lf 3020038157) (lf 9297933724652820332584) (lf 3020038157) (lf 3020038157)) (node (lf 3288719405) (lf 122610311331932) (lf 3288719405) (lf 3288719405)) (lf 1089999768121016482) (lf 3391835)) (node (node (lf 5838675991) (lf 7822347323339725979692) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 7453376393276635529224) (lf 68723570860085) (lf 68723570860085)) (lf 7852679219) (lf 927841589735833654)) (node (node (lf 1564827) (lf 1135030259721961524) (lf 1564827) (lf 1564827)) (node (lf 6241787917) (lf 9002857866071852417044) (lf 6241787917) (lf 6241787917)) (lf 16846250171) (lf 1008885487811067920))) (node (node (node (lf 10000343173) (lf 7895963154052764991516) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 860285396771553322) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725718605853) (lf 120953527566416) (lf 68725718605853) (lf 68725718605853)) (lf 3178789)) (node (node (lf 5301985295) (lf 1116985074618269736) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 666607514862911496) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6912794663) (lf 3482023)) (node (node (lf 3959660571) (lf 819750793317351470) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198956) (lf 9002677717688710758412) (lf 138551150198956) (lf 138551150198956)) (lf 139104664576213) (lf 1116971880478343184)) (node (node (lf 15100813457) (lf 9150593986731289870426) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412361) (lf 101166076002340) (lf 53331750412361) (lf 53331750412361)) (lf 1153060609606975676) (lf 7822347307946563190800))) (node (node (node (lf 11208302727) (lf 9297933718055750565916) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 122610311200816) (lf 59927477723179) (lf 59927477723179)) (lf 139103053766813) (lf 3195187)) (node (node (lf 82209907429036952849072136) (lf 9298275998224501112872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1396180759362191382) (lf 7305649318299359805448) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 15638241449) (lf 3441021)) (node (node (lf 51129237020685) (lf 981880382318772270) (lf 51129237020685) (lf 51129237020685)) (node (lf 1736836) (lf 990868890009862156) (lf 1736836) (lf 1736836)) (lf 16712130743) (lf 7600815242275805528080)) (node (node (lf 95119098552453) (lf 1004423672310235144) (lf 95119098552453) (lf 95119098552453)) (node (lf 1089990970819895442) (lf 990882084149657636) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 2105535) (lf 9298140877041540218896))) (node (node (node (lf 92368641532038) (lf 1008892084880998428) (lf 92368641532038) (lf 92368641532038)) (node (lf 103915460010125) (lf 108864469827654) (lf 103915460010125) (lf 103915460010125)) (lf 1843297) (lf 3293511)) (node (node (lf 46730922074131) (lf 963864884029063212) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104750433446281242) (lf 101164196954120) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7449731119) (lf 783712100156727324)) (node (node (lf 8117414157133615939732) (lf 9298122879135705120814) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12101532530700077023240) (lf 738671705970737172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 141303956185273) (lf 9297933711458680799248)) (node (node (lf 8486322021408760414342) (lf 1044940126306500620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248573974) (lf 1044932977064558640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050849) (lf 94561490010136)))) (node (node (node (node (lf 1138823) (lf 123151745351704) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 891817740586237988) (lf 128105521160329) (lf 128105521160329)) (node (lf 8191345281055680184474) (lf 9003056040948131495986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385)) (node (node (lf 86321394720901) (lf 837761893560385576) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 1099005865245966440) (lf 3288702993) (lf 3288702993)) (lf 7852630117) (lf 3408225)) (node (node (lf 14429642899) (lf 8043735273822407524396) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 909801898767892488) (lf 4094009373) (lf 4094009373)) (lf 16577880243) (lf 1117005968225271886)) (node (node (lf 2214830105) (lf 7896134305132256542774) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285802479628) (lf 9003056024455457079316) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 68727329366109) (lf 9297978747454954586128))) (node (node (node (lf 1155205) (lf 9297915703657241051164) (lf 1155205) (lf 1155205)) (node (lf 8633859947400709554314) (lf 1044940128319766570) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8389402717) (lf 3326245)) (node (node (lf 13892722831) (lf 8265096200508301541416) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 7305577260705321746440) (lf 64325524299827) (lf 64325524299827)) (lf 15638257831) (lf 3342709)) (node (node (lf 6107389979) (lf 954858784151732270) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 6936714439023520940044) (lf 1564859) (lf 1564859)) (lf 1135043461982863588) (lf 6420169578360718196752)) (node (node (lf 352291) (lf 630578720997998600) (lf 352291) (lf 352291)) (node (lf 5436416017) (lf 1044925280483147812) (lf 5436416017) (lf 5436416017)) (lf 1153060609204125884) (lf 9298086833846011674640))) (node (node (node (lf 13356032135) (lf 7822203199355556839452) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 891817741525762098) (lf 59926672416805) (lf 59926672416805)) (lf 139103053717661) (lf 3522871)) (node (node (lf 79724123619464) (lf 783720897994670124) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 8560027915313891016712) (lf 135802102669463) (lf 135802102669463)) (lf 7315742795) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 7822347324439237607470) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 101164465651724) (lf 1630279) (lf 1630279)) (lf 2039929) (lf 9297915697060171284496)) (node (node (lf 1026913085091496068) (lf 1099000913752653832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 64327672045589) (lf 9003056033251550101540) (lf 64327672045589) (lf 64327672045589)) (lf 2023663) (lf 756690501989793816))) (node (node (node (lf 5033517067) (lf 9298167905236374257692) (lf 5033517067) (lf 5033517067)) (node (lf 103365704237196) (lf 115455096930384) (lf 103365704237196) (lf 103365704237196)) (lf 12987084341976450596896) (lf 3359055)) (node (node (lf 46732801155093) (lf 1135001672419278892) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393259) (lf 1044909887320358920) (lf 138001394393259) (lf 138001394393259)) (lf 1958063) (lf 94568939159596)) (node (node (lf 270363) (lf 9298167915131978907694) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 801722100888240148) (lf 129207314800843) (lf 129207314800843)) (lf 2056315) (lf 7822203192758487072784)) (node (node (lf 22542605918217) (lf 1098955282677751820) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101255893) (lf 12348915760) (lf 15101255893) (lf 15101255893)) (lf 3187075) (lf 954857684640038936)))) (node (node (node (node (lf 729663413244969092) (lf 1008926169741606936) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044936279962468488) (lf 1004423674189283364) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810525) (lf 1098989372101787722) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 774698310208405636) (lf 1134999473396023336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 63225878437907) (lf 6051162634893771505672) (lf 63225878437907) (lf 63225878437907)) (lf 1908965) (lf 3514795)) (node (node (lf 963870385950048390) (lf 8043744281021662281772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810925) (lf 74774039101448) (lf 68723570810925) (lf 68723570810925)) (lf 2007157) (lf 783705503086870544)) (node (node (lf 2214797329) (lf 9150593969139103825978) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 8117315080136474017828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792889672121417788) (lf 9297996761853464100880))) (node (node (node (lf 1105927) (lf 6862963500321660567580) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 12819300400) (lf 26941055131685) (lf 26941055131685)) (lf 6241820701) (lf 3162411)) (node (node (lf 13892968591) (lf 8265105207707556298792) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 666607518889443336) (lf 33538661720085) (lf 33538661720085)) (lf 15503777959) (lf 3449251)) (node (node (lf 12550627475) (lf 1135002771930906670) (lf 12550627475) (lf 12550627475)) (node (lf 175930450870320) (lf 9002749775282748817420) (lf 175930450870320) (lf 175930450870320)) (lf 2023543) (lf 7600761199080276983824)) (node (node (lf 1400995) (lf 860277697908342792) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 8560090981101837107236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1007735) (lf 9150539902853831098384))) (node (node (node (lf 40134926016521) (lf 9297942725255005323292) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 1004423675128807474) (lf 33538124849165) (lf 33538124849165)) (lf 794719) (lf 3375425)) (node (node (lf 3422724115) (lf 8264925065921484406828) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 747672310303211528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943787) (lf 783715955024183312)) (node (node (lf 103914386186381) (lf 9298086850338686091310) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 846753701128798220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1693423836756607080) (lf 6862963493724590800912)) (node (node (lf 56628003266567) (lf 105012756086796) (lf 56628003266567) (lf 56628003266567)) (node (lf 16443482325) (lf 1044926379994775590) (lf 16443482325) (lf 16443482325)) (lf 8658067577) (lf 1116978477548142616))) (node (node (node (lf 11476787339) (lf 6862963506918730334248) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842320922066958) (lf 134148203995216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1925349) (lf 3539279)) (node (node (lf 117108525670547) (lf 7600896322462261133356) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 9002812823478508863496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 17181819112) (lf 963864889196724268)) (node (node (lf 188431) (lf 1135009369000722484) (lf 188431) (lf 188431)) (node (lf 128657491845258) (lf 990873288056373268) (lf 128657491845258) (lf 128657491845258)) (lf 8255135803) (lf 9150368766067990708240)) (node (node (lf 57727112241161) (lf 860285395295158292) (lf 57727112241161) (lf 57727112241161)) (node (lf 15034138836) (lf 103361341259824) (lf 15034138836) (lf 15034138836)) (lf 3408135) (lf 1116987273641295896)))) (node (node (node (node (lf 2483101701) (lf 6420223628153316507676) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1098983323445657636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241869909) (lf 103361341423676) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 3154255887) (lf 9297996775047603634216) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 8117197971152999383048) (lf 133602945163411) (lf 133602945163411)) (lf 1892455) (lf 3309923)) (node (node (lf 1261025489527685128) (lf 9150566939844758159404) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 139100906021037) (lf 9003056017858387312648) (lf 139100906021037) (lf 139100906021037)) (lf 68727329169461) (lf 954842291477086224)) (node (node (lf 6509830161) (lf 1117005965339246664) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 6936741473815424745508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141304224719037) (lf 981863889644355600))) (node (node (node (lf 4765048839) (lf 7895981168451274506268) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898341) (lf 12818448432) (lf 33538124898341) (lf 33538124898341)) (lf 139103322218715) (lf 3391789)) (node (node (lf 44533509398541) (lf 9150566937645734903848) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950764785684) (lf 738665108900970504) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 13282128667113555558440) (lf 3219847)) (node (node (lf 1286173) (lf 9150422825756193669166) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 101164465389580) (lf 581699) (lf 581699)) (lf 8121147447) (lf 6346436645261274316816)) (node (node (lf 88255274414894044227608610) (lf 891817738707189768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 133605092925651) (lf 101166076493860) (lf 133605092925651) (lf 133605092925651)) (lf 2105595) (lf 9150548910053085855760))) (node (node (node (lf 92918464454789) (lf 1134992876326256668) (lf 92918464454789) (lf 92918464454789)) (node (lf 90671650296583557193433100) (lf 909835989198389318) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1843423) (lf 3506497)) (node (node (lf 12013707411) (lf 837764092583641132) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 8117333079141820743688) (lf 136351858475176) (lf 136351858475176)) (lf 8389501029) (lf 94568939094040)) (node (node (lf 121508719730837) (lf 9298113871936450363438) (lf 121508719730837) (lf 121508719730837)) (node (lf 126458200121478) (lf 990868890010124300) (lf 126458200121478) (lf 126458200121478)) (lf 16712114409) (lf 7895981161854204739600)) (node (node (lf 100616656707719) (lf 1004413776973873164) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443482325) (lf 846770193803214890) (lf 16443482325) (lf 16443482325)) (lf 1056889) (lf 1008898681950502936))) (node (node (node (lf 1155085) (lf 7895981175048344272936) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 1098993770618060882) (lf 855780147877691534) (lf 855780147877691534)) (lf 1990887) (lf 3359063)) (node (node (lf 116558702747780) (lf 927836086473392172) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124077) (lf 846751502105542664) (lf 4094124077) (lf 4094124077)) (lf 17181819112) (lf 837765199141748782)) (node (node (lf 1319055) (lf 1008926169741606964) (lf 1319055) (lf 1319055)) (node (lf 7315628107) (lf 8560090972305744085012) (lf 7315628107) (lf 7315628107)) (lf 16980598971) (lf 79169669464080)) (node (node (lf 57727649128457) (lf 81370236452884) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794139) (lf 127550328799280) (lf 1794139) (lf 1794139)) (lf 3375377) (lf 95662343831576))))) (node (node (node (node (node (lf 1138821) (lf 4832264216) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 860280998322323492) (lf 128104447402121) (lf 128104447402121)) (node (lf 104576584825607806998102042) (lf 846777896961278002) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178773)) (node (node (lf 3020136461) (lf 783718698971414568) (lf 3020136461) (lf 3020136461)) (node (lf 3288719401) (lf 1098999263142862940) (lf 3288719401) (lf 3288719401)) (lf 1876069) (lf 3490139)) (node (node (lf 5838659591) (lf 8265069181109560524844) (lf 5838659591) (lf 5838659591)) (node (lf 4094074925) (lf 8117459179931387346952) (lf 4094074925) (lf 4094074925)) (lf 7718199347) (lf 1008906383028650038)) (node (node (lf 1237135) (lf 1135043453861691444) (lf 1237135) (lf 1237135)) (node (lf 7315529741) (lf 909808493958610964) (lf 7315529741) (lf 7315529741)) (lf 16846119099) (lf 1116971880478572560))) (node (node (node (lf 11074084997) (lf 8043537106642709839900) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 891817740988891178) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510321749) (lf 1098999263142838352) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 9731956875) (lf 8265069178910537269288) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 6567707497755597504520) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16040927463) (lf 3178869)) (node (node (lf 6107144219) (lf 837765192095268910) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 6272631652368769122316) (lf 138551150198940) (lf 138551150198940)) (lf 139104933028069) (lf 1134986279256260624)) (node (node (lf 123156108116112) (lf 9298167939321234718810) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535523123217) (lf 846766893926055972) (lf 44535523123217) (lf 44535523123217)) (lf 9445872513900345000124) (lf 7896134284241535614992))) (node (node (node (lf 13355786375) (lf 783712100559470620) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 127556167467056) (lf 59926403964941) (lf 59926403964941)) (lf 139103322218709) (lf 3424565)) (node (node (lf 79724190736521) (lf 783720896652492844) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 7453223270889304653832) (lf 101717107957927) (lf 101717107957927)) (lf 16712016041) (lf 3506557)) (node (node (lf 51131384569877) (lf 1008901980485648430) (lf 51131384569877) (lf 51131384569877)) (node (lf 1867908) (lf 76973062094860) (lf 1867908) (lf 1867908)) (lf 16577880247) (lf 8043537100045640073232)) (node (node (lf 125905692598437) (lf 1044940126038065160) (lf 125905692598437) (lf 125905692598437)) (node (lf 1089990970954113170) (lf 1044925280483409956) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2056439) (lf 9150593946049359642640))) (node (node (node (lf 92368641532036) (lf 1134992876326420508) (lf 92368641532036) (lf 92368641532036)) (node (lf 846771849111306380) (lf 1004423676739420234) (lf 846771849111306380) (lf 846771849111306380)) (lf 12986944728738600452128) (lf 3424585)) (node (node (lf 29139004497941) (lf 981879282806980652) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104750433446215706) (lf 846751500763267080) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1958123) (lf 783715955829489692)) (node (node (lf 8117414157133615939724) (lf 8265123225404600696878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477237857751474184) (lf 828752501322055700) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 17249018041) (lf 783705503489703952)) (node (node (lf 8486322024707295297670) (lf 1044912086343999500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134471) (lf 1098976173398310960) (lf 14430134471) (lf 14430134471)) (lf 2105593) (lf 819749693805658136)))) (node (node (node (node (lf 1204359) (lf 136347495497752) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 909832139095752740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9224371956933029675162) (lf 1098976173398786098) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537)) (node (node (lf 95117487743109) (lf 981877083783725096) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 134153237332076) (lf 3288670225) (lf 3288670225)) (lf 7315693605) (lf 3440993)) (node (node (lf 12282159239) (lf 8265096202707324796972) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 9002920909869565952008) (lf 8389107757) (lf 8389107757)) (lf 16846315699) (lf 1117015863829921888)) (node (node (lf 2214830097) (lf 8265105215404137693238) (lf 2214830097) (lf 2214830097)) (node (lf 1495254456089575436) (lf 1098959680724369428) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 68727329366077) (lf 837748700360425488))) (node (node (node (lf 11074183301) (lf 6420241642551826022428) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 105014769844266) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510321693) (lf 3162407)) (node (node (lf 11745222795) (lf 9150539916047970631720) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 7453151213295266594824) (lf 29140480991253) (lf 29140480991253)) (lf 16040911047) (lf 3252619)) (node (node (lf 10537361547) (lf 963865983540690990) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 738667310071709708) (lf 1564855) (lf 1564855)) (lf 1135043461982863572) (lf 702640710196887568)) (node (node (lf 417827) (lf 860268901815189512) (lf 417827) (lf 417827)) (node (lf 6510223377) (lf 90167201628196) (lf 6510223377) (lf 6510223377)) (lf 1056891) (lf 7896161305839299887120))) (node (node (node (lf 1122313) (lf 8043564128240474112028) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 909832140035276850) (lf 33538393350157) (lf 33538393350157)) (lf 1135030266232520860) (lf 3359035)) (node (node (lf 87970662170764) (lf 7600842279266732589100) (lf 87970662170764) (lf 87970662170764)) (node (lf 135801968418983) (lf 738665112927502344) (lf 135801968418983) (lf 135801968418983)) (lf 7315742763) (lf 3408255)) (node (node (lf 85837127663781805736280076) (lf 8043708253324154880046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1044936278015803404) (lf 47834058006599) (lf 47834058006599)) (lf 1693423836756623476) (lf 6420241635954756255760)) (node (node (lf 1026915284114751620) (lf 860268902083624972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 1098968476817391652) (lf 1745107) (lf 1745107)) (lf 1958111) (lf 774704900767711256))) (node (node (node (lf 9597722763) (lf 6420241649148895789096) (lf 9597722763) (lf 9597722763)) (node (lf 103365704188044) (lf 120952655151184) (lf 103365704188044) (lf 103365704188044)) (lf 1153045214564941984) (lf 3408207)) (node (node (lf 46732801187861) (lf 7600878308063751618604) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010609527555859234970) (lf 74774038839304) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943823) (lf 819749701120606252)) (node (node (lf 270359) (lf 9298276001523035996206) (lf 270359) (lf 270359)) (node (lf 128657491869899) (lf 101165002260500) (lf 128657491869899) (lf 128657491869899)) (lf 8389615707) (lf 7895990169053459496976)) (node (node (lf 57727112241189) (lf 860277698713649172) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711868629) (lf 134152767569968) (lf 16711868629) (lf 16711868629)) (lf 3219847) (lf 963864884028997656)))) (node (node (node (node (lf 1089541) (lf 1117015860944044056) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 1044940127917113380) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510321755) (lf 134152767570028) (lf 6510321755) (lf 6510321755)) (lf 3375389)) (node (node (lf 774704907479523466) (lf 8043618178033072422952) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031301390908245950482) (lf 630578717843881992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15638241445) (lf 3539297)) (node (node (lf 10330320810210796666888) (lf 8265105209906579554348) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570810909) (lf 990866692060708872) (lf 68723570810909) (lf 68723570810909)) (lf 68727597867093) (lf 79168327057424)) (node (node (lf 270361) (lf 9298167921729048674362) (lf 270361) (lf 270361)) (node (lf 1071978770998051014) (lf 8560036937906308562980) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 114852675792886373586534460) (lf 927820693310603280))) (node (node (node (lf 2617319431) (lf 774704902646890524) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 105015977410608) (lf 33538393350187) (lf 33538393350187)) (lf 68725718556701) (lf 3244331)) (node (node (lf 1187857) (lf 9150548923247225389096) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 9002677715489687502856) (lf 64325524299813) (lf 64325524299813)) (lf 1908841) (lf 3506553)) (node (node (lf 12550627467) (lf 8264961095818015064110) (lf 12550627467) (lf 12550627467)) (node (lf 175930450870304) (lf 765688905688498188) (lf 175930450870304) (lf 175930450870304)) (lf 8121147507) (lf 8264843985735028801552)) (node (node (lf 1466531) (lf 860280996443275272) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 846777896021753892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007727) (lf 9298113855443775946768))) (node (node (node (lf 40134926082057) (lf 837755296490618908) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 1044940128856637490) (lf 59927477723173) (lf 59927477723173)) (lf 778331) (lf 3408193)) (node (node (lf 5570207763) (lf 9150368781461153497132) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 8117315064743311228936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846250187) (lf 89619861766160)) (node (node (lf 121508719730843) (lf 8043735274921919152174) (lf 121508719730843) (lf 121508719730843)) (node (lf 126458200178887) (lf 846753703007846412) (lf 126458200178887) (lf 126458200178887)) (lf 16712130793) (lf 774698305577123856)) (node (node (lf 88859811084653856798556166) (lf 860285394758287372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832803989) (lf 93463857463338) (lf 14832803989) (lf 14832803989)) (lf 8658067553) (lf 774711497837576216))) (node (node (node (lf 13624270987) (lf 774711499716657192) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1004423677276291154) (lf 96218744414351) (lf 96218744414351)) (lf 1990885) (lf 3162451)) (node (node (lf 117108525670533) (lf 8043618180232095678508) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 101164197216264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17181819112) (lf 1008900885470511148)) (node (node (lf 10551960966120767406094) (lf 136347495497780) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173398212746) (lf 81371108605972) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980599027) (lf 9297942718657935556624)) (node (node (lf 26940786647049) (lf 891817739512496148) (lf 26940786647049) (lf 26940786647049)) (node (lf 16644751572) (lf 111056043720752) (lf 16644751572) (lf 16644751572)) (lf 3457287) (lf 1135001672419213336)))) (node (node (node (node (lf 1409392645) (lf 756690504137375772) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 105015709843494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398294557) (lf 909835981749305414) (lf 51133398294557) (lf 51133398294557)) (lf 3359007)) (node (node (lf 5301739535) (lf 927833887450136616) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 6051198663690790535176) (lf 133603213598867) (lf 133603213598867)) (lf 7047274567) (lf 3342691)) (node (node (lf 1261025489527668744) (lf 9150593961442522431532) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 139100906021021) (lf 1098953083654602760) (lf 139100906021021) (lf 139100906021021)) (lf 112434528969722038816768052) (lf 963849490866044944)) (node (node (lf 794657) (lf 1135020364117164104) (lf 794657) (lf 794657)) (node (lf 5436465225) (lf 765702101975515172) (lf 5436465225) (lf 5436465225)) (lf 141304224522429) (lf 1008885487811231760))) (node (node (node (lf 79187223900077411688054791) (lf 8043555121041219354652) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 24741897609229) (lf 14965932080) (lf 24741897609229) (lf 24741897609229)) (lf 123709890977949) (lf 3359023)) (node (node (lf 44533509398537) (lf 9298140890235679752232) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950764670996) (lf 6567779555349635563528) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 16712016103) (lf 3375485)) (node (node (lf 15944730714125) (lf 9297996778346138517550) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 846753699786522636) (lf 614467) (lf 614467)) (lf 7986798679) (lf 6420223621556246741008)) (node (node (lf 88255274378863047984037892) (lf 909832137216704520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605361361107) (lf 1098979475154960420) (lf 133605361361107) (lf 133605361361107)) (lf 2105591) (lf 9298122862643030704144))) (node (node (node (lf 756683911430455428) (lf 8264979100320919928860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90673421238059478307651620) (lf 990900782491205702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1827035) (lf 3522881)) (node (node (lf 12013723795) (lf 94562832252972) (lf 12013723795) (lf 12013723795)) (node (lf 16644513960) (lf 765686710691774472) (lf 16644513960) (lf 16644513960)) (lf 8389500973) (lf 123156241842200)) (node (node (lf 121508719730829) (lf 8043744282121173909550) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442438) (lf 76973062357004) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 136905641238713) (lf 8043555114444149587984)) (node (node (lf 6715398561535624495238) (lf 76972189941772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443416725) (lf 846770195682263082) (lf 16443416725) (lf 16443416725)) (lf 1056865) (lf 1116985074618007576))) (node (node (node (lf 1946263563) (lf 8043555127638289121320) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260774) (lf 1044956072647655516) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990891) (lf 3424599)) (node (node (lf 1677910035) (lf 1008900880974020652) (lf 1677910035) (lf 1677910035)) (node (lf 4094124061) (lf 8117414143935113560072) (lf 4094124061) (lf 4094124061)) (lf 2097384) (lf 927837191689322542)) (node (node (lf 1564833) (lf 1117012562409111604) (lf 1564833) (lf 1564833)) (node (lf 6241738765) (lf 846777894948012052) (lf 6241738765) (lf 6241738765)) (lf 16846315739) (lf 927820693310439440)) (node (node (lf 101716168335525) (lf 1004423673115541524) (lf 101716168335525) (lf 101716168335525)) (node (lf 51133398278219) (lf 7248412720) (lf 51133398278219) (lf 51133398278219)) (lf 3408145) (lf 927837185984806936))))) (node (node (node (node (node (lf 1204357) (lf 136347495333912) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 105014366699556) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510733439179) (lf 1098979476094484530) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 86321394720907) (lf 9150368779262130241576) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719377) (lf 1099000919389798492) (lf 3288719377) (lf 3288719377)) (lf 7315726437) (lf 3318163)) (node (node (lf 5838921751) (lf 9150512896649229615148) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 891787500258377736) (lf 4094074909) (lf 4094074909)) (lf 16443662547) (lf 113260637044808)) (node (node (lf 1564815) (lf 963870381587365942) (lf 1564815) (lf 1564815)) (node (lf 7315628045) (lf 990873288056635412) (lf 7315628045) (lf 7315628045)) (lf 2072701) (lf 1134986279256490000))) (node (node (node (lf 1122437) (lf 8264898035527627112476) (lf 1122437) (lf 1122437)) (node (lf 6862972516324592599178) (lf 909832139498405930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725987057749) (lf 1098999263142969436) (lf 68725987057749) (lf 68725987057749)) (lf 3260709)) (node (node (lf 9731956871) (lf 9150512894450206359592) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 828743704423596040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16577798375) (lf 3277173)) (node (node (lf 3959644179) (lf 95662343880750) (lf 3959644179) (lf 3959644179)) (node (lf 1135011022429847708) (lf 738667307924226060) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 139104933028053) (lf 6198808649475800924176)) (node (node (lf 303139) (lf 12818571312) (lf 303139) (lf 303139)) (node (lf 53331750412305) (lf 90165322580004) (lf 53331750412305) (lf 53331750412305)) (lf 1153060609606779068) (lf 8265069165716397735952))) (node (node (node (lf 11208351879) (lf 783712101901647900) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 12818677808) (lf 33538393350181) (lf 33538393350181)) (lf 123709890928797) (lf 3359031)) (node (node (lf 88520417976457) (lf 6715398563727063498796) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 738665111048454152) (lf 101717107859607) (lf 101717107859607)) (lf 1117020816129425576) (lf 3539325)) (node (node (lf 51131384569869) (lf 1116988373153153070) (lf 51131384569869) (lf 51131384569869)) (node (lf 15302557828) (lf 1098955282677366796) (lf 15302557828) (lf 15302557828)) (lf 16577781943) (lf 8264898028930557345808)) (node (node (lf 1026915284316102818) (lf 105012488142856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1744981) (lf 90167201890340) (lf 1744981) (lf 1744981)) (lf 2056431) (lf 9298167898639304491024))) (node (node (node (lf 2885787659) (lf 8265123215508996046876) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237220) (lf 111063493083210) (lf 103365704237220) (lf 103365704237220)) (lf 12987084341976450695200) (lf 3375437)) (node (node (lf 46731190542357) (lf 1008900880973856812) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 74772159791112) (lf 103916399648939) (lf 103916399648939)) (lf 1958119) (lf 783712101566103580)) (node (node (lf 8117414155484147122316) (lf 9150566940944269787182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 8560027921910960783380) (lf 1663051) (lf 1663051)) (lf 16712016057) (lf 783705504831881232)) (node (node (lf 1384489) (lf 76973062479884) (lf 1384489) (lf 1384489)) (node (lf 16577650839) (lf 12348686384) (lf 16577650839) (lf 16577650839)) (lf 2105569) (lf 94562832187416)))) (node (node (node (node (lf 1204363) (lf 1008919572671741976) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 90166329475108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9224371956933029609626) (lf 103366441697340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473689)) (node (node (lf 95118293082253) (lf 1008898681950601256) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 134148204101727) (lf 1466419) (lf 1466419)) (lf 7852564517) (lf 3473761)) (node (node (lf 14429642887) (lf 9150539918246993887276) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 990866690986868744) (lf 8389107741) (lf 8389107741)) (lf 16309182643) (lf 702640708586242064)) (node (node (lf 270365) (lf 1116994970222919738) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 747687701318516772) (lf 1695823) (lf 1695823)) (lf 114852675792889672658419772) (lf 7896044212248988041232))) (node (node (node (lf 1220741) (lf 774704901304713244) (lf 1220741) (lf 1220741)) (node (lf 8633913991695749628042) (lf 1098983323848310826) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 68725987057693) (lf 3211559)) (node (node (lf 11745222791) (lf 9298113868637915480104) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 8117233999950018412552) (lf 64324987412517) (lf 64324987412517)) (lf 16040911015) (lf 3375481)) (node (node (lf 12550643867) (lf 1008901980485484590) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 8117306059743079727116) (lf 1564847) (lf 1564847)) (lf 1117027414004498644) (lf 6862891436130552741904)) (node (node (lf 1351843) (lf 666607518017028104) (lf 1351843) (lf 1351843)) (node (lf 53331750363153) (lf 1098968476816900132) (lf 53331750363153) (lf 53331750363153)) (lf 1056887) (lf 8043735258429244735504))) (node (node (node (lf 22541666230281) (lf 8264925057125391384604) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477755949) (lf 945860937054306354) (lf 59927477755949) (lf 59927477755949)) (lf 1135028616763703452) (lf 3391803)) (node (node (lf 87970662170760) (lf 7822203208151649861676) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925158) (lf 9002749773083725561864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181262891) (lf 3473791)) (node (node (lf 85837127663780156267462668) (lf 8265069182209072152622) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883271) (lf 101164465881100) (lf 56630687883271) (lf 56630687883271)) (lf 1693419988264583272) (lf 774698304234946576)) (node (node (lf 1368103) (lf 860277698176778252) (lf 1368103) (lf 1368103)) (node (lf 14832804051) (lf 91264834207782) (lf 14832804051) (lf 14832804051)) (lf 1958079) (lf 783712100156669976))) (node (node (node (lf 11476770955) (lf 774711498374479912) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 122610311200848) (lf 25841409253391) (lf 25841409253391)) (lf 106994141370981130044981282) (lf 3457359)) (node (node (lf 83418980840614172431630340) (lf 8043600165833586163756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 1098953083654111240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943791) (lf 927836092177694764)) (node (node (lf 221207) (lf 1008908577555300404) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 846758097833033748) (lf 119860593516682) (lf 119860593516682)) (lf 8389615675) (lf 8043564121643404345360)) (node (node (lf 26940786663433) (lf 860280997248581652) (lf 26940786663433) (lf 26940786663433)) (node (lf 16711950551) (lf 103359462211632) (lf 16711950551) (lf 16711950551)) (lf 3285391) (lf 981879282806915096)))) (node (node (node (node (lf 872488965) (lf 1135030259721961496) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 105014367191076) (lf 1400875) (lf 1400875)) (node (lf 68725987057755) (lf 945859281344397372) (lf 68725987057755) (lf 68725987057755)) (lf 3391773)) (node (node (lf 774704907479523460) (lf 8264979106917989695528) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92487031319405306755432466) (lf 828739306377019400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2007269) (lf 3162467)) (node (node (lf 1261025489527685140) (lf 9150548925446248644652) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723570745373) (lf 9003001974662858768392) (lf 68723570745373) (lf 68723570745373)) (lf 68727597867061) (lf 79169669234704)) (node (node (lf 6509830169) (lf 981897974504865864) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 765702099828031524) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139105067245757) (lf 954842291477479440))) (node (node (node (lf 4764803079) (lf 7600833263271384809500) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 108864469516336) (lf 26941055131661) (lf 26941055131661)) (lf 8389369885) (lf 3309867)) (node (node (lf 26939175837705) (lf 9298122875837170237480) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299797) (lf 6125057697579801018376) (lf 64325524299797) (lf 64325524299797)) (lf 66527500738633) (lf 3539321)) (node (node (lf 14698111115) (lf 9297978763947629002798) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253529661472) (lf 6936741460621285212172) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 8121147495) (lf 9150287701274697891856)) (node (node (lf 1351717) (lf 105012487651336) (lf 1351717) (lf 1351717)) (node (lf 102158438020455122562727954) (lf 101166076264484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 974959) (lf 8043744265628499492880))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880834588) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 105015306715186) (lf 59926403915789) (lf 59926403915789)) (lf 778327) (lf 3440961)) (node (node (lf 5570256915) (lf 9297942734051098345516) (lf 5570256915) (lf 5570256915)) (node (lf 12416630952) (lf 8560036922513145774088) (lf 12416630952) (lf 12416630952)) (lf 16846250155) (lf 927831143100301328)) (node (node (lf 103914654638221) (lf 8265096203806836424750) (lf 103914654638221) (lf 103914654638221)) (node (lf 117661570228358) (lf 909804095912099852) (lf 117661570228358) (lf 117661570228358)) (lf 136905775456441) (lf 7600833256674315042832)) (node (node (lf 88859811120682653817520134) (lf 891817738975625228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007253) (lf 93465736511530) (lf 2007253) (lf 2007253)) (lf 1056893) (lf 783718697226534936))) (node (node (node (lf 11476885643) (lf 7600833269868454576168) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 1044950575089516626) (lf 131403384971431) (lf 131403384971431)) (lf 1876131) (lf 3293523)) (node (node (lf 116558702747794) (lf 8264979109117012951084) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548349) (lf 1044936277747367944) (lf 1548349) (lf 1548349)) (lf 1949928) (lf 1116987276527599660)) (node (node (lf 1319067) (lf 1117005965339246644) (lf 1319067) (lf 1319067)) (node (lf 7315529803) (lf 1098959680723877908) (lf 7315529803) (lf 7315529803)) (lf 16980599019) (lf 819734300642934800)) (node (node (lf 57727649128485) (lf 909832138022010900) (lf 57727649128485) (lf 57727649128485)) (node (lf 16644833494) (lf 111057922768944) (lf 16644833494) (lf 16644833494)) (lf 3178761) (lf 95661001654296)))) (node (node (node (node (lf 2483134469) (lf 7600815248872875294748) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1004423674323501094) (lf 102816082665643) (lf 102816082665643)) (node (lf 8389369947) (lf 990900775847329862) (lf 8389369947) (lf 8389369947)) (lf 3490079)) (node (node (lf 3154239499) (lf 981877083783888936) (lf 3154239499) (lf 3154239499)) (node (lf 837769598262853778) (lf 6124985639985762959368) (lf 837769598262853778) (lf 837769598262853778)) (lf 7047274535) (lf 3211625)) (node (node (lf 1269787) (lf 9298167914032467279916) (lf 1269787) (lf 1269787)) (node (lf 139100905906333) (lf 6051198665889813790732) (lf 139100905906333) (lf 139100905906333)) (lf 112434676543674628493180980) (lf 981863889643962384)) (node (node (lf 10805813393) (lf 1117015860944044104) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 765702103854563364) (lf 6510223439) (lf 6510223439)) (lf 139104664395965) (lf 1116971880478736400))) (node (node (node (lf 9597689991) (lf 8264916049926136627228) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 115461539381296) (lf 59926403964965) (lf 59926403964965)) (lf 139103053766869) (lf 3506479)) (node (node (lf 82209907356971112272592904) (lf 9150593959243499175976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 828752500516749320) (lf 1499191) (lf 1499191)) (lf 15638257833) (lf 3391869)) (node (node (lf 18143888187405) (lf 954858784151896110) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 909804095509233676) (lf 680003) (lf 680003)) (lf 7986667575) (lf 756683905725431824)) (node (node (lf 88255274414891845003001860) (lf 945830694914506760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 133605361377491) (lf 846766895268331556) (lf 133605361377491) (lf 133605361377491)) (lf 2105583) (lf 8265123208911926280208))) (node (node (node (lf 79174032212100) (lf 9297996768450533867548) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 1004423676470984774) (lf 95119232770189) (lf 95119232770189)) (lf 1827031) (lf 3547567)) (node (node (lf 14161436819) (lf 927836086473228332) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 9002776794681489833992) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 756694358065217564)) (node (node (lf 6936696433977169445004) (lf 8265105211006091182126) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 9003001976861882023948) (lf 57729796874311) (lf 57729796874311)) (lf 16712114361) (lf 8264916043329066860560)) (node (node (lf 8486322024707362447522) (lf 990868890211549196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761367) (lf 93465736773674) (lf 1761367) (lf 1761367)) (lf 17249050873) (lf 1134999473395925016))) (node (node (node (lf 24740957921293) (lf 8264916056523206393896) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 1044956066809110620) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925283) (lf 3539287)) (node (node (lf 1677910023) (lf 1116987273641525292) (lf 1677910023) (lf 1677910023)) (node (lf 8389107771) (lf 846751503984590856) (lf 8389107771) (lf 8389107771)) (lf 1990771) (lf 1008901984982138926)) (node (node (lf 1269911) (lf 1135026961187029044) (lf 1269911) (lf 1269911)) (node (lf 7315480589) (lf 909828289731313684) (lf 7315480589) (lf 7315480589)) (lf 16846315707) (lf 954842291477315600)) (node (node (lf 92919941079177) (lf 1044940126843371540) (lf 92919941079177) (lf 92919941079177)) (node (lf 67626072694811) (lf 134148203872304) (lf 67626072694811) (lf 67626072694811)) (lf 3440913) (lf 1008901980485435416))))))
set_option maxRecDepth 524288 in
private def p17066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8461a465f834e31320dcc1a70371086e0d5821a88d306645a3435388a611a20ebc33b06a506a60d481d683ab06a40ea41bf834e06fa0ddc1a7037507060d381c0852f06b414b43b5867e0ed21d9c33f0765100e22a8402872311641c845f58cbe17d232ec65f0cb9192e32f864a8c27197c30941758d2605d230cc6930c3119c634986708ca31a4c34246038d26180a308c6930c2118ae328862a80031a1c00046778d0e19da2f8c6a30be119be351866e8c8b1acc322467d8d6619f2332c6b30cc91a7636086be8d071b0434146698d8219a2327c6c10c9d18ee360863a8d2f1b2c34b45f38d9617ca340c6cb0d0119ee365867a8cd71b2c335464d8d961932323c6cb0c8d1a6e35086a68c431ae431045e98d7217a233ac6b90ce916e636785b88d331b342dc46978d9216e2237c69908dd188634b846e8c3f1a74237461d8d3611ba0bac61f02e917d631081748be718740ba403d8be600f22f8c5f5007900062f880008bd317a4000440588aa1012200c45508010f8622b83e087c7115c1f1439388b20e4a1dbc33f076d32ae229846688cb114c232413788ba04da5f8c19d17e103ee22e80fa896306c42584c7d865631f20e6c1af039931562ee8c5498df133c6374c638a1e318a621c48d188530e60da8c3881ef06bc07b46bb86761aea62dc45d18b5198e1978662995300ac1a246ad89261ab25dac443176930ae0178c2a84fb0cbc13e439b88c20e6a113c1b3044d08ae0d9822a845306cc114440988ba10221cac46107290e662308398859f0cb416742d3865a0b4a16ac32d05a90bd619582f485df0cac17741e38362078a0efc1b103bd07960d881e4845b06cc116429f836a0a7a151c1b5054507760d881dc87d3117c1f442d1865a0b42153c1b5054d0a860da82a0854b06d4152422f836608ba208c45d0821103622e840c88171174205440f88ba103a236c45b08d9072e0d781ca987b0cb461e4ca78056301a1eec02f07b9190606982950c8203c2652c11719471a34306c6b30c1919263598648994313ac27a42ed843e0bb264fc3d500c932762cf86a8826f04dc07d435d809612cc1ae4c9b815e02b40094bf188a617742334b7396e62fc40a08b42993315e422185a4992f10a46404c95865e02a43314c93831e0bf4091814a99231a540a5861b8cbe186a640c19d190111ae229846a991f009c1a34c8d8956131a645c4e709ca120a644c68d0d631acc3584afd88a60644214846695232bf46448145028e2a42644caaf02822a6a57ecaa91532050c57e4c6b893231aa643c5bd0b8a1682642c5e10b45320e2f08c4f095e120a640c4530bba119c62b833685e30cac17846398ca218e2258c04303c512be25884af0ba10a560d6829498ff093c12c8b2698fb15ec1784c4f8bc2313a63dc4a906b10bce19582f298f30cac2bd82f282cb04bc0b24c778ba6145c2c84c75833e023c0664281865e0a0210ec1ab00ce0872639c947050e1e7a638cc7115c602e459d4c71817602f454b4c6f835601ac10e4263835e098c0e641cb893200c40e54c6d81aa008415c83c9186a182661880ee8b3f1a1c30441cd805207321e9c59f07a614b2635c031012d03b6076814a98d302a40664c678bae0cd2632c48d099a06ac0338c43043618cc311464181a218122b1c5750bbe17422abc5570ac61742068c6b90c81032e068817b0195318e06f83c4892b125404b429b80262f3414d82d098c300a404b407180e20dba096c131025a0dba31ec6cb0c792f3e34586178d82185a2bac5770aea120a0e4cba7179e07ac5734097835e072204ac095000a025a0f0c1b103c1004626a837106da00442be848298bf15e422185a698bb04942014c5b8afa0ef42064c5988a6067462a846918af196c348c6930d2131560ce833898a715cc09582e298a30cac2c18c4f89ca17420b4c02f0689059e0b3817702d1313624481be8d77128c01d83528bf3015c31286bb0bf1312e27584f8989317842d04c478cf61b2c3054c4583f206f22c5c58b0796147a621c1a7003e095c0e04c41856a30fe2c6851e8bdf17bc353851e987b152408882d0987700141a24c398a1a16141524c37879203540784c35891e0ae40e04c3381e230c631386078d42181a617c1030a72046c2a88c2d8c221a4c35a469f89d213e2331c4eb05011586080853b058615440e3c6470d961aba07dc579081903de24a81c680cb03ec00380f680c70194001806289fb15542b085d089ef13dc2df84fc8b57136403c837084ff0cbc13f45a98b5216ec2d5439788c20e5a330c6870cc517ae2f586608c671ae43194351893a0d422f6c5ed0d3d30ae1ec83428c8712641a2462f8c5e1aec32143dd892e0f72603c49306890f761ee834684f70cbc13d46ad87b20d1a316c6b90c5918d63568634980b06bc0e64bd78d1e18063518600821f042c0878012979b04340848012976b15e4098840c968f026c14380c28a63016402d80128a5b14c423a852c96732ccc59a825717ad2cce125824904662ce258fcb27175a09145cb4a93979a2ebc1288b328693095c1258b46855705ec0c08164837b069c0de42a986920aa415582b517610aa65de82a9180d0d265da8c05055e304200ec3a907560e743d3401980560d2200bc019003a005c00d8b1e803b006454e801f1521006600c801d00422a4a614c19d0669) (q (ReplayFast.packedGroup 6 0xb44b882ff06ea261204cc5dd033202ac04d80990bc213e413584df0b8e085c2d38271082618fa04cc1990bba02ac5f7898505fe25c4215835301321a3a09ac2310f0a066442c8135050e24c41ba8985031a01ec27789799302179c62544ef8d9a10bc4bc418d86ea06344c243758bc2312a0c6c0ab061e02045a9413590b202ac5f7830f05fa26144b8818d1262087c63c8181027204d413f897d09de13c41ba897719af0da45fa418d8f0a21640558bef061e261466b807b0332201c300868f19d626042f184f909d206344bb4ceb8bba10b41a94cd790b202045a04c298bba30a265fc26d038a070c1a246838202046a336c6830cd932d60978c78994711ac651811c805b0a740bd802c98bf178c62f42ed825e0bb414e816301b6326a016c12f05da087c14e815f01b609940168c9a98bf15ec2d34c4f8bba31644bac0ab085610544c2897d0bc2317a04cc60112ea0262363c3690cb3138c1c8450b8a16174214ec12f053916c62f48623038106363c2809d01562164040818d018217ec2fe86010cd6185c32c86c712e20bf463483370b620e441bd8bf28d8f0634055809d010203043008659189e26142fd866b0d8e16c426f84e319ae24c418588e91967087c65a818118f131a609182fd0299313e18785d7066d2f56300865906711196300868f08c925e6474868b0c2e0634055830f197e05344b8811f024a087c4be858505e5201e04d828701811b3621785d506a50f4e10f85bb0b7e0bcc0c08cb4853b087c65a85c705e5096e091856f05c902ae14e83d3033e096c055815d0d9a333412dc29d07a6067c659825b0d9b26041c5c5e708d9096e14e83d3033e313c17b880711d20e2c4c2831d0bc225c41028931050608645ea825a840b13ac05484fb040a033a1c5c80711d206742ee8cb3053a0f4c0cf82f70b0e1b3421584dd064615ac2b68bf906a604bc4be82830d16103c498866906ce31a403d838a900f0a7417b831f130a25e44034cb3853a0f4c0cf8c4f05ee104c0ae8c69019624c402d8807032a31b44c08cad050623a418f8979130931b6223834292f3175c0ca846988d211aa200c19d0bba11aa1e9c78518da1e1414e82f71966179c0d0819908da3304209843d02b6111c1e9898512fa25e42eb856d080223a414584dd19d30cdc66dc59319971a7432a44018ada175c0cc829d05ee0c644b8812b19b62dc419b8bff0792196c328840099670a743c2898119660a2c474831f130a17740cd8cca840b08143314cb385ee32ca66ac19b00a233162358ca302351b1e2bd86c6853b0a746628cd51302178c0d18c4f08da111427b84c30681339e015834299a310b46684ce584f60a04277822c998b1e146368cc511d21e141458859198a23a43c2807f012a2d02363c39106ce0da44be843b0d8d33860a686170d161192662c29d189e1784662878519aa26040d1846d09ee338422284c3068d335614e85e1197a335442c4cc5853a178465e829d0bc2331466dc28719b5338e2b983690805331614e85e119c621640c782f7010233140604ce38136336a670c05b011a032a66fc335189a046a66ec0a3072525d64ba8051100d0a7614e8981199a261414e898110b2064421785d505ee32da66cc08d0112004a65fc123085e064434586170102053214ec3290bce21644c28cbf189e0bdc38083250bae063c14e87850102336466dcc4b12613366143809b19af0cdc12e80c0853b179c0d184f909ee171c27284e70986120c667808d0112098414e85310026029c067429d82660a7417a4ccf8196016c1a24cb5843e09fa363c139081d186e30d86c698db0eac4ba40ab819a02ac4bb839d12e92f565fe8c4b09f208fc272822917a9313e6678c6d189e260444882f719ae216418f88e90bba06741448cb499af333c627898119ab0bdc0c8842d19a71774668c46906a5333e6278981199b0ea44ba4c6d98da313c4c0819d130a1754665c2f7085632de1a986950cba319a636ccb7189e26044c2889105ee31b2664c22f04d1331e1448285051a23a44988785015231d2636c3ad08560e7c3c289770156320463a8c6c996f313c4c0898510b20ca4192842f05ee313c4c08891186a3202366c5d5085613743668352989f32fc65b85e7189e2242662c6010cb20cc2661c4ab03c133060d0844908d932fe2f38cbd92ea0e7434f8976997704c4207405380a6030a65cc4b306b532de16e8be6996b32c431dc65b0d2211aa12ec6030cb5096e0ce85dd066e195431d825b04ba0e1c1c28cac996725d40ce85dd066e196c34883a908d532c62ee83368c7f0d4c348863e995f04940a64b4781522d1a656c5dd066e320e62b835298ff124c6464c6d851223a2632c601018531760a68bcf06a5313e625828512613136308865a983b0da41a68c1c88d31a5432e8c28813311a406189310132027410f827f09e225da620c66b0bf530d614682850f0a24c4054821f168f13ac13f46cf89260d02366c5930d971a7434541f383e62eaa31cc65b0d222fc2020c6390c3d00fe01f804103111876000861c80bb002c02e46c9813a030a360c42f195509f6275827c8d7f037c28782a48d7306c4641429b865a0a6a233c5d908cd162e245858a8d67123c62042ed86560bb2353c577189d1a8e12a8c7e8d43069c636469384ae3192343c45518b90d4619d83508d0b) (ReplayFast.packedGroup 6 0x292c244823d01a60ab40de86290b3e03c40a183d114b9015e195832f045e015c4ff89ad13da27bc2448361047a06f431285ed0975015e195832d054e0cbc11783c700ae26cc4da89b9047a034c15681b90c52167c078814307a2270202bc32b065a0a9c197822f18ea0dcc226837d00d2266402b836107a229f202bc1a7006e0cec195832d054e015c2f585e903ae035406983df078a293a4ccc3d1142117de31186290bd2167c03e80f080d70cac197822f13c627344eb89d51352273c0358361055a00dc1b8865f071e188c2f5835080af17dc311805701062b8c0de82ad09122952226c9f714b6289c4de8a0d149a0cec0d5823d00ce00dc15680d3089a2b8a035c9e3139a275c4ea89d91352273c4e8833b035a0ab4069803700d6197c226c0010c510076226801d13320e843ce4c758b92060c1e683d1081912ce196832f0966012c0f24c6d8132052a1f2c3e5008a0d6a62cc4970681313e24b8c4e87b70f6c1a04c4f87b600622b0c5030042070431180d101a60a54313869b07921a8428f851d0ba6158206fc32b065a037c28782a69897124c59d4c3589260062356c02f0d5930c60188499068d306628482a092e70bf44b94a1d943a305e5ff832d0ace0b62607c85505fe216a5ffc5cf0b8613ca5f4c02101de30c40df4bc987ca2efe254835a9773141406c83b496e3125c1eb8c8e969f1a6c3134b3b804e0d1257bc56f0d2d0f0623d835907820fa2286c5e5098a13d2285c50d0a152b8e01081b8947b179c0d1846c8cb3028c32c49938b7a172c27a49918a72040c1f1498f8272161420641ff8baa07fa053c19700a20ebc6514013814a029c00949858a7e041c1614981820614e41f0497d8c56187a4bbc97712fa2ee40fa8be892fb07ec0fc8ba292ef2b8c57b81f7157d192e23589770c961a524bcc64d04b525de080853b058525d64ba8b3b04962ca24bac25704a22e8a4b8cb4f04922eea498c11107d123a629c854c90b3040442c4869885610b420a8868912309445e44061800a002c03048598bb21e160cb8cc48e03130c27b46cb832a1a3e1848c668d07175c2b6841f19d119ce21e846c8cdf04bc17946698b7613e231fc0510d0513be27880b3073104d6083813488a3193c32a42058bc21a7c10243d3845601cc03780cc840b17840c684f709f212fc26185c709ca08141e9831d025e31f42d181b50a12120a1e9c99313220e8c4c74219863a32d2102c18d08a2067c2f0820509ee19a41e9863f050613e427284c305be08a410c8ca909dd19a64b489470746254231fc91d11fe0e8c483458d833a32c2277cb390196082458f4451831a11441d683a90f3d0f4e0c6831f0bc213e427483d309b71134228c7c50756267a226c39f075a0ea43ca43d3811e01c40654397824a1074076414d89e20532155c05102350a6e26b822c822b05bc08a425f8ada164a111c66f0d1d084e213819703ff32ac3658590829b02cc14041358a7e0b02093c3af19a904862fa867281f30a6c24140db8c32052a067c40f03020e5a055c12705c5023602681cf096a084a011c08d1302179c65e8022811b3334011408b83420e2a043c6cb195500b60138342804702ac016808d033e008c6638891010e023c4748283126202a433180cf040207fc6078247176d021e011808d198e2244016819f01561c0406580cd00b601640c082ab014a004c0af80f318da0fe201fc19d1959008e016808d033e02ac3808a3d14762fbc09088e9061a0bec4c28971025e15ec1788c790046021c0458135045602a40678189007e037400940238af604bc178819f019605940af844b0046036c07c4121805a02340cf80ab0e02023c63a80cb03020294053815f0046004c0798342811b00b405588590242088c04688e906160a0c1448931112202a427585e10cc613ec1018c0e811b00b4090822304be02341ba8931029a13da1c6c13905e1097e01681210446032c0558375126201c414288908447088c1c68121005a097c04683d31302068c2f1846d088a0d0a1e9c5dd10b210b462c425f90b22d040a3814116e2327c5fc422391d22164055830b17dd048642c80ab130a0484474831709ba306a090c859130a0c3c42c898507a600b409089810bce13bc04684f7189624c40a6c2851122130c1a2412190b226142eb80ab086e306411883d3031e1c04231835308a2113434583c707f6185c277807b029a0544634811f024225c461a858511220bcc12f8223177e306c27b802109b6130c25f81c10906188c27f83bd0cea0edc60b44ef805a02ac065826d00e2072a1e9c0ab061e2fba1c6c0ab17dd0bb62bb822c853b19442014271866e053404cc6190cb500b63c280ab005a23a41458bef06160c3417d8859130a25c40978c79013201bc09a8375045504d623981cd17fa09545d3409991d20a2c0418b40805b1e140cc80ab026a00b4143893106ea2614138897105fe02644bc427189d60f4c27c409986ea26142eb8975196d01c6136820909ed00b6055870117de00b40488c4f130206840c6898505fe25c404c893105da0a7421e80b312fa25dc0388cd6813306344c281a100f602ac5f78199100e17f433485e708da104c223852d17fe16341c6402d805a260404c818d8bc6330204cc1a101562fbc4c282ff12e20594223852d17fe16345fe402d81562fbc38080991262))) (q (q (ReplayFast.packedGroup 6 0x3544da8ab3004e00bc1e88387155d035e4c7840d02620c92050c23104a608f455489b9154100f62ab89b5004e00bc06b803d01aa2ab41be807d87a22aba020c1e9154500f64da855701ae11f42648501078e009c018802f002a001c001833f007a2a7455681a7091e01a4050862300fa133415a82a505462aa455382df05ce0b145508a9f047a08740de80410c6e074400040a188f2132419f86750c4217a41da83df069e26ea03ecc43156500f64da855701ae009c018807d0aae26d401e82b1035a132428083c7002a0cfc24782b30142310c4de85eb0c46189c09f80d10cea188434d8297052a0edc1da851f0ae6041c22a8589023614f44bc860a8143155c24789b5007a0ac40d684c90a020f1c00a833f03a61a1435086230c52189c33a86210b3e1a6c1da8c370a3e1474050813f0ba61274617403d8436041424782b90062009c01e80d908f2132428083c71352005419f86790d56187c1da851d0a96028424e834f0bee06fc0f384c716310286001847907be0d6c06b802716060df4050421b820a00c4013803d01b218ac34281d38492009c57641058062009c06b807c81b3069c566403d81ae009c018803d034e01f60828ac4807b122c2648501067e00f403e8620807b00f400a848b056e11f40138031000e188c06c8ab9157a0f14560410586fa18d206cc2570d0901f600a80d708f214041e380270062000c19f8675076a0f7c1ad807d0bd20d3c5618b0305721814050c3d1160901f60348ac5057201f44de403d802a122c15b84c90a020f1c19f81ab048a028401e8620814309140d586230d0a028201ec067035618cc10e803d0435035e013803101ae2b34050c031004e19da01ec33f0cea17a41db83b5020a02840e9834f18a6193c01e40d781b20a3c0018007002a00bc018802713520f1c23784d90992140419f81a7091e17c44e080d501ae188c31389af15662a8431986210d36095c3598693043a147c28e84e10ade174c29b86990c9e0b8a06cc027005e26c42f880d901aa2a922f8c3c7091e000c0038015005e00c401389a908de140426c89c10c4e1a6c28e851f0ba6069c264833f0c46188433a8479076e0ed422a83df0ada0d6c4e283870a7a16e61e88ada8a7b14f40d380670d2617a427081050142074c1a785f10b71271656e8b0700ce0d3c2f449c19886070411e8adc936300c40138931959a19de1c3863587a22b22237c46f099b133415782b11539133655282b9157911be26c847d08f2140419f82a505460b7c195846f153a2b3455c80d50356019c2668abf0c6e0b1433b8001156e0ed401d83df06b62b0a237c4d909aa134423c84c9034e0ae424789b115662a845538257099a0b143198635153e188c23781bd093e079c4e68ab08aaf26a40138031005e0054003800500062ad456789cb139227145868b1d04ae12344e08623188606f449882ad03ce2c6c5798af90aae11e426884d51399155e0f389c913960dc41b984e91872155c6468ad903d22bba4e0c027002a00bc55a80d500622b3c4da83c7163a12341598b01138a2c3400380050c6619d44e382ad15e6273c1b983fb076e13fc4e049cf88fa13641528adf05be13324e3c027002a00bc55a80d500622b3c4da83c7163a271c4de49c5804e26d41be89c4939b155c26349c7828627161e88b1693830a9416f82e7099a2b7a159c253056526f66198c428c0b0f2428080d502860ff461b83b70cea18124ddc35b155526e6173822c936b26a41a04931891207040de82ad03ce07b45798af915b20b14498847b03c50ace1598141186607024d6c2b9034e0f2428080d5028630dc30286070cea189c1db868507f60ff411e8b0b15ba13641b949a9892613da354c13108210f1617382a4856f0adc1e281410d52167c61b44cd899a091410e4999858a078a498c2a3058a2be230ec1a70cf219d431586a50d0a137428f460980d2132c30e45eb8c12310a2c5c54912611586259854c8a0b1abc2a844cf801e024a138c18f04e112ee46d82fd105d12ce32e86b68937176c19c448584160cb42b382da889b0cac1968c18878b0f242808c3e86bf12741af84ba871f12441eb83468083133c0208c6e86a31d3c153c28711890a86143886c83bf03642f441dd820623a40ebcc2d022d06ee150829f08f600340f2405789b201e41174033943a12cc02b84850932124c24b832f065a11c40ef81e703ca010c1958473001608bc23a800d054e06ec0198003068607740eb8a6307a231d452e837306f6296a0eeca1515162a245158a55079a0f6411f82af14ee15844ff41d786560cbc11781dd140a28bc5118a2d07b20f4400d81d7055e27bc514865f169e162a0eec49d067606ac0ee8a1b142e28240eb83d9099a18844f689990d4a0ac42c541dd83560d8424e833b0036077452c8a8d079a133411f8a7b037a14144be41dd8356127419d81d703ba0abc32f86230bd618841a884cf099a0e3c1b88a6683bb075c0d58a5707b20f4426689f314a2188415c86a50b15075e2818501079a293a0ddc9c9138e26ec4e289b3136a26e4266833b093a069c11f8503055e188431181ba80af28741a08057068906e61718c6e80d71164051817480af0f1c259832b065a0cbc0018005000e00540178027006200ac0ee81e503ce11e423d849b095608bc153806b00ae298451289f51416) (ReplayFast.packedGroup 6 0x186c2ca40d981ca03623a6c5d908d51cf60c980e50102036239dc4eb05430a8439d8289050a1d3239dc2a10e760a0c39e42a1851a0a2c150493182220b5206cc3151261021e04380d88c9f201c327882e900f039407388e08d43065c235868b0c2e0394350863502de02dc0a4455783f607d42ab89c1179505ae0b58806938f163c2d9854c938b039408b48e391c60fac47049c185620ae45d949bd91ce145c48f46318c620282099c5d5084e32aa06ec13301ba0bc24ddc10311b2311c08d49b9885e0c3c34148d9820623624d7c9af03f607dc56349b18202087a4d7cbc503ea2c4246cc34d0a720f8a325c1970c95155e2ab8b66906323641838830935b03940a7499987461a124c2c4310b2918462ee878484df0654072830704de0462266c2f70b450b4e08882d2836f066c2358bd7017d028625180a082db063c1878c6682d706dc2668ab5055a2bca0a7c14f02d6054208ec5530d6a184408cc11d02da04624bcc16f029521f6629887c926310bc2f88bcf02a108e611c8b9890af176c488423790ae08da488c19519bd23e61e8834284a32f1c1288b2c8097012c0f041f1956e07c45654237973e08dc598485784a208e45924807899a2b3a359cbc704722e7233bc5c70b7e19da13dc1810d6609ea366c1970a7604042ec846b0d1a1b1e30686490d62087c08b82b10a990af6075851905791b162e985170a991b0e0ca83a308d11aee2ec819708d519861cf86aa8c6318c433086ba8d7b0f44673400b800a002a359c2e900ee3392355c19508d1037606e81888d433294235469988d603ac6524693822e05bc0a44685833a11a2341cbf118ae30a2234c5dd08d119de22285a08ce72d7405b8b128cd323844888517121d193e07588388c8714ec2a8463f815209ea1acc5171821093e127805f86120be447c400b8016017a064c17703020322127c8eb05fe236a022c04506b1093631f824f049a2cc231fcb2b04a22f0231cc19f01910a5606982948c6f01dc115427784ee08a211ac637049e08d45ef4637983608e45ed429d8bae0a7231ac197194518ce2e38668802b174c00a42138baa084a310c1930c7d0f5624483d486bf121c1af461f81461b1a302c12b19c517de0cc880688cf114c23341db821a076a1b0c01b06c117ce0d086728be306443664495804a12522f5c45d176916e60bb8181019909761d0809d0332319c12e80be8b2706d40d98323065204bc17a4589880e0dca253c4a5094e174213fc4410b11087e29d82c0807b0c6410f803c80db01bc036827e8b130ee41e04495841212521e0c1310819042e2e585c70a22322a006c00d02160f022c2c4ad06b1076e0ed82d283ab127c0ea45578aae302c15c8b7a8aaf0abc1568b8a8a1700cc0f581e9136d0a9628582a48a7b063c0cc81950e1d142617c82fd10ad13865c38bc305723092264c5bf0b8e1682250c1a301990a7620f856d04be1a0c362816b053912760c78c68852b140c14a446f8a1214aa0dfc021186606fa1fec67b0d5d0f7e1e4851c87ab07e40df43c5969e06fa1a7c06f04550ad608b826f989a0cd20dcc26f056a0f440dc42b5869e0ad41c389fc856b0ad4137434f84de280c15ac3d9037109be15a834f07aa09ba1b0c48918890d7629d869686b706742ee863906710d3e4fc837f14050ad615a83d904dd0486090839085bf19c41c842b7943e0d7452f42b593fa0df44fc42b38b9a170427a42a388b6117c1e883f284df116c22f83f284b705742d1421d87a20d0210dc3cd191d074e1eb81b883a300c432141b988ba11841b7836d000a11cc1a3417588be1174631413f993a147a09ec19d0bba15b420b83090d1e332c2c84105857206fa06cc5d50b2901f629c81030bb60ce432b860d0cfa1ac408d804187c60d842a8403d8b0a04e41794039836206bc1074027809632e200ac453084e14542338c890a9900060138031136a24c401e85570a0226d41e38015034e123c06c804105720acc03e828f0072000411e86850c4618a431386330cea167c34d83b7186e147c28e813d0286174c2b685930d8a1af4328864d0372100a01cc2b90a020f1c0138015000a310c4de8623028619d41db83fb06e60f441bf8b088003005406c8557091e26d41e3804105660ae40d38501067e041434286a10c4618a431386750b3e1a6c1db83b5186e147c28e8455020604fc09e81430ba615b429c85930d861b1433e865107c6100c0348001007205d2082c07d002a03642ab848f136a0f1c02082b3057200f40158027005e001411881d1020a167c61b85b9045a0b9c1e88a90820b123c31489c113722bfa03ec01501b2155c4da8041004e001403e8257020a074612b89ac820b0f4458a407d802a123c1e382b30572069c28080270d0a1a8431186290c4e18b406886750b3e1a6c1db83b5186e147c28e8455020604fc09e81430ada174c29c807d052e0a54617811b0c16191c326867b0be61a5c4c2825b07c609bc25081ed014300ec0ea407d87a22bc2020c0d90aae123c01e8501136a0f1c0138031005e00540028041099a01f41248aa28083009c0178041154d01f603e81c0808300140178027007a028406c8557091e14044da83c7002a001c0018041037a01f63118675076e0fec1b98aad07fa01f2020c1e7020a2664020410588f60a8c162804180822a7a06cc02f004e)) (q (ReplayFast.packedGroup 6 0x322c08081d50dc102d62ec84e9032e13ac2e385bf0c9e02d417b8831020214ec08b81d70c1a144c34685a5082632aa177c1e109d626a41fc82ef02ff05fc168c2d1097505fe17b84e50b8e18dc0bf42ef89ce13a427285c70b7e1a0c20982ef0642169429182f285df30a432b867d0d06139c27484e505de0bce330853e82ff173c2e385cd0b96322c35c81b3036a05fa177c5c70b96148c14c851107620ef41dd89811226106441d42d1860e0be441940b58c9e065c05a8c290cae196c30686450d62186408b811902de03fc02680cb00f605244168837107220bc14286c30a320af41b0854e859f10b434141e189d6078427282cf123e239c36586550d3a195c3588309137a176c2e383f9074e23a42d9891518ee09fc4fc42cf8b8e176c0ca891f107e0c3c19a865b0c32195c32288e7065226f407282bb051e0aa417788f6855310dc64941e1854e1c440f083f909d60b6427482a90cda23c447d808c855326a41688323049e0b3c0d781b509021bac29582a885a313940cf84eb1352171c09782d107a619bc2c982cf8b8e0b3c64542d185ee0f4c17942cf8d060b3c20982e0859f27e434141e1854e1c4427484eb1352078412786f883c313940cf85c7025e28bc2c983d313760bd2086c2d1059e04340f0471189d21c44475884312120c1c4cc89008e2313a44dc882f0612292c355463785320bbe177863705e11be647d86aa8ddb01943278b808dd310b41cf83530d1219ac30f86590fde0d9c08dc43f0235012e025858a8c9713a447d46318dda322a310c185019905fe0bf82d48ac31be424142a789d626a415089cb0ec21a8431882a709d2192c3a8875701190e9e36585170ac102360cb874d19120232153c4eb0ec21a844e581970542079c4d484df09d2274404e83a70e9a1a243358393054e0a1c31042a789d60a9c350c9cd0e2118c627589cb135218c416c864b89d21d3c37487290c961a82374c4e9060e1a8651586aa8c970bdc17c8a2f0ea518be183862e8c631a8416c4621832e1d34346860d0bb21ba44638c8b0c96041c31086308d4313ac153c2a709d6272c27489d1074e1a844bc8a2509d613a44e883a7135228bc14388c90d09295e2258a5691930be44644a2f8b8e04bc33782f1036626ee14c8c8a8d4313a42ec83070d4125e6143882c811b176404646a194561a8231fc5d3032218fa470c123060203b20bfc17f05e921662e385bf0896201e29185a08cd3238433488ea852f040429d82968de3171c2df85a28c7f0c5431f46ef92f2045a31fc42f0a2e28bc65545f9802606221b0c01b0bf20d82317c197100e18fc2148afd02de3242282c19313750b861de83c085870bdc2d342c18a0a23620eac19503a9041e35881070a2623a215ac6eb09050a5e075851903ad075607283070569046e1de840881c714ec08081950d1a1a2434a860d0c921ac434b865d022e046c16182c10c860cd407580e3006a0b840ea862f052d155e4ea891a8a1f06d42878482811b192c42c808d0c8514fe377848282d71bc424141358aae05aa083c53f020e171c2e5867d0c9204d252bc5230b4918fe0cb80e7194a2bf2282c5390cf614122a9c3bb07f10476075811c836306cc0d8863e823b146408e413587c204d41d8828f0a21153e2a985af0a9d1b4636884828aa314e42a84a558506293a50bc285119d1d863b0828711a9232e46582870ea9272e4e5875e8d67285c359476d88c61db2515c463145529462158309196d293e1458766949b06741838cd08cd314643344a4b906e0e8c41a4a2f8d1a1a2c358869d0a9a28b62d98c7694570eb43ab4a2980e608aa513c3a90d55289617b86aa9447254c4b5893311af0c14330466d8cda0a0c14488888cdb235c14288828c0b1814336861e943f237c30f88e4943b10440bf83e8942f092c50b493792d625b449986cd126d258626e895d88260fac21c835506da25744a88947142a258460e896692bb065418685d71412195c32a867d0d3a097c4a6895d11b2250a50dc1031221284650889590a37146c0114a1797be08cc5e34a1592a20e744a34a118a2e1454495492d87d624b2506c283073e1ff2189c39f07522022043c313010e254436189468bab065c2ea842b141732ac34a865d14130c3463340878a2e021a502c2830ffd280e3658022935b02144d649c78a2e271a3ebc28905061f5a48bc2890506221a090c45907d610e42238917123621040818369024a062c09049ff86121a0a4ebc9d7004527f6440828511a927b64f6887483ef07dc0f48ad693f3107c21589188f0b01343c249f78fd21fac1f584390fda0db460e87ee93eb0e743f448fb91f60ea41ce890493e70f341f449ef861e20fa47ec39d11bd23ee47e839f11f527b614288ca91c3145c28a88e0930b21fc14288d28edb0a143b647d58faa0a143f040878ba6021a466c39f10ed021e2158197010d1db6466839f11a507ee0fd81ef03ea2e522cac8d90b2a1db41f5876a8b2b174c28a8984862f021418b80e70b2908de59982368cef14a433b4213832e005428a85b30425278e14187708e270a0c38949d985ee1a124ebc5dd032a10ac64186ca93ab110c65d49d1850e23324ddc0511375273e14388d6939b0a1c3f049cb850e234a4e4c735073e1cca3abc757073e1d7a0ebc1d70a9927061d683a1129d165626e8437029e) (ReplayFast.packedGroup 6 0x39404289ad0292104c2108433023e1dbc62d876a862f0a0c02542f385060a2c3b942ef877e042a170c3eb128103ee2b68423024a03ea169c42d18b90b0e1b88408856b134c11442a78616039c21980ec852f145418b422388720ef44c742058aa60fa20ebc10310ad071e29183f882ff25d44b8414b88820b8202fc1010a761b1a025c05f0096043626284f680f70c1c1cb40558b96076c61e81110b0a143c1f4404b80be13ac025805507e2261202ac73b1352323c0bf404b89d6012c3ea84e900be13ac26f8197038e27b41f6814b00f60154081861080f721b443b85dd03ad012e27587d508c6139c27284eb1352172c03d804b09d627b427481c7040a088c142819710de21c42ee81010d31012e086850f07e6012c169407b89d213ac10281c713da017c2af84eb0446065c14284eb0b8e16fc437807b08d21334336422390da231402a80eb0bba18d20f0c6cb0c3e19c432d41dd95a607d45c841d787460d34235822319b9071e3b688cc82ff32a4065414b90f60a144684121838e190a04bc18f060e0cd203dc42713fd017e275807b00be139427484e7136a0f1c3508a3d07d61f9c1aa89f513ed017e03d84eb09be017c46a84e9120e028c4da8761147a23fc1ce812080bf01ec04b805f07d6111c27589a909ca13a42738a3d06a2052c368875b0a7221642ed83a703b9052e4e8828711961414468405f80f6025c0a584e5147a112427b84b5034213ac1e9843d09d2171c334854f0d6a1adc338865d032a05fc2ed833505ee19bc02f417f918a237447e8a1e829713ac03d8097031a0d440f081dd01b706542ed868f08620c241d386550b661a7463b409780f6025c27480db147a104c22283eb09ee12d40a58837106a20ec2ed82c082970f1c2ed811b11d6238c02088dc8237039418380ec81b713ac06d84eb0bb60d441f581d504de232c08180510eb501060818539032a176c1878c671222195c33e86b1008103b60c5811b0669036e4bc8728812f075c03d84e909ca13ac032864f012e25e441b8729147a10ec41e836d06d220d41ce8b84812f193c03281d700f613a427280db05b2025c51e841308760db45bf814b0bb603b446f836911c9052e48183691215025e06d82d90316193c03284e709ca13ac4d481e10bb6052c1a88519060e03b4376809716fa104c20e85070642263c477414b8a5e0ad428c86ec81b7075c03d84eb1352052c0c5864f147a104c21d82970bb605fc076833511ca196c09280da852f242c2ed817f024a31b419a414b8316193c27589a903c2176c0bf83350cae196c3068619022e05bc219814a83af139c27284eb1352171c0eb424f882216ac17a4205942e21e20f0c8cf050e1d620eec9cf0ec5075e19480650c9e14b43348b831702093c16c8637056a0c242b040ed832a0c1c0ea833502de196c30c80ec82d7039c0ca830f086a319c08dc6570cb6183430c86ee81f7052c30d8c76812f040429d81d680f713ac4d485c70b7e137c03d87e10db61fcc3f884e9191606743f4809701f61f3408d844b0a46169417b812b873e1a1208dc5d908a61fd43f383a308d61a243358cdd06960d343f683bb04fe162c3f787e50ada0d7207dc4e90fd206742ec86db1916171c4dc86e90fe9025e27487e90fe206743f987e10b8e1fac04b80fb0fea10941cf84670d1219ac32c861f06ce27543f740fb833a109c23386950cba1a3c3f140978fd61fc42ec87cd15fa1a5432e87e3060e30a203dc4eb1352171c2df807b0dee24744fe8c8b012e210407d811b040a112c29189d90b49046e27489070046248418486c311fd03ee04b884109d2241c48e85dd032e23542e3890f01f6081423586890cd6196430f83670aad03ee2ee81971242109c65586950cba280a04bc8d509d2241c48e85dd032e1bdc64585c7012e248407d842d073e32ac344866b0cb2187c1b3811b123503ee48e890f0bba18bc01140979372247203dc2a709d626a42e385bf03c2025c46986f509d2176c0ca8c8b120a01ec41f83f90896148c2d282f7063a0cd447b865b0ca6194432680c912320ef42f540c986d204ac2b98c530192101203dc6f51916176c03d88e681930ec4147810a80f713a44828195060e039419a865b0c3219c403d80b5023e049448c843f18b502d60a5814907060df432c407b832a0c1c19a865b0c32039448681d504de0e5c0b78103009a24640768149122a0efc209807b019203ea04bc0b503c226a427284e7012e05ac20c864b03ba148c15a86cd0c6105ae27485d9032e13ac4d4816b0c961a143a6868d0d121ac433581dd0a26141c2a685eb0a760bba0eec2f70de105ae27384e50bb2065c0b582b5052e18c204bc1e1016a139c27484e51352171c2df80970896077429182c305e5077622584e90b8e16fc2d282f70df1025e0f080b509d213ac4d481dd06c2141c2f586f905ee28bc47d81970e9a1a243358097143e23121b0c1e1016a13a42ec819709d626a42e385bf08320bdc5178c990b4a104c65586890cd6025c46288df073e287a04bc8c905f223d404b88f283bb139c27285d9032e173c2e385cd0b9605ac15a851901d6077464586b9036a24c437942ef918e23b44778097873e187a012cc61012e009406540b58bb2078415389a90b8e16fc17780b508320bdc1b085230b45106632586aa86c3139c27282b50c62)))) (q (q (q (ReplayFast.packedGroup 6 0x200a064c18b01ca1a4a063c5db0826046a062c5d900a20ebc0938173036d0296170893e811f0a1c3ff4089850e25a2043c28710010216042828701da24ba042c783060e1cd203bc2d90b9607f45e68299029d01c64a282870f39016e2e385bf100d01362e785cd04d2085410882d9058e01340c440598f8a1f242178736801b0114006819f011e016c0a4807100b21c040434059811e052402c84e90b0a1c0412f80c880e30fdc04283f480ab171c2e58a1c801b003451e819f00b623e2009c31310160e74407400d833e003402c84e90b0a13942738012809b0ba403b40138e020fdc2e580a500a90036038808909d2003440587d10bb20c4c5268804801b01140cf807100b2017c02686dd040a0164274805b0b96130c64583f7001a3364009404d808a067c038808900b2017c2ec84e906260674235868d0cca081402684b506c9022627488150fa6204440683a30bba29340114071808a067c0d1808909ee06542ed814909d2016c02684b50986084c61780710026040417b81d5131a1b0c4c5408989ee130c10484e9018a031c04480590b0a016c02680dd05ee08641fb810f0e0e1984384421989d20fdc087885702021c1436187028347067c0d180448427013410980708347086402c805f0346081616c8205041d068e0a4805909d21614261825f0345086602c84e90b0a016c04480c7018a13dc10484c301ba0bdc10c8989133e266c080839f0bba1e1210cc4e907ee043c38586c30e19043e08780c884270bdc488407780ee07f2102c1c51675037613380dd036614c2100c5db066903762e785c70b9a099c06e81fd89a608ba0f2c005038633220edc4ad06a907560818101130d03e60ed80f8839b0be4183830910bd068e1fb80c98b9603220cfc0cb02f3329c27b41658a12265442e831512dd054608181d4829f0b640fe82d4829306cc0d7826881330c1c04b809902a104de29484c882570c241ac4117831e0c1c04b8099029103b6183830910a5017e2e785c70b9a16fc02f40eb89a20dc2073c3ad073e1d0a071c4d30455033603b818880bf12bc0f2404580be13ac02587d70096017c2758045140a038c10980e7033e13a450684e50199039e02584e9141a176414187f7149a1f3a022c9a9009613ac109805f09d213940d183d301ce0114141839d0ff9039e14187fa81c70a0c40040d9839e09ca066c9a907a6011606c86b28027139c27480cb008a172c645800d040a004c0bc80cc814b0b64100858b0222143c16a4087834612842dc80a5010d036660281cd00b6032a02fc04b0506017a064c2051915021e27485cf0b9a172c645810f001a17e2042c4471479017e274821309d6012c043805f12a203244b48a3d052e04dc209843b12b221444b380e7061602141b4814f0c2a1a0434385ad054d0326064830500450326274812b12a1017e04384e9042613ac02589a90b8e16fc07685db032a0364071833500be196c32982970ca2193437f894f109e322c225814b0a4625942d280c9063a24e2071c305108a04dc497405f832a176c19a86570ca6191432680e3026e255c49786b10c8a183402589a901d6017c28c82bd022e24d42a6823302de16cc1728939063a28ba071c4e509d2012c424884f1096068c51e83d308760db44268369108a03ac15e806504662da206cc0ed09ca012c4d480e3046a0bdc18282fb05120364160819f089608641a781648513171c2df8a57108908d627485c70d06198420a86fd109225340a58c8a81c7012c14480ed09d226a411a830505f6038c06c82c1043206cc64542c18df6322a071c4e9046a0bdc26f84ff108a0b044958453032a176c21280e319550b064918a2f124908d63418661084a252a09bc449147903b602589a90316176c18583350cb6186411a80ed052e1bfc09b8c8a852f111451e41378616139427485c706a2104c2108965077a04dc16140ed8bb6062c18583350cb6186414b8a3d082610ec07680e712aa021465742978bb60a9c4ab423580960c2c16740d98dca322a043c4e9042613ac02589a9046a245c4b6830d01b2214450a84dd010e25a451e8ccf02ba306a043c4dd09d2021c01140d992da065427284e709d2137404280d912d228f44ae834081b313a44a8839f01b1097e0bc8620846b1394274821309d6012c4d4829704be19b44a98853033e25241ce82c112d628f41e98ccf02ba08d2160c4e908c6288a12fc4e513520a5c27384e9042613ac02585d3058206541868a090cae1954358869d062e097c4b08a3c84bf171c42786ff09ba322c0a58965083e097a18bc4eb09ee12d4508854e85831754025429789ca139c274821309d6012c18b835d09ee12d414b89530bb60a9c4a482c112b60fac4b14297947a258414b85d30826046c49542978ba60a5a1aec18b009625ac1858a090cb6186421b8351935a24ba18bc4eb09d2012c18b89530616198218bc5d90316012c2178a0a842713ac025821305e70a2c389421389d60c5c10940d981b2008a109c04b0506012c27482f31352171c1a886d30eea322c18682130ee206543ba8a090caa1a7432b867d061a1da426e8595149d084e4dc82130d061cac3b5841702961dba1a8c28b00950c5e025828b062e012c27582f309d226a43b4835113c6235c3b24351832a176c3698c8b0eca0c1419a865b0c320d440c6872a86a3) (ReplayFast.packedGroup 6 0xa5c04380a70a2e01dc5a88c1306fe3052044c7250e3e1c8439187150a2e04f2026c4e9011a068c006808d00ca013402281b700860c6402a812f0b8e0bc42378149050e022403b812a8113010c0228319036e05240448936809b01140db8043063205240264065857a0eb44eb8064811b13a4006801d001a13a40228043036e171c18c866f0b5613942738055025e0bc428786a9011a0a3c0a480db032e1d34346864913621aac04b830901121e2a04bc043008a0c640db8149001a02243bb408d89b60782042c08105a5013616380770112023414389228087011402181b701ba01340a482a7008a13940db81e50685013604284e9009a025c05280d9011e029c18082870ffe26643fd40a7850e1fda026c0d9001a069400580c505ee0214274804d050e213c4248999108d013604280c7001a069406c800b009a029a062c045036e010c0a484e709ca171c06240a7814e0a1c42240a7858e13a41438929124e029c361400b836e01140058054818f021400682bd075a036411a8022818b03146424085810a011402184e5036e03740f28149054e0d0a042c00d09d20214390870f0e321c5438b83071331021606e800d09d203a404287350e661cc416786c2810b0034274804301ba03a404281a5018e002c026c045036e010c0a485c70b7e176c08d841301921682005c1b7001a01140e284c304d207f4039800b0099031e2e385bf018e169a074c7830e5a1dec3be877905fa1b0a06ec045036e010c18d8cbe81b3011402185c7063632140db80550292032627384e5018b071c2414085857a1cdc04280230f3e0c1c3614055838a09b2021c04300aa021c27b84b5050e0a5c3fb80dd0a2e02fe259854e816b12cc36240a5850e1f3a04bc2870ff9023e14387f880ab0034021870f0e4a0c3c29e87230ba6015438a868f0a2e195c32a86b10d3a1b1447485b30e3a31dc1f584350e35022627384e5036e01142e5826d04d601dc0e181c5044203e203bc4e709ca06dc022826d04d6070c0e2822100ee120a021c043001a022410484e909be064c14385db10a61b8c3738849108a211c04e851706121b2c02883a50cae196c32a83a710ae183435886030ce21a7429a853701fa03fc08c854f017e0e444e380e9096e1822044c7370e721cb436586570d62145c2a784b509ed01ee1bd839080b32d2c05b8af48087022402c804300aa0a1c0b585d300f6174c0a88041124d01ee052805104de24b449540598112010c14385db126603b404b86570cb6183430c826f016e0322021c08900aa06dc00680430e02049c0c584e90b8e319c32d86190ce20164192807b036606d436b86d30daa0bd4072811f016901ee0c58c670cae19140b585d309ce139404784830a2e03940a882bb01f60a3c03d83eb0a5a0bbc3d7407b8f5a088c3db4059808a01640d981af04c9016627485d302d601ec22c818b18ce194c32d8619018a036428b80e502a201641f582a90f1d03662e984df0efe1de41f58af70a721e02062c18b18ce195c322816b0ba6171c047851701ca054402c82bb01f60fac147838d0f6d023e27384e509061ac433e877f07d61e0408382c305321dda03dc77d0f4605441f587a48087003409380890316015427484e709ca1b643ba87ab0f0e176c10080a301ca054432b865b0ca61ef432286190c7a010c24183eb0a5a067c3da82bb00f60a3c17787c2808706dc02284df0b960714261804304da09a40888325042e0b9c06c82d48113022400684e900ca008c18a808104b9022600680650bae015401181510f760fac08740858f520a1c4a84065840a1f2202cc0650a5a2e0a02ac4e9001a171c02c80c5011e003427485c700b2031404485db058e0c4c0c982c1050e021413386cb109e253c32b865b02d60394306867112ae03ec4b283b900aa02ec05e8115022d015626f839307220d2c1b38054807700ec0d440c5801a13a42e3813900b1029e2ec80c50282029a09cc3ad04bd016602c87c50e42176c3e387830e6a14f409382010a2e0544072816b0cae196c3dc80fb0f62191430c87bf05760ee414782a90f2204e41274059833a016438787150e4a1c64347865b0d220e7c2f84059824e177419a865b0d220164355827305c2272202cc05900450c4e143896a85cb014408c42e18ba61b02167c30705f21cba14bc28710050976143894704ba25420f0c0230f521dcc3e481e10f81099e143896b052e257a06dc7710f4e1f1c3c186cb01b6196c3d886710c3e099c3df42c7850e24ba161c98111d20ec4289810a8583027404d894e857b02243e2409981ca026212ec05104b906de0db84f6854f111433b805b80b6322a14bc5170ba6066434784b311d10a2651686c480870b6402142838d5e1b12139c39f0f55099e0988441081d097e0cd828708d203b442289b9126508560cd828708d2085434782f91279085649282ff1265017e0ce863b033a11a402f878705fe1de202fc4690d1e0be43c94043842a083c021805e846b0a1c34282f91275086623187c909b606742ee8a50842710ac641405988c61f2402c819d0bba1a3c32d869109b60d4a104c28710a10816143896c83ab10ec2d041b7898632a20d1c2871381067e28b85190f69053e223808a824f049c184830f0e59049e39c83070f0d043e39187370f9205ac3d940dd850e066410087cf061e)) (q (ReplayFast.packedGroup 6 0xdc2534297806e1a9a148c037095d0a0e01b856284ef00dc6284267806e17420c4c189006f099c151803684e711ec2974271801e08b2137c19d0a72017a135c56705b9099e230845d04ce0db41598ca704d5099e2e0826704d611cc23f847d194e0512135c26b13d20df4534426b870e0dec4ed426788e611742308c3b06dd099609283690712199c3358681072216d420142618e02322c27c405d800a017204cc5d7086e020404c41478856051a12fc3cd0d9d0976215841f12f5096615c8b7884ab2ddc5b582af16c508ae040817480f301e426c822a801b066c006425181aa0eda127c5cb0b7e15a2122c31f02cd090e549824904962d820b5c16b174108760cc821c842f0e0410b423f863632ca0bac30f02e901362bc804c80a7027402941518bb605420cbc50b032d08061eb8c5882d3116c0b4406f80de0802000c00113f508f60008a6c8477000450742378002277211ac00114e1089e0008a6a844700045394099832a0262110c3ad0e79087e59a823b164d087614383388433048c021421786f60e1c5ab42158aa20ff44c8421382f606040b0816301220c8a104c5e50ace13ea102c57f0b0604e2064c0c916e501de2ee80768403098408f412f825e0fca0ffc57b063632120fec5e109e907ee1848c28834f179c27c40c7869a031a034c56d0bae164200fc1a7003e01a42d841c5834e1234265897d038106960e281a48077128c01d41f789d20e520f9c45118a507c6238847b097a0512076cce701da05820f2c28d0ea907361468728834b06940e6897283c30a1c44241db8856109445741d38e9e0a3443741c78a42149424141c5861e06920e1c3a11149002e275800a837b178465041b985ee06e4123824c83731a8c5d68253168906d602584f483672f941568b76835f26d41c2838707a230220d5c493043906a620383c282bf058c627815e834b073460741a388f611d4263419f8a8a120a080c1010be9065e01989b303de281a0bac5d7024a108c1384043875a010a0b5c2b1175d00c61818030819b089c03980cc82d30cbc2f384eb0ba1051664584f48193032459081451679019e0d580670bd100de01b81d1142500de1598ca7006e270c62582b2806f00dc532845d08c20db41b78473187500de0ba8a87091e278401b81f5148500de034833d006e007c0b581a7037a188c2f48169037105d64f081d314ca0de4537403788be118401a8037056d05ce24783c5012d05ae541824b148505a606a80d314a605d453a405581aa0f2428083b680630a4429d856f0506191c326805480030004018414b801211dc1a2400187ae0002018cc59000100be66d8334803706042084001805e00044d4801b02de0004017838314fd00be01783810706329c4f3402f82de329c4ef83851501006e65489e4800305bc00089a907020e141a2802b13bd00064d4814b02de2a04000802f02d619e4315834502d200c4500801b143100be1e383cb068e00bc500416b9352052c0b58a79079a0d1c015838313cd05be4d4821c80030d146548b3b068226ac00083cd137d006e15c801a82d7115422b85010765052e5478385070227ac35e8a84829300c424c8c04828f06746694143865a150c2e84139898212f4241412f8a8215a2095c5e709d211b40bd8398824f001c267411f85d60a6a08dc47908e6131a08cc5150a35045625581e281eb0d042498ca080a70a340cc83a500a503ce07980f51935044619c81730cae183407e410f86960f8a083c19917aa030a07fc4e90bce13ea07ec193055503ee2ef85a080d7138c22a86570cb6194c33e806b0d2e0ffc1f040f98bc213e2013c027050213c40ed40ed805e0d0a074c44b0b5103762e385bb09e901de0ce807681b7130425e857481b312fc26185748193050c0a38b6e817f08dc05f40c789c63372062c4d304ed006e00d83d4816b15f40a5407b816a01ea05fcb1f018a2ce411e8b44816b02d412c824304aa2c9205ac0b5165608fc59b40b584ae02fa051c0b50145031658f823f167102fe1228259173501f60ca807c816b07ec0fb81f0814f0f442d240a5891e300a051c0a515d6028c55d40a5814a07cc5c740a583f207ac5e940a383f207b456840978a02147a047c19119c10236128824b16ba09241284089974e095c5a04087846e012a042c3f913e60fda03dcb5517ba08f45e040778c763152032c287124d017e05a868e80ab087c0b782e2809b10fc2d0404383360212006c515084e07fa005c00d008a010c0db81a109ca01340f2800b068901360068045008606dc0d0812f0632057c02a8168801b16fc0228043036e171c006831f00aa169c136844b03860d1a009c517017e1b2a006c4e9001a013402f8065052e021c053808f0606004c2e982870332080410987fe80cb1c9439087230e2a00742e9830908560674641820080bf13a402f81a300be019403b82c70626176c02684e909be145c16082870d960c2449c894f0cb619542b786710d3a31dc03d858e80ef017c1d6805f00ca01340c9874d0d2a197410a4065801a019202fc04d008613a40068077003a02242e384df00be1f1c3b887a701b61b2c051836705be196a02fc5db00bd02263c187870efa1de417f866080ef0af410c8022809b011402181b7029213a427384e5001a171c09783190cde0bc402a85ab0a1e11bc354804d0112) (ReplayFast.packedGroup 6 0x180432b8053067220dc2d7810f09dd041e08383ef1081041e41a83eb020e179c0c485db054a1ca40288839096a04744174107820e0a941d58728820f0a9439480c7832601442ed8111020d01de025883500ee210406382a509d21ca441b87cd04ea01440c986c90bfe183433e88d910760fac32782e4818f031c41a4077906a01dc063c0c709d220da063c3a504b901de03b883f106a012c15284e909d61ca441b882d0f9a01440c986c90bf619ac06383ef107509d641f807784e2012c03b4273907e09c61d6825d854a1ca2030c0bf00c209c414f41f9855225020e6c025039907a65f18ae103f22e820e6c1cd103107760f481dc84ab3204447425388e209ca014c029175a121c5d5403f807e223a126c2a70499033603d80cc849b237c46288e50c0a236a125c2a3081509261ad88e6843f0d6c3c141e183c2087a122c15317cd090e39a842b0e71081e1eb8c30840b0be444d41e184ba10544bf40b783c2223a043c087016e20aa0dbc1b710d221ac20f8866817708143df841f0f8d02de21688c0816702dc05d80b2840b10ac20a87c2836f10b4102412f870206da079c4d3040d02f60a5812e815b03cc056830b01e502ee05e80bb1535081e13c8a2882c70f440b14205886e081205cc7a500fa1c62059cae901722d0a057c21105b9009e01380af01660d5a102c421134907be103820483d307bc0f48ac6826b028c162813501c102de5fc8b5b016e2c3a120c5d90a9908ce41480810e9106ee16281ba845f112c1224229935e2e9c5fd81f915cd0236054808c844b10cc218882a843f09744c1420b850e206a103c249017602f454c4205967a2fbc05c8ae483eb0ea41d5875e83e3012c27c41eb81b231220f0c309118101d603a837283b30eac1d48746838f148c294848282af055c0f0874083870a1c44340e781ce070c3a3408381062a5c5a681f9165102c61cc80b119850166638805917cd07163a083ad114106e624b83da805f0c3c01741a98b1211f40d440eb97462db415c8bec80c302fc173806080f308c403c401181d60042070c0e104a906de1c2837716b106d60db81b9036a2d120dcc38506ee2cfa0dbcb4117ea0dfc5fe41b586f22fda0d8c42d10c90046008826680f301e405f419f854a018a0c7c2430579029616883050149062601281b4803713b400d417f880e0f3c2398373001e11d41e1401f867a007a025c025009505ae146807682c300945b18b7504ae2c820abc28d0509050e1348143045d054e57a81f5176d050e13482e704d900be0c785d7005d04fe6538bfe822b04545748bd103d62ea201cc4c5007217845ff899303e2093414b81c6826f052c25a80d9026e153a070c0e102d5049e2f085a6822b09dc56a81e9159103ce08a80f3024d04de2898c84825f036c2ad8c84824f27bc48f411586120c1c42141138bb60cca079c8eb137220ba02dc13700b5032e19e81c4815b0c14186885a815310542168824810f10ac04340a585f60c2c42a4093885a1094410408d917210844134087886e209a03dc02513a6291c12b8a0680df01bc196823905d20622037c32d0452033426b82c680db009403d806d04a609045cb406d804a087a030c02503722e9459e825717e500a624680a4804b0094197814b09ee04fc11884eb0052130425e85e50aaa0a0c097402980c200a416e406182f2021a022c74900a2228a012c23100520094150402989ee312c030832f046213dc2628045011a179c09f8029040609f433180ad023e099c0bd827b0986052c0bc806d0a92067c1128321064611240b080f307e901b627b8029098a0b62014c08700c208c4012808d0bce13dc262804500da024c014820d03b2025409f800302a6055c0938233065e01bc13a811304cd023603084f7036e02a41038203029a009400e808c815306dc043c2c102fd018611884f7098a01140d3813f004a0bdc52a82f3144e0a2a012c24b0bca13dc0128c95095613ac5a3820b027e08c404384b100c2047c0a14087804a092c118820b09ee179426084eb192a06c4054832f02f204fc31c82050a8604540018344804b092c2f284f7098205e41058231019613e4012806101c6021a125c23102f213dc0658495049605fa13bc1f503de2e4a125c20b05b9081625e820505060c9a097c12f0645082e27b8ca7041504be195826704ee04ba105c0cb09ee08c424a820b02fd08e626b82c2846708e45ec8233177508e6125823883130624163c2cb04cd0b0e175822885170a2c4f142b187a2113a127c599049d0a465de8bb105622d920f1c29103c509962108264825f15fc2414015825e0fe2006c19b001a16cc00a42c184620522127c59d04cd067e2a3819e822706241f38112836715642b28266827f08c40a481b281e304fc078424984922d4a126c24f0a19092605d80b715f5091e2ef85a2836713dc653824d0496091c124817916a905ae0d9816a857b2ebc1a48c02811302340448bfc85772cbc4488ba8856f060c0be8160856716f42e584f883670ae40d942ab82fe0aaa082c48f00420412155c97517d50aa61438798850b1d9c1428740854f237447383a311bd0816195820504cd0a9627b8ca70093312c065401b86d6160400d839a808f01240238188852b0ac414a42a386e20dbc26a840c806f00dc27e40cd806e033214dc0370549050e01b81428533))) (q (q (ReplayFast.packedGroup 6 0x15418e807b007e028c010800f004a018415285870276027c01d80bf005203c40c781610aee08b41e5805d002e0042007c2cd00ce00ec05f800f05d9028e02a815d008d028608f8b6b17422f8424783cb020a06fc31380ab0bdd020e18e888b05ee0a3c35f8c530bd62232030c0e1058a03aa023c4c909e900fe27a85c700f6015417b8091054a0634264841302b205740aa8047004200fc34f80e6807f0084012803f0292009407080bf09a60182039c5c5047201cc140407b812201ec2f081f080f7024403d80a5031a0a94048805505ee0c7414786bf0bd6029c050807b03320cc4329864d0146020c2b382d7035a052409a40a78ebe1d4c3ae81f30b1902960a480e0814721f443940a1812201ec16e8083829203aa03dc05505ee0244152818d0e9e239c2c6865b0d22063447383ad08010156074818d023a02f41fc402b8142087c124808304a9000610082350446028c11b802b185600041a184551952126411d805500f5028e11a838702de08f203dc3cd044d002e00584f8808f011c03d40a1852202840d882ad023d02861578258802302940f44007800e004204fc007049d01ee00381e2808f001c0234067800e0a6a02bc007053100ee0038266806f001c0a58c49052e071a01ac007006d00ce13584f48043079c0cf81e70396028a00fc4e909de02c2003c1d10066073c0038c17041a312c1074007800e0cbc09f81d1021e173c2e184f504da1ab401085c90656170c1e883d7003d00863678bfe803f0adc2d08324800f001c61880070932007c1318a4713a60f441c38a40803f007c2e4832b0b8628d401080a7034900860be818307b2058a00fc207000f00cc503800703da05fc5224007800e29245b8801f0042152c5198033039e02ba010c4b5000e292409b854f0d6e197401082f70225008603d89d3000e2924615817d0306057c136813c803f30ac4f88a071466001c524844d14620ab400f855d0045007e0198a45093e281c2448c2b13e2001c524844d14620ab4010865f0c4a17b425c4007940e30ac4f880210066123c15c801f148a127c0f6865f0c4e1a6c01a8a3f01be28c4281803b0a3a0f2c52086bd148e01ec0658007147100ee61589f10a9600d451f8033140e007c52281ed0572008432f86250bda28cc0e7832d05b608440868a37148e0d7c51d40358066281c00f8a4503da30ac4f882b90042197c314859f0c4619d428083c902e6094461b858707f6108c09d82b11481007e5038c2b13e20ae42478021006612d40bf81050c46189c31686750d36007c51880df147e140406a83c902e605ac1da8be90ba603bc090803a803f281c61589f102fe0414313869b0c52167c311867501a218b40198a33090a26dc01a84b50572123c01089a701a6140c14a801f147e0f240b980fb04a22ee461b816b17d2174c09480ef0316040404f80a0803f00cc5198485136e00d45038c2b13e205fc082862309260ae4247802106560cbc1e68c35068e274c03d8003003e2f2451c8a3700ae0cec0338a2082ff312c0cb413d80a604f44f841578a061902080c1010d6e190a0a2c28d041505063a083a1113904f60a08a34826700940f28874821b086c23883e4800f05fc1e78347000a001c0d44097891a19e433a862b0d4a070426e809680ab0ae424585010792187402a40fb867e064a039c18700e501962f18064816b179c34f40718a4e03ea032c57903a900361528157021a00c400680708063055c00581a6801b01940ab819d028a002c639800d01f21e84184851703f609bc09e86570cb619540fc879b0d621a4434e81330f2e0a241dc8c7308c60194209842f131e1cc43c6827f006216ec05a8788801b0a1c00680f91291003614383090a2e09bc006813d03f224fc4a1863f108e0726319827e80cb01943bd40b5865a31cc0ab800b029601c405a877b0a2e09bc09e81f90f361524133857d04c102d60ab814b050e019428b8309027a00344a1893f016a09820a2c10d02ad037606e814b0bc21684291814483670a9400e4121824226c20d8c4f702f22c8c5c681ab070e2e220d7cc4b09ed06b60f3819e832b065421b842b10c506560d889a080db059c0364193835a077a078c02505762d0c12b8c00815715c414980aa80e701cc0784189882a107c4604027804e13ba0b5c50107bd04de015838e81df140406a86070d36025c077851d0ba6085208fc4f7194e30340d78b48821f0a941504091823e043c24b83d70121043e09b831f045e043a09bc3dd023f0c7c0748c3104da0c7c0748ce6823b1bc40fe4111831a0fe2048c091068d043e618826c820f112c36740f38922094c26340db81b60372078c11f01e6099a064c1e7033e25da036c06d0192014a056c437085a247a03bc1dd0391014e3e68053107e01dc13880ad0d09029628180d301e101de029883f054a1ca4083816b10320a940838053107e100434a865d0bba1ca403b810f1082029410e882c814b0cbc01c81b30d0a15ec052410f820e014c41f84010d2a197434686b118aa1aac17b85e1026e0622083c05304e503f608180fc80a709740298979105a026c0c981071076040c41a805101fa183c1d58c6480a7041c41d883500a60a94394810300ee03f4305867b004e1434277884111b220da029c2a50e520654083883b020620640e6883501fa182c307860d0cf6) (ReplayFast.packedGroup 6 0xfc44134011882610b405480930af21f2c03880190dbe0a94624812700b61c9c2898011075a14cc00a86ba8043009c40f401f87d6208a002c5270009006e09181168033008c45f801f105206344618021054a1d2400c801b054a1d240cc8023117e063446185d7066e195434e85e70342053c2f9838b115a22ec209811900d1008601188bf003e20a40c688c30fba0a943a481990bce00ac63386570c1a228c07e88b507d603d200fc13b0042007c3ee4021804a220409d82a50e92008c45f8233005200b4453809d004210ec13288ba80430a940128881005a229c01487dd00c60114152874903320dd45878b13110e00641bd8020805b0a943a48029027608cc01188bf01fe0dd425a88870bee17fc2fe86650c2e00b409587dd0696228c0228362805b008c45f8413088a127444c80f303fd00a61528749004622fc1d080b5114d009611882a50276009404a874900fe1f7403180451529008e01182a50e91008e3ee802d118600a44148221004500b60148829054a1d242ee802f006200b42ee82a50e9200a4414857b0636049c011843f060e22ec0928042806300a441488ad085200b4152874903222fc4345861700460c1c4708c9711320064275823e805f226417e8218805b00a44148881005a0a943a483ad110200a4414842d00fe00740c8802f08ca0302017c029105205c4047402d8622008a014c029001e230c0a3802b8036230a014c2a5075a1d2200fc8c310520a943a480990045006e1848022802b3224120400d87d622da004c22900ee09142b38c7e800f080403240058bbe0132001c17907ae0f341e88007054a000c0d983eb07e2022c1c585e702ee00140048015001a0eac1ce80b90f51003615281b30116002415280630a7a050400687950f361e7c3cc87170bb6126c29c810300d60dd43b3400d874221844cb8809010210840278a9a8013002400687950f361e84398817506d20c3c1c2829c801b0e84430899704562672004c3ab073a1ea43d287190f56010439940058496103400285c7180e13ca001c3d1079a000c274812b07320604004801b18b613dc0c0840d0b8a06140a5800302720212004c00309d20e640fb807508f211cc26a84f7006a00a2003c4f70012053c00783d907a205e40b38003180e001c0d9801d09d20e6418c821280130f440bc800309ee312c0e88049000e00240d9802d09d2007c08a80f9032a0eac015400989ee001c6038009000a05e4024849307a2000c1f8838b0256179c64681a30052046c0bd837100ae198c645812f0ad600c400680f9073a1eac3998437005d002e0c4800b117900ce0ed88c1086222aa001c00309ed00361d5800c8007000c367402d83b20712001c4930952301c014800307da2efa014c007098d008604d80c31882196200ec2a5003a07c42f3802503ea04ca00ec04b003a082416e801d833e31ac0f885e70bc200940a9888310fe100434a865d03f6074a00bc18b1389004e00384f6801710ac45c4007854a052c10081ab03d61b3c1e38c07000a000c65386ad1896074400b825f0986131425f81e7002631ec00580b3000e179c00e8021170e2f0c6118c251842138460f87a70f3a03542808097069a0ed2003c2b3000d002e3568ca70d9e097c0d58201180e0014009863305660a940a581eb0986131425f8029005a179c003c00b000e06d2014c6ad194e1b3c12f81ab0402301c00280130c660acc0a581eb03a2312c26184c50052179c0b4814f001613e4272810b0286038c194806c80530744152801d011200a415185ab025a09a40568052805306d410b8672802718cc15982a5029607ac1e381d11896130c26284bf03ce12d427480b5005200b4019816707820bdc01b805904060534009881712d62684028828707562b9a009c41f1346204c00981e0806f0eb43424033836e033c1b584830a2200cc21680590406053403c814300a500ce4c7816501ae07ba016c0bb078200ae121842d086e1f1a014c0b5002e0a9405980210f8a1f1c3c184e10a2e2d7c1c28c2680432fc434a865d004213841d481fb0f41008634a865d00420ea43bd4021970e2f0c6118c251842123406a817302da06fa00cc28d0385000600086968023166c2cb803a801f03e400880210122003c25286cf0096052c0e384d1036900460088021094a171c2e58037001e008424880188043004400780210a520372010cc59001d00460dc800f8022003c01c802108960442010c00f002b052c2f081eb008d00460088c87020e264a008c055063a0c7c00881d11856003c0a5818d002a012c26484e909d6104c221844b056a02fc12680e1037600b43678210802b027c0f581fc80231784007814b002207ac06c825a80231784051400f801e00540ad84c900221784019401580220b740a580db048d00462f0800f031a0f643568014801f024403d800f002203dc65382aa802309ac007c5e10122052401480a3033e005c010800f007e0afc03d802500aa024426485a1031e05840398061002100a60cf8021014600fc03d802500aa0c7417b8091054a06342098159037a033415a8185021201bc033802a8043028c05f807a802301ec0128055063a0bdc0c685870276223c445858d0ca6193404180a102ae0f2c12a400f814601ec02a831d0122008400780c5017d003e01f8021001e0b24064400f8122)) (q (ReplayFast.packedGroup 4 0x4c0028001000a0804615816f03a213840bc81af02de004c15280b30e7d00160e881e7035a0022000c005001e001420980010066001c09881a101d9001e0008007115e106c45e40078862107c4544001854a001c215800d0bae1d1c0cc888f016e00042d98011002d00060068007085602dc15285d70022001c0068005054a10ac0058015016e175c3a381990032319c32980010a72072445940158b6e0034003842b016e223c15287470332005400bc05f0031005621585d700231d1c1f688a10fb622cc0288a1a801b053c0024007800a104c04582a5000a002c3a588c1075a066c2ee846b0d2a197462a8685043a0074444803d040a224a002c2a5000e00141128821086e22ba003c005010e001c3e583f1003e1c9c1f58019103a01f428280210289001e0028087086e224c3ef800d02a20092002c413002200542198007011a22ac152874701021f6c2bc8017000a049c00c831b111e176c44b80e50035005e2bc8005024e223c190898f0fb60ee445981030032008c33f8613002d008e1d883b9130222ca003c2a5002a104c2198421000e22a444f87450fb201441f883eb003222c401181d6804b0fc400c402385ee0bf462f8894802b004441380151042106c0038824802b00541528019103a1c9c1d587cb018e0dd40a240158022) (ReplayFast.packedGroup 0 0x9ee000400186ce8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17066 : (runProg 6 (evenMask 217) (s17066,get4 s17066 0) p17066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17066 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4964 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z6163 u118 118),Z1004,Z1004⟩,⟨Z2318,(R (R Z7562 u88 88) u118 118),Z2318,Z2318⟩,Z3395⟩,⟨⟨(R u38 Z262 38),Z5206,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1180 u88 88),(R Z6695 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2538 113),Z3733⟩,⟨⟨(R u15 Z518 15),(R Z5381 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z6838,Z1506,Z1506⟩,(R u49 Z2920 49),(R Z4414 u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z5582 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1938 38),(R Z7117 u28 28),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3164 127),(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5066,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,(R Z6294 u88 88),Z1057,Z1057⟩,⟨(R u38 Z2357 38),(R Z7819 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3467⟩,⟨⟨(R u15 Z317 15),(R Z5273 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),Z6733,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2607 49),Z3823⟩,⟨⟨(R u15 Z619 15),Z5417,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6887 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2992,(R Z4747 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z5785 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2034 38),(R Z7202 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R Z3224 u118 118),(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5086,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1084,(R Z6386 u88 88),Z1084,Z1084⟩,Z2381,Z3553⟩,⟨⟨Z377,Z5309,Z377,Z377⟩,⟨(R (R Z1364 u28 28) u31 31),Z6753,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u120 Z2684 120),Z3875⟩,⟨⟨Z688,(R Z5467 u100 100),Z688,Z688⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z6952 u88 88) u104 104),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z3050 127),(R Z4774 u100 100)⟩,⟨⟨Z889,Z6014,Z889,Z889⟩,⟨Z2125,(R Z7246 u118 118),Z2125,Z2125⟩,(R u127 Z3251 127),Z4896⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5149 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1110,Z6590,Z1110,Z1110⟩,(R u127 (R u79 Z2447 79) 127),Z3642⟩,⟨⟨Z459,(R Z5333 u90 90),Z459,Z459⟩,⟨Z1454,(R Z6793 u88 88),Z1454,Z1454⟩,(R u63 Z2824 63),Z4126⟩,⟨⟨Z719,Z5497,Z719,Z719⟩,⟨Z1828,(R Z7036 u118 118),Z1828,Z1828⟩,(R u108 Z3114 108),Z4797⟩,⟨⟨Z966,Z6088,Z966,Z966⟩,⟨(R Z2212 u44 44),(R Z7497 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R u120 Z3292 120) 127),(R Z4937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5013 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1012,Z6182,Z1012,Z1012⟩,⟨Z2342,(R Z7614 u104 104),Z2342,Z2342⟩,Z3418⟩,⟨⟨Z276,Z5221,Z276,Z276⟩,⟨(R u32 Z1193 32),(R Z6702 u118 118),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u49 Z2545 49),Z3758⟩,⟨⟨(R u79 Z550 79),Z5396,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1513 32),Z6859,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u113 Z2947 113),(R Z4574 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z5615 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z7169,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,Z3188,(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5071,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1071,Z6334,Z1071,Z1071⟩,Z2361,Z3495⟩,⟨⟨(R u79 Z334 79),Z5293,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1293,Z6737,Z1293,Z1293⟩,(R u113 Z2623 113),Z3848⟩,⟨⟨(R u15 Z633 15),(R Z5423 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6905 u28 28),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z3008,Z4752⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5954,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2041 38),(R Z7211 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R Z3228 u118 118),Z4881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5094,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1088,(R Z6398 u88 88),Z1088,Z1088⟩,Z2390,Z3575⟩,⟨⟨(R Z400 u88 88),Z5315,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,Z6760,Z1376,Z1376⟩,Z2700,Z3880⟩,⟨⟨Z692,(R Z5472 u100 100),Z692,Z692⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6970,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u127 Z3063 127),Z4782⟩,⟨⟨Z913,Z6026,Z913,Z913⟩,⟨Z2146,(R Z7288 u118 118),Z2146,Z2146⟩,(R u127 Z3256 127),Z4903⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5186,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6624 u118 118),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,Z2478,Z3672⟩,⟨⟨Z473,(R Z5338 u90 90),Z473,Z473⟩,⟨Z1481,(R Z6802 u88 88),Z1481,Z1481⟩,(R u127 (R u120 Z2840 120) 127),Z4254⟩,⟨⟨Z723,Z5504,Z723,Z723⟩,⟨(R u38 Z1873 38),Z7074,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3119,Z4805⟩,⟨⟨Z971,(R Z6096 u118 118),Z971,Z971⟩,⟨Z2241,(R (R Z7509 u28 28) u88 88),Z2241,Z2241⟩,Z3317,(R Z4944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5034 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1019 u88 88),Z6218,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2347,(R Z7642 u28 28),Z2347,Z2347⟩,Z3437⟩,⟨⟨Z290,(R Z5233 u90 90),Z290,Z290⟩,⟨Z1236,Z6713,Z1236,Z1236⟩,(R u113 Z2569 113),Z3762⟩,⟨⟨(R u79 Z557 79),Z5402,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1517,(R Z6866 u104 104),Z1517,Z1517⟩,Z2961,(R Z4735 u76 76)⟩,⟨⟨(R u15 Z762 15),Z5685,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,(R Z7181 u104 104),Z2001,Z2001⟩,Z3200,Z4845⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5075,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1076,(R Z6350 u88 88),Z1076,Z1076⟩,(R u38 Z2365 38),Z3505⟩,⟨⟨(R u79 Z344 79),Z5298,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,Z6745,Z1298,Z1298⟩,(R u113 Z2635 113),Z3860⟩,⟨⟨(R u79 Z648 79),(R Z5429 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z6915 u118 118),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,(R Z3017 u90 90),(R Z4758 u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5960,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z7215 u28 28),Z2083,Z2083⟩,(R u63 Z3234 63),Z4885⟩⟩,⟨⟨⟨Z159,Z5100,Z159,Z159⟩,⟨Z1092,Z6434,Z1092,Z1092⟩,(R Z2400 u102 102),Z3613⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5321,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1390,(R Z6765 u88 88),Z1390,Z1390⟩,(R u113 Z2738 113),Z3986⟩,⟨⟨Z697,Z5486,Z697,Z697⟩,⟨Z1788,(R Z6981 u28 28),Z1788,Z1788⟩,(R (R Z3096 u28 28) u44 44),Z4786⟩,⟨⟨Z927,Z6042,Z927,Z927⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z7316 u88 88),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,(R u127 Z3263 127),(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5195,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u31 31),(R (R Z6647 u104 104) u118 118),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R u113 Z2525 113),Z3686⟩,⟨⟨Z484,Z5351,Z484,Z484⟩,⟨Z1496,Z6814,Z1496,Z1496⟩,(R u127 Z2852 127),Z4286⟩,⟨⟨(R u15 Z732 15),(R Z5530 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z7088 u88 88) u104 104),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u63 Z3137 63),Z4809⟩,⟨⟨Z977,(R Z6114 u88 88),Z977,Z977⟩,⟨(R u108 Z2280 108),(R Z7518 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3325,(R Z4948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5057,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z6227 u118 118),Z1025,Z1025⟩,⟨Z2352,(R Z7714 u104 104),Z2352,Z2352⟩,Z3456⟩,⟨⟨Z300,Z5256,Z300,Z300⟩,⟨Z1274,Z6720,Z1274,Z1274⟩,(R u113 (R u98 Z2577 98) 113),Z3769⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5408,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1534,(R Z6881 u118 118),Z1534,Z1534⟩,Z2981,(R Z4743 u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5764 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2028 u104 104),(R Z7190 u28 28),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3213,(R Z4862 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5081,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1080,(R Z6370 u88 88),Z1080,Z1080⟩,Z2375,Z3525⟩,⟨⟨Z366,Z5303,Z366,Z366⟩,⟨Z1308,Z6749,Z1308,Z1308⟩,(R Z2669 u56 56),Z3866⟩,⟨⟨(R u79 Z660 79),Z5450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z6944 u118 118),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,(R u63 Z3024 63),Z4767⟩,⟨⟨Z885,Z5978,Z885,Z885⟩,⟨Z2110,(R Z7235 u28 28),Z2110,Z2110⟩,(R u63 (R Z3247 u31 31) 63),Z4890⟩⟩,⟨⟨⟨Z173,(R Z5113 u90 90),Z173,Z173⟩,⟨Z1096,Z6446,Z1096,Z1096⟩,(R u63 (R u15 Z2421 15) 63),Z3617⟩,⟨⟨(R u1 Z426 1),(R Z5327 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6778,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2745 113),Z4046⟩,⟨⟨Z713,Z5492,Z713,Z713⟩,⟨(R (R Z1814 u97 97) u100 100),Z7012,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u108 Z3107 108),Z4792⟩,⟨⟨Z948,Z6070,Z948,Z948⟩,⟨(R u108 (R u98 Z2177 98) 108),(R (R Z7432 u28 28) u118 118),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,(R u63 Z3270 63),(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5201,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,(R Z6667 u118 118),Z1171,Z1171⟩,(R u113 Z2530 113),Z3706⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5362,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1501 32),(R Z6828 u28 28),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u120 (R (R (R Z2909 u88 88) u104 104) u118 118) 120),Z4310⟩,⟨⟨(R u79 Z743 79),(R Z5570 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1928 38),(R Z7095 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3153 127),(R Z4814 u90 90)⟩,⟨⟨Z986,Z6140,Z986,Z986⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z7548 u88 88) u104 104),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3352,(R Z4954 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4965 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z6164 u118 118),Z1005,Z1005⟩,⟨Z2319,(R (R Z7566 u88 88) u118 118),Z2319,Z2319⟩,Z3397⟩,⟨⟨(R u38 Z263 38),Z5207,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u32 Z1184 32),(R Z6696 u118 118),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u113 (R Z2540 u97 97) 113),Z3735⟩,⟨⟨(R u15 Z519 15),Z5390,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,Z6848,Z1507,Z1507⟩,(R u49 Z2921 49),Z4438⟩,⟨⟨(R u79 Z749 79),(R Z5583 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1939 38),Z7127,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3165 127),(R Z4822 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5067,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1058,Z6298,Z1058,Z1058⟩,⟨Z2358,(R (R Z7828 u104 104) u118 118),Z2358,Z2358⟩,Z3488⟩,⟨⟨(R u15 Z320 15),(R Z5275 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z6734 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2610 49),Z3830⟩,⟨⟨(R u15 Z621 15),(R Z5418 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6900,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2997,(R Z4749 u76 76)⟩,⟨⟨(R u79 Z793 79),Z5864,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2035,(R (R Z7203 u28 28) u88 88),Z2035,Z2035⟩,(R Z3225 u118 118),Z4876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5087,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R Z6388 u88 88),Z1085,Z1085⟩,Z2384,Z3555⟩,⟨⟨Z378,Z5312,Z378,Z378⟩,⟨(R (R Z1366 u28 28) u31 31),Z6755,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u120 Z2686 120),Z3876⟩,⟨⟨Z689,(R Z5468 u100 100),Z689,Z689⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6955 u88 88),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z3051 127),Z4776⟩,⟨⟨Z902,Z6016,Z902,Z902⟩,⟨(R Z2134 u97 97),(R Z7274 u104 104),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u127 Z3252 127),Z4897⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5153 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1119,(R Z6594 u118 118),Z1119,Z1119⟩,Z2454,Z3649⟩,⟨⟨Z463,(R Z5334 u90 90),Z463,Z463⟩,⟨(R Z1470 u31 31),(R (R Z6794 u28 28) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u63 Z2826 63),Z4129⟩,⟨⟨Z720,Z5498,Z720,Z720⟩,⟨(R Z1843 u44 44),(R Z7039 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z3115,Z4798⟩,⟨⟨Z967,Z6090,Z967,Z967⟩,⟨(R Z2214 u44 44),(R Z7498 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3293 127),(R (R Z4938 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5017 u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z6198,Z1016,Z1016⟩,⟨Z2343,Z7631,Z2343,Z2343⟩,Z3432⟩,⟨⟨Z284,(R Z5223 u90 90),Z284,Z284⟩,⟨(R u32 Z1196 32),Z6706,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u49 Z2546 49),Z3759⟩,⟨⟨(R u79 Z551 79),Z5398,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1514 32),(R Z6861 u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u113 Z2953 113),Z4642⟩,⟨⟨(R u15 Z759 15),Z5626,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1948 38),Z7171,(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z3194,Z4837⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5072,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1072,Z6338,Z1072,Z1072⟩,(R u38 Z2362 38),Z3496⟩,⟨⟨(R u79 Z335 79),Z5294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,Z6739,Z1295,Z1295⟩,(R u113 Z2624 113),Z3849⟩,⟨⟨(R u15 Z634 15),(R Z5424 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6906,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3013 u90 90),Z4753⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5955,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2043 38),(R Z7212 u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R Z3229 u118 118),Z4882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1089,Z6414,Z1089,Z1089⟩,Z2393,Z3579⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5317 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1377,Z6761,Z1377,Z1377⟩,(R u49 Z2706 49),Z3881⟩,⟨⟨Z694,Z5481,Z694,Z694⟩,⟨Z1765,(R (R Z6975 u28 28) u104 104),Z1765,Z1765⟩,Z3071,Z4783⟩,⟨⟨(R Z914 u90 90),Z6028,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2155,Z7291,Z2155,Z2155⟩,(R u127 Z3257 127),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5189,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6631 u104 104),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R Z2479 u44 44),Z3680⟩,⟨⟨Z475,(R Z5339 u90 90),Z475,Z475⟩,⟨Z1482,(R Z6803 u88 88),Z1482,Z1482⟩,(R u127 (R u120 Z2841 120) 127),(R Z4258 u90 90)⟩,⟨⟨(R u15 Z726 15),Z5505,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z7082 u88 88),Z1911,Z1911⟩,Z3124,Z4806⟩,⟨⟨Z973,Z6099,Z973,Z973⟩,⟨(R u108 Z2269 108),(R (R (R Z7510 u28 28) u88 88) u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3318,(R Z4945 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5047 u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1021 u88 88),Z6220,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2348,(R Z7666 u28 28),Z2348,Z2348⟩,Z3439⟩,⟨⟨(R Z296 u102 102),(R Z5234 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1254,Z6714,Z1254,Z1254⟩,(R u113 (R u98 Z2570 98) 113),Z3763⟩,⟨⟨(R Z562 u76 76),Z5403,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1518,(R (R Z6867 u104 104) u118 118),Z1518,Z1518⟩,Z2965,(R Z4736 u76 76)⟩,⟨⟨(R u15 Z763 15),Z5703,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2002,Z7184,Z2002,Z2002⟩,Z3201,Z4848⟩⟩,⟨⟨⟨Z88,Z5076,Z88,Z88⟩,⟨Z1077,(R (R Z6354 u28 28) u88 88),Z1077,Z1077⟩,(R u38 Z2366 38),Z3517⟩,⟨⟨(R u79 Z346 79),Z5299,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R Z6746 u118 118),Z1305,Z1305⟩,(R u113 Z2636 113),Z3861⟩,⟨⟨(R u79 Z656 79),(R Z5430 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),Z6916,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,Z3018,Z4760⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5962,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,Z7224,Z2104,Z2104⟩,(R u63 Z3237 63),Z4887⟩⟩,⟨⟨⟨Z160,Z5101,Z160,Z160⟩,⟨Z1093,Z6436,Z1093,Z1093⟩,(R u63 (R u15 Z2411 15) 63),Z3614⟩,⟨⟨(R u1 Z414 1),Z5323,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z6772 u104 104),Z1392,Z1392⟩,(R u113 Z2739 113),Z3990⟩,⟨⟨Z705,Z5487,Z705,Z705⟩,⟨Z1789,(R Z6985 u104 104),Z1789,Z1789⟩,(R (R Z3097 u28 28) u44 44),Z4787⟩,⟨⟨Z936,(R Z6046 u88 88),Z936,Z936⟩,⟨(R u108 Z2174 108),(R Z7317 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3265 63),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1155 u31 31),(R Z6651 u104 104),(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u113 Z2526 113),Z3688⟩,⟨⟨Z492,Z5355,Z492,Z492⟩,⟨Z1497,Z6817,Z1497,Z1497⟩,(R u120 (R (R Z2906 u104 104) u118 118) 120),Z4290⟩,⟨⟨(R u15 Z735 15),(R Z5531 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7091 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u63 Z3140 63),Z4811⟩,⟨⟨Z980,Z6118,Z980,Z980⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z7520 u88 88) u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3342,(R Z4950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5058,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z6230,Z1046,Z1046⟩,⟨(R u38 Z2353 38),(R (R Z7716 u104 104) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3458⟩,⟨⟨(R u15 Z308 15),Z5257,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,Z6727,Z1277,Z1277⟩,Z2594,Z3773⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5410,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1535,Z6882,Z1535,Z1535⟩,Z2984,(R Z4744 u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z5766 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,Z7191,Z2029,Z2029⟩,Z3216,(R Z4863 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5082,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1081,(R (R Z6374 u88 88) u104 104),Z1081,Z1081⟩,Z2377,Z3528⟩,⟨⟨Z369,Z5305,Z369,Z369⟩,⟨(R Z1311 u28 28),(R Z6750 u88 88),(R Z1311 u28 28),(R Z1311 u28 28)⟩,(R Z2670 u56 56),Z3868⟩,⟨⟨Z671,Z5452,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6947 u28 28) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3025 63),Z4768⟩,⟨⟨Z886,Z5994,Z886,Z886⟩,⟨Z2112,(R (R Z7236 u28 28) u118 118),Z2112,Z2112⟩,(R u127 Z3248 127),Z4892⟩⟩,⟨⟨⟨Z179,(R Z5114 u90 90),Z179,Z179⟩,⟨Z1097,Z6570,Z1097,Z1097⟩,(R u127 (R u79 Z2437 79) 127),Z3618⟩,⟨⟨(R u65 Z440 65),(R Z5328 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6789,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u38 Z2770 38),(R Z4058 u76 76)⟩,⟨⟨Z716,Z5493,Z716,Z716⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7018 u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u108 Z3111 108),Z4793⟩,⟨⟨Z951,Z6072,Z951,Z951⟩,⟨(R u98 Z2179 98),(R Z7437 u104 104),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u63 (R u32 Z3271 32) 63),(R Z4933 u76 76)⟩⟩,⟨⟨⟨Z247,Z5202,Z247,Z247⟩,⟨(R Z1176 u88 88),Z6670,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2531 113),Z3716⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5374 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1502 32),(R Z6832 u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u120 (R (R Z2910 u88 88) u104 104) 120),Z4322⟩,⟨⟨(R u79 Z744 79),(R Z5577 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1932 38),Z7104,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3154 127),(R (R Z4816 u90 90) u100 100)⟩,⟨⟨Z989,(R Z6143 u104 104),Z989,Z989⟩,⟨Z2295,(R (R Z7549 u88 88) u104 104),Z2295,Z2295⟩,Z3392,(R (R Z4956 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z6174,Z1006,Z1006⟩,⟨Z2321,(R Z7567 u28 28),Z2321,Z2321⟩,Z3412⟩,⟨⟨(R u38 Z267 38),(R Z5212 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 Z1187 32),Z6699,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2541,Z3739⟩,⟨⟨(R u15 Z530 15),Z5393,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 Z1511 32),Z6852,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u49 Z2932 49),Z4454⟩,⟨⟨(R u79 Z751 79),(R Z5586 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1940 38),(R Z7145 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3166 127),(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5068,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,Z6314,Z1064,Z1064⟩,⟨(R u38 Z2359 38),(R Z7829 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3489⟩,⟨⟨(R u79 Z328 79),Z5288,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z6735,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2621 113),Z3842⟩,⟨⟨(R u15 Z622 15),(R Z5419 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6902,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z3002,(R Z4750 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5865,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2037,(R Z7204 u88 88),Z2037,Z2037⟩,Z3226,Z4877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5088 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1086,(R Z6390 u88 88),Z1086,Z1086⟩,Z2386,Z3566⟩,⟨⟨Z380,(R Z5313 u90 90),Z380,Z380⟩,⟨Z1369,Z6756,Z1369,Z1369⟩,(R u120 Z2691 120),Z3878⟩,⟨⟨Z690,(R Z5469 u100 100),Z690,Z690⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6957 u88 88) u118 118),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z3057 127),Z4779⟩,⟨⟨Z903,Z6018,Z903,Z903⟩,⟨(R Z2135 u97 97),(R Z7275 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3253 127),Z4899⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5156 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1123 u88 88),Z6616,(R Z1123 u88 88),(R Z1123 u88 88)⟩,(R Z2476 u44 44),Z3654⟩,⟨⟨Z471,(R Z5335 u90 90),Z471,Z471⟩,⟨(R Z1471 u31 31),(R Z6795 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u127 (R u120 Z2834 120) 127),Z4130⟩,⟨⟨Z721,Z5499,Z721,Z721⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z7041 u28 28),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,(R u108 Z3116 108),(R Z4799 u90 90)⟩,⟨⟨Z969,Z6091,Z969,Z969⟩,⟨(R u108 Z2217 108),(R Z7500 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 (R u120 Z3295 120) 127),(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5019 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1017 u88 88),Z6202,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2344,(R Z7632 u118 118),Z2344,Z2344⟩,Z3434⟩,⟨⟨Z285,(R Z5230 u90 90),Z285,Z285⟩,⟨(R u32 Z1199 32),(R Z6710 u118 118),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u49 Z2548 49),Z3760⟩,⟨⟨(R u79 Z555 79),Z5399,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1515 32),Z6862,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u113 Z2956 113),Z4714⟩,⟨⟨(R u15 Z760 15),Z5639,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z7172 u118 118),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,Z3195,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5073,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R Z6342 u118 118),Z1074,Z1074⟩,(R u38 Z2363 38),Z3498⟩,⟨⟨(R u79 Z340 79),Z5296,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,Z6740,Z1296,Z1296⟩,(R u113 Z2632 113),Z3854⟩,⟨⟨(R u79 Z646 79),(R Z5425 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6910 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z3014 u90 90),(R Z4754 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5958,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2045 38),(R (R Z7213 u88 88) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u63 Z3232 63),Z4883⟩⟩,⟨⟨⟨Z141,Z5097,Z141,Z141⟩,⟨Z1090,Z6418,Z1090,Z1090⟩,(R Z2398 u102 102),Z3589⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5319,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1382,(R Z6762 u118 118),Z1382,Z1382⟩,(R u49 Z2707 49),Z3882⟩,⟨⟨Z695,Z5483,Z695,Z695⟩,⟨Z1770,(R Z6979 u28 28),Z1770,Z1770⟩,(R (R Z3094 u28 28) u44 44),Z4784⟩,⟨⟨(R Z915 u90 90),Z6030,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 (R u98 Z2164 98) 108),(R Z7292 u118 118),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,(R u127 Z3260 127),(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5193,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6639 u104 104),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R Z2504 u104 104),Z3682⟩,⟨⟨Z478,Z5344,Z478,Z478⟩,⟨Z1494,(R (R Z6804 u88 88) u118 118),Z1494,Z1494⟩,(R u127 Z2846 127),Z4262⟩,⟨⟨(R u15 Z727 15),Z5508,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z7083 u28 28) u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u63 Z3127 63),Z4807⟩,⟨⟨Z974,Z6102,Z974,Z974⟩,⟨(R u108 Z2271 108),(R (R Z7511 u28 28) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3320,(R Z4946 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5052 u76 76),Z35,Z35⟩,⟨(R Z1022 u88 88),Z6222,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2350 38),(R (R Z7687 u28 28) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3451⟩,⟨⟨(R Z297 u102 102),Z5253,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1259,(R Z6717 u88 88),Z1259,Z1259⟩,(R u113 Z2571 113),Z3764⟩,⟨⟨(R Z586 u28 28),Z5404,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1519,(R Z6879 u118 118),Z1519,Z1519⟩,Z2977,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5704,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z2024 u104 104),Z7185,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3203,(R Z4860 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5078 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1078,(R Z6358 u88 88),Z1078,Z1078⟩,Z2367,Z3521⟩,⟨⟨Z353,Z5301,Z353,Z353⟩,⟨Z1306,Z6747,Z1306,Z1306⟩,Z2647,Z3863⟩,⟨⟨(R u79 Z658 79),Z5439,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6932 u88 88),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,(R u63 Z3019 63),Z4764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5970,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R Z7227 u28 28),Z2107,Z2107⟩,(R u63 Z3238 63),Z4888⟩⟩,⟨⟨⟨Z161,(R Z5103 u90 90),Z161,Z161⟩,⟨Z1094,Z6438,Z1094,Z1094⟩,(R u63 (R u15 Z2417 15) 63),Z3615⟩,⟨⟨(R u1 Z415 1),Z5325,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z6775,Z1393,Z1393⟩,(R u113 Z2743 113),(R Z3994 u90 90)⟩,⟨⟨Z707,Z5489,Z707,Z707⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6990 u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u108 Z3105 108),(R Z4789 u100 100)⟩,⟨⟨Z940,Z6050,Z940,Z940⟩,⟨(R u108 Z2175 108),(R (R Z7404 u88 88) u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3267 63),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5198 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z6660,Z1167,Z1167⟩,(R u113 Z2527 113),Z3697⟩,⟨⟨Z503,Z5358,Z503,Z503⟩,⟨Z1499,(R (R Z6822 u28 28) u104 104),Z1499,Z1499⟩,(R u120 (R (R Z2907 u88 88) u118 118) 120),Z4298⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5549 u90 90) u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1923 u97 97),(R (R Z7093 u88 88) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3151 127),Z4812⟩,⟨⟨Z982,Z6134,Z982,Z982⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7539 u88 88) u104 104),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3345,(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5063 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R Z6246 u28 28),Z1048,Z1048⟩,⟨Z2355,(R Z7769 u104 104),Z2355,Z2355⟩,Z3460⟩,⟨⟨(R u15 Z309 15),(R Z5269 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,Z6731,Z1280,Z1280⟩,(R u49 Z2597 49),Z3774⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5413,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1536,(R Z6883 u118 118),Z1536,Z1536⟩,Z2989,(R Z4745 u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5767 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z2031 38),(R Z7195 u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3219,(R Z4864 u100 100)⟩⟩,⟨⟨⟨Z113,Z5083,Z113,Z113⟩,⟨Z1082,(R (R Z6376 u88 88) u104 104),Z1082,Z1082⟩,Z2378,Z3536⟩,⟨⟨Z372,Z5306,Z372,Z372⟩,⟨(R Z1314 u28 28),Z6751,(R Z1314 u28 28),(R Z1314 u28 28)⟩,(R u120 Z2678 120),Z3873⟩,⟨⟨Z676,Z5453,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6948 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3035 63),Z4769⟩,⟨⟨Z887,Z5998,Z887,Z887⟩,⟨Z2115,(R Z7237 u28 28),Z2115,Z2115⟩,(R u127 Z3249 127),Z4893⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5134,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1098,Z6586,Z1098,Z1098⟩,(R u127 (R u79 Z2443 79) 127),Z3619⟩,⟨⟨(R u65 Z446 65),(R (R Z5330 u90 90) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6791 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u38 Z2773 38),(R Z4106 u76 76)⟩,⟨⟨Z717,Z5494,Z717,Z717⟩,⟨(R Z1817 u97 97),(R (R Z7020 u104 104) u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3112,Z4794⟩,⟨⟨Z964,(R Z6075 u104 104),Z964,Z964⟩,⟨(R u98 Z2182 98),(R Z7442 u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u63 (R u32 Z3274 32) 63),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z5203,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z6690,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2534 113),Z3719⟩,⟨⟨(R u15 Z513 15),(R Z5378 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1503 32),Z6835,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u120 (R (R (R Z2911 u88 88) u104 104) u118 118) 120),Z4338⟩,⟨⟨(R u79 Z745 79),(R Z5579 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1933 38),(R Z7107 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3162 127),(R Z4818 u90 90)⟩,⟨⟨Z998,Z6156,Z998,Z998⟩,⟨Z2300,(R (R (R Z7550 u88 88) u104 104) u118 118),Z2300,Z2300⟩,Z3393,(R Z4958 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4977 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1011,(R Z6178 u88 88),Z1011,Z1011⟩,⟨Z2326,(R Z7577 u28 28),Z2326,Z2326⟩,Z3417⟩,⟨⟨Z275,Z5220,Z275,Z275⟩,⟨(R u32 Z1190 32),Z6700,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u49 Z2542 49),Z3756⟩,⟨⟨(R u15 Z531 15),Z5395,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1512 32),(R Z6854 u118 118),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u113 Z2946 113),(R Z4558 u100 100)⟩,⟨⟨(R u79 Z754 79),(R Z5611 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1944 38),(R Z7154 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3177,(R Z4825 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5069,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1070,Z6318,Z1070,Z1070⟩,⟨Z2360,(R Z7851 u118 118),Z2360,Z2360⟩,Z3493⟩,⟨⟨(R u79 Z331 79),Z5290,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z6736 u28 28),Z1287,Z1287⟩,(R u113 Z2622 113),Z3847⟩,⟨⟨(R u15 Z630 15),(R (R Z5421 u90 90) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1550 u96 96),(R Z6903 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z3003,Z4751⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5899 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2039,(R (R Z7208 u88 88) u104 104),Z2039,Z2039⟩,(R Z3227 u118 118),Z4879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5092 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1087,(R (R Z6394 u88 88) u118 118),Z1087,Z1087⟩,Z2387,Z3572⟩,⟨⟨Z390,Z5314,Z390,Z390⟩,⟨Z1375,(R Z6757 u104 104),Z1375,Z1375⟩,(R Z2697 u100 100),Z3879⟩,⟨⟨Z691,(R Z5471 u100 100),Z691,Z691⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6958 u88 88),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u127 Z3062 127),Z4780⟩,⟨⟨(R Z912 u90 90),(R Z6022 u118 118),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2136,(R (R Z7276 u104 104) u118 118),Z2136,Z2136⟩,(R u127 Z3254 127),Z4900⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5183,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6622 u118 118),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R Z2477 u44 44),Z3671⟩,⟨⟨Z472,(R Z5336 u90 90),Z472,Z472⟩,⟨Z1478,(R (R Z6799 u88 88) u104 104),Z1478,Z1478⟩,(R u127 (R u120 Z2837 120) 127),Z4131⟩,⟨⟨Z722,Z5501,Z722,Z722⟩,⟨Z1871,Z7050,Z1871,Z1871⟩,(R u108 Z3117 108),(R Z4803 u100 100)⟩,⟨⟨Z970,(R Z6095 u118 118),Z970,Z970⟩,⟨(R u108 Z2225 108),(R (R (R Z7505 u28 28) u88 88) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 (R u120 Z3298 120) 127),(R (R Z4942 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5032 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1018 u88 88),(R Z6207 u104 104),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2345,(R (R Z7636 u28 28) u104 104),Z2345,Z2345⟩,Z3436⟩,⟨⟨Z287,(R Z5231 u90 90),Z287,Z287⟩,⟨Z1235,(R Z6711 u118 118),Z1235,Z1235⟩,(R u49 Z2550 49),Z3761⟩,⟨⟨(R u79 Z556 79),Z5401,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1516 32),(R Z6865 u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2958 113),(R Z4733 u76 76)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5670 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1977,(R Z7174 u88 88),Z1977,Z1977⟩,Z3199,Z4843⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5074 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1075,Z6346,Z1075,Z1075⟩,Z2364,Z3500⟩,⟨⟨(R u79 Z343 79),Z5297,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,Z6744,Z1297,Z1297⟩,(R u113 Z2633 113),Z3858⟩,⟨⟨(R u79 Z647 79),(R Z5427 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6913,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z3015 u90 90),Z4756⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5959,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2048,(R Z7214 u88 88),Z2048,Z2048⟩,(R u63 Z3233 63),Z4884⟩⟩,⟨⟨⟨Z158,Z5098,Z158,Z158⟩,⟨Z1091,Z6426,Z1091,Z1091⟩,(R Z2399 u102 102),Z3591⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5320,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1389,Z6763,Z1389,Z1389⟩,(R u49 Z2719 49),Z3884⟩,⟨⟨Z696,Z5484,Z696,Z696⟩,⟨Z1785,(R (R Z6980 u28 28) u118 118),Z1785,Z1785⟩,(R (R Z3095 u28 28) u44 44),(R Z4785 u90 90)⟩,⟨⟨Z917,Z6034,Z917,Z917⟩,⟨(R u98 Z2167 98),(R (R Z7313 u88 88) u104 104),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u127 Z3261 127),(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5194 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R Z6640 u104 104),Z1141,Z1141⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨Z483,Z5347,Z483,Z483⟩,⟨Z1495,(R Z6805 u88 88),Z1495,Z1495⟩,(R u127 Z2847 127),Z4282⟩,⟨⟨(R u15 Z731 15),(R Z5528 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7084 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u63 Z3128 63),Z4808⟩,⟨⟨Z976,Z6110,Z976,Z976⟩,⟨(R u108 Z2274 108),(R (R Z7515 u88 88) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3324,(R Z4947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5053 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z6226 u118 118),Z1023,Z1023⟩,⟨Z2351,(R Z7712 u104 104),Z2351,Z2351⟩,Z3452⟩,⟨⟨(R Z299 u102 102),Z5254,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1260,(R Z6719 u28 28),Z1260,Z1260⟩,(R u113 (R u98 Z2575 98) 113),Z3765⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5406,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1520,Z6880,Z1520,Z1520⟩,Z2978,(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R u15 Z765 15),(R Z5763 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),(R Z7188 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3210,(R Z4861 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1079,(R Z6366 u88 88),Z1079,Z1079⟩,(R u38 Z2368 38),Z3524⟩,⟨⟨Z365,Z5302,Z365,Z365⟩,⟨Z1307,Z6748,Z1307,Z1307⟩,Z2661,Z3864⟩,⟨⟨(R u79 Z659 79),Z5442,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6935,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u63 Z3023 63),Z4766⟩,⟨⟨Z864,(R Z5974 u88 88),Z864,Z864⟩,⟨Z2108,(R (R Z7231 u28 28) u104 104),Z2108,Z2108⟩,(R u63 Z3241 63),Z4889⟩⟩,⟨⟨⟨Z164,(R Z5111 u90 90),Z164,Z164⟩,⟨Z1095,(R Z6442 u118 118),Z1095,Z1095⟩,(R u63 (R u15 Z2420 15) 63),Z3616⟩,⟨⟨(R u1 Z424 1),Z5326,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6776,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2744 113),Z4018⟩,⟨⟨Z711,Z5490,Z711,Z711⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7009 u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3106,Z4791⟩,⟨⟨Z941,Z6066,Z941,Z941⟩,⟨(R u108 (R u98 Z2176 98) 108),(R (R Z7409 u88 88) u118 118),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,(R u63 (R u32 Z3268 32) 63),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5200,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,Z6662,Z1168,Z1168⟩,(R u113 Z2529 113),Z3704⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5359,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1500,(R Z6826 u28 28),Z1500,Z1500⟩,(R u120 (R (R (R Z2908 u88 88) u104 104) u118 118) 120),Z4306⟩,⟨⟨(R u79 Z742 79),(R Z5564 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1927 38),(R Z7094 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3152 127),(R Z4813 u90 90)⟩,⟨⟨Z983,Z6138,Z983,Z983⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7544 u88 88) u118 118),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3351,(R (R Z4952 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5065,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,Z6280,Z1051,Z1051⟩,⟨(R u38 Z2356 38),(R Z7778 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3465⟩,⟨⟨(R u15 Z314 15),(R Z5272 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),Z6732,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2598 49),Z3794⟩,⟨⟨Z618,Z5414,Z618,Z618⟩,⟨Z1546,Z6884,Z1546,Z1546⟩,Z2990,(R Z4746 u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z5784 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2032 38),(R Z7200 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3222,(R Z4866 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5084,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,(R Z6378 u88 88),Z1083,Z1083⟩,Z2380,Z3542⟩,⟨⟨Z375,Z5308,Z375,Z375⟩,⟨Z1341,(R Z6752 u28 28),Z1341,Z1341⟩,(R u120 Z2680 120),Z3874⟩,⟨⟨Z682,(R Z5466 u100 100),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6951 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3037 63),(R Z4770 u90 90)⟩,⟨⟨Z888,Z6007,Z888,Z888⟩,⟨Z2121,(R Z7241 u104 104),Z2121,Z2121⟩,(R u127 Z3250 127),Z4894⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5137,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1108,Z6588,Z1108,Z1108⟩,(R u127 (R u79 Z2446 79) 127),Z3620⟩,⟨⟨(R u65 Z452 65),(R Z5332 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z6792,Z1447,Z1447⟩,Z2806,Z4122⟩,⟨⟨Z718,Z5495,Z718,Z718⟩,⟨Z1824,Z7033,Z1824,Z1824⟩,(R u108 Z3113 108),Z4795⟩,⟨⟨Z965,Z6087,Z965,Z965⟩,⟨Z2189,(R (R Z7472 u104 104) u118 118),Z2189,Z2189⟩,(R u127 Z3291 127),(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z261,Z5204,Z261,Z261⟩,⟨(R Z1179 u88 88),Z6691,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2536 113),Z3724⟩,⟨⟨(R u15 Z517 15),(R Z5380 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1504 32),(R Z6837 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2912,Z4354⟩,⟨⟨(R u79 Z747 79),(R Z5580 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1934 38),(R Z7110 u28 28),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3163 127),(R Z4819 u90 90)⟩,⟨⟨Z999,Z6158,Z999,Z999⟩,⟨Z2314,(R (R Z7551 u88 88) u104 104),Z2314,Z2314⟩,Z3394,(R Z4962 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17066 ok17066)
