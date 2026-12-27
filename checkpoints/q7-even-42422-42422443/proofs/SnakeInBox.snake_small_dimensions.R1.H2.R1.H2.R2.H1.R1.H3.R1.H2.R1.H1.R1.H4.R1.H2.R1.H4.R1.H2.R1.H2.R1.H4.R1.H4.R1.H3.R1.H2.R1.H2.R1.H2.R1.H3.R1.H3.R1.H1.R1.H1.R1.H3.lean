import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087408144) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 116559910174766) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438002440724053245970) (lf 118761350226002) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 93463454810154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2885787659) (lf 14362894422) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 8855392014166615818286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586269) (lf 972875385174114312) (lf 14698586269) (lf 14698586269)) (node (lf 8658034785) (lf 1044953873154637880) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182728842672787832836) (lf 8264898028930557345808) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 97862910623756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 127550328700940) (lf 16443580645) (lf 16443580645)) (lf 3522857)) (node (node (lf 270359) (lf 1080969471201902616) (lf 270359) (lf 270359)) (node (lf 106115624272032) (lf 105014501408806) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943791) (lf 14495907876) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 113262180548666) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531287650685304852) (lf 74769206706184) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16846315739) (lf 97860561813552) (lf 16846315739) (lf 16846315739))) (node (node (lf 1206980094371930116) (lf 927848737299611694) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 8265096213702441074752) (lf 35737416622097) (lf 35737416622097)) (node (lf 778331) (lf 891787500258377736) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 118760543928388) (lf 3260675) (lf 3260675))) (node (node (lf 5838659591) (lf 783705508053106704) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 127556167467020) (lf 12953526455) (lf 12953526455)) (node (lf 15503777959) (lf 1098959680723779604) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 6912860231) (lf 12818677808) (lf 6912860231) (lf 6912860231)) (node (lf 140753663541480) (lf 4966547492) (lf 140753663541480) (lf 140753663541480)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 131955220676686) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311441748167) (lf 747672307484622856) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227553852) (lf 127550328700976) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1187857) (lf 963877535123947578) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 8855446081551400173658) (lf 12550856883) (lf 12550856883)) (node (lf 876645) (lf 118757188075532) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 118760544239686) (lf 3522833) (lf 3522833))) (node (node (lf 10330428900450345582600) (lf 1008892084880637976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124557991190806554) (lf 1044916484390510612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131957033582760) (lf 9002839851673342902292) (lf 131957033582760) (lf 131957033582760)) (lf 3227973)) (node (node (lf 4362346513) (lf 8265123215508996046876) (lf 4362346513) (lf 4362346513)) (node (lf 180326886850628) (lf 14496292924) (lf 180326886850628) (lf 180326886850628)) (node (lf 16846315699) (lf 14496120868) (lf 16846315699) (lf 16846315699)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 11678277678) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167055019) (lf 16107110512) (lf 129205167055019) (lf 129205167055019)) (node (lf 15034163412) (lf 747672312182259720) (lf 15034163412) (lf 15034163412)) (node (lf 2105567) (lf 14496399408) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 1135030264486920288) (lf 5570207763) (lf 5570207763)) (node (lf 16376070292) (lf 118756383383560) (lf 16376070292) (lf 16376070292)) (node (lf 1925283) (lf 1044928579017981964) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 14698111123) (lf 16107044888) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 14967046180) (lf 516155) (lf 516155)) (node (lf 1639378441600868458) (lf 91264431472676) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490127)) (node (node (lf 1315073083908046852) (lf 819747499211669544) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1974479) (lf 108864469549126) (lf 1974479) (lf 1974479)) (node (lf 16443547861) (lf 118758396264486) (lf 16443547861) (lf 16443547861)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 1008913528579162128) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 131953073193006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092925651) (lf 115455969452114) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259417144) (lf 7305739408983605051434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (node (lf 96218744414351) (lf 9298239972726016966702) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843413) (lf 8560117987306438590472) (lf 1843413) (lf 1843413)) (node (lf 8657838145) (lf 108856349327420) (lf 8657838145) (lf 8657838145))) (node (node (lf 14295408787) (lf 102264245534736) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 12818350092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 108858899480588) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 221199) (lf 116556286296088) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 105014769565738) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1974385) (lf 118759201587236) (lf 1974385) (lf 1974385)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 13087211544) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 12483231802) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530389) (lf 118756382703624) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846119099) (lf 101160036270128) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 1080959575597277230) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446953) (lf 8855446067257749012544) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827035) (lf 972892977360420872) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 14496120900) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 7822284257551779889168) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897448) (lf 134153237331980) (lf 105565532897448) (lf 105565532897448)) (node (lf 8121032805) (lf 945837291111579668) (lf 8121032805) (lf 8121032805)) (lf 3506491)) (node (node (lf 1826967) (lf 138548935098396) (lf 1826967) (lf 1826967)) (node (lf 56630687883271) (lf 118759201955890) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896979) (lf 7248248868) (lf 7986896979) (lf 7986896979)) (lf 3408241))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (node (lf 127555698237606) (lf 131955623329876) (lf 127555698237606) (lf 127555698237606)) (node (lf 135804116164807) (lf 74771354386440) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 118760543928368) (lf 1056887) (lf 1056887))) (node (node (lf 26939175837705) (lf 1135012667535679552) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308986035) (lf 12818571276) (lf 16308986035) (lf 16308986035)) (node (lf 106994141370981130044981282) (lf 4966350860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 118761349333066) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 954855485616750616) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 12818186276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255283307) (lf 1044916484390289428) (lf 8255283307) (lf 8255283307)) (lf 3162439)) (node (node (lf 12953329821) (lf 105564391079976) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607051) (lf 7248535612) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727597867123) (lf 118761349333028) (lf 68727597867123) (lf 68727597867123)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 13087719478) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 819750797746552878) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 67626072629275) (lf 8560054936911655288840) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056383) (lf 828760192534904882) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 702640708586242064) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 74774039224328) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 115454224236556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 8043618171440365453450) (lf 954858784151683096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 7248273444) (lf 1564859) (lf 1564859)) (node (lf 7584211051) (lf 1098969576328445988) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 1315106069256880132) (lf 8855301938875533361192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174932113) (lf 1044943978019749958) (lf 16174932113) (lf 16174932113)) (node (lf 8121147495) (lf 972878685722312742) (lf 8121147495) (lf 8121147495)) (lf 107214061027363)))) (node (node (node (node (lf 1597573) (lf 107212852920344) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 14496399455) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615723) (lf 891806189405896746) (lf 8389615723) (lf 8389615723))) (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 8855301946572114755638) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843357) (lf 1044909887320457224) (lf 1843357) (lf 1843357)) (node (lf 17248952545) (lf 1044943972181000252) (lf 17248952545) (lf 17248952545))) (node (node (lf 954848892909928580) (lf 117657408552976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023607) (lf 108858027065356) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040927463) (lf 14496399372) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 86441664369572614215221262) (lf 92369446043676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 12818284592) (lf 614467) (lf 614467)) (node (lf 70926084186161) (lf 891813885987192868) (lf 70926084186161) (lf 70926084186161)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 117660629778496) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443449557) (lf 666607514057605128) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084797) (lf 101162317971504) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5301985295) (lf 878307492667850806) (lf 5301985295) (lf 5301985295)) (node (lf 11216124835161333678120) (lf 8265096221399022469198) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 193522637217886) (lf 1098997065461956616) (lf 193522637217886) (lf 193522637217886)) (node (lf 3244301) (lf 127557845188676) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 8043708236831480463376) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232299) (lf 105013292957716) (lf 67624059232299) (lf 67624059232299)) (node (lf 8121032745) (lf 1098959680723877908) (lf 8121032745) (lf 8121032745)) (lf 3375425)) (node (node (lf 1318945) (lf 7084369465202851627036) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 891817741928415288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7718199347) (lf 127550328700964) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 878301994170105896) (lf 11208351879) (lf 11208351879)) (node (lf 127555698237576) (lf 131955757547606) (lf 127555698237576) (lf 127555698237576)) (node (lf 9076798002144061571222) (lf 1044909887320260616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007711) (lf 14496120880) (lf 1007711) (lf 1007711))) (node (node (lf 10035244966473436856328) (lf 1135020368882270286) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16443187379) (lf 860268901815189512) (lf 16443187379) (lf 16443187379)) (node (lf 1876163) (lf 134148203511820) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 118761349546066) (lf 3473689) (lf 3473689))) (node (node (lf 6107127819) (lf 12214255640) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311931) (lf 12818350116) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943787) (lf 118757188517908) (lf 16040943787) (lf 16040943787)) (lf 3539273)) (node (node (lf 1008911880453062800) (lf 123156577386536) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 14967046212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306045013) (lf 134154915053604) (lf 66528306045013) (lf 66528306045013)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189349391) (lf 7822284274044454305838) (lf 26941189349391) (lf 26941189349391)) (node (lf 16846119123) (lf 74770817613832) (lf 16846119123) (lf 16846119123)) (node (lf 1958079) (lf 118759604387896) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 954842291477086224) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 12818087948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 118759604289548) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 33537319477269) (lf 864791188308672536) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222010417) (lf 860285396503117862) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449960495) (lf 93465736462372) (lf 7449960495) (lf 7449960495)) (lf 3359063)) (node (node (lf 56628540203047) (lf 8043708250025619996712) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079569) (lf 115455096930378) (lf 16175079569) (lf 16175079569)) (node (lf 7986798647) (lf 1098969576328691750) (lf 7986798647) (lf 7986798647)) (lf 13087211555)))) (node (node (node (node (lf 1597575) (lf 107214061027352) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 127556167499880) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 891806191956049962) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887580933094851559428) (lf 1597560) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1008906380142968886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980287645) (lf 1044909887320522760) (lf 16980287645) (lf 16980287645)) (node (lf 3162371) (lf 14496399420) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 138548129792016) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 115455096930316) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911047) (lf 81367081975828) (lf 16040911047) (lf 16040911047)) (lf 3277107)) (node (node (lf 1564833) (lf 105563585773596) (lf 1564833) (lf 1564833)) (node (lf 6778691653) (lf 12818399280) (lf 6778691653) (lf 6778691653)) (node (lf 13577380161132323209264) (lf 101162317971492) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 12885884992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098997070630109332) (lf 7748299118475156291592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926889492541) (lf 108856349327408) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892722831) (lf 1008913531129298998) (lf 13892722831) (lf 13892722831)) (node (lf 63225878470707) (lf 8265123246295321624660) (lf 63225878470707) (lf 63225878470707)) (node (lf 1585337444088922144) (lf 81366276538380) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408145) (lf 1099005860212703300) (lf 3408145) (lf 3408145))) (node (node (lf 10330320810210796666888) (lf 1080943083460100112) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67623924949019) (lf 81370236403732) (lf 67623924949019) (lf 67623924949019)) (node (lf 131957033582820) (lf 7748461254658811691028) (lf 131957033582820) (lf 131957033582820)) (lf 3506497)) (node (node (lf 6509830173) (lf 8043708243428550230044) (lf 6509830173) (lf 6509830173)) (node (lf 7047012421) (lf 12818350140) (lf 7047012421) (lf 7047012421)) (node (lf 16443662515) (lf 1044943972181000228) (lf 16443662515) (lf 16443662515)) (lf 3309941))) (node (node (node (lf 1122313) (lf 1008913530189774888) (lf 1122313) (lf 1122313)) (node (lf 10994736881380318601250) (lf 131956025983066) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123159866687700) (lf 6789149491433807593480) (lf 123159866687700) (lf 123159866687700)) (node (lf 115457138689183988937637950) (lf 1044950569250865200) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 1135024766928781398) (lf 1204243) (lf 1204243)) (node (lf 16376070322) (lf 105012487815176) (lf 16376070322) (lf 16376070322)) (node (lf 1892547) (lf 93461709930508) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 134154915053676) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 14227767320) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 6375948324) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68727060930661) (lf 1098997066267262996) (lf 68727060930661) (lf 68727060930661)) (lf 3342667)) (node (node (lf 417827) (lf 7084333443002902364200) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 14966161476) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 765703200144965670) (lf 16980549875) (lf 16980549875)) (lf 3359103))) (node (node (node (lf 92368641532036) (lf 13826023502) (lf 92368641532036) (lf 92368641532036)) (node (lf 25841409253391) (lf 9298023799943902789678) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843419) (lf 118756382998536) (lf 1843419) (lf 1843419)) (node (lf 8658067569) (lf 972886383511781432) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 7084252365015470014480) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 105014769303564) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 127550328635404) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 10478020867438799962124) (lf 100063611633688) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 96718788228421268288241712) (lf 945860936248999974) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175194343) (lf 4563796004) (lf 16175194343) (lf 16175194343)) (lf 3490135)) (node (node (lf 88859811120682653817520134) (lf 100067235512366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026216531) (lf 127556167467082) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 1044926380263669798) (lf 16577781975) (lf 16577781975)) (lf 756694357259911184))))) (node (node (node (node (node (lf 286725) (lf 878297594512916496) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 117659421818926) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020455122562727954) (lf 118761349439570) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515496) (lf 118758664699946) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033271307) (lf 14631067738) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 954858786567913518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2072795) (lf 828737102790721544) (lf 2072795) (lf 2072795)) (node (lf 8658034753) (lf 118759604715576) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981044251920580612) (lf 8855193839290336739344) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 105015708942348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16376463589) (lf 7248314380) (lf 16376463589) (lf 16376463589)) (lf 3162411)) (node (node (lf 270351) (lf 105561169854488) (lf 270351) (lf 270351)) (node (lf 140750441922744) (lf 1098969576328650790) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911023) (lf 127550328537124) (lf 16040911023) (lf 16040911023)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 119859854393368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 116560715481146) (lf 31338833174537) (lf 31338833174537)) (node (lf 1531287650685190164) (lf 765686706262343688) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16846315707) (lf 101159096746032) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 963877534318641198) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 8855392024062220468288) (lf 62126769446959) (lf 62126769446959)) (node (lf 778327) (lf 9002902895471056437256) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 108858899480644) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 9297942718657935556624) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 127550328922124) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 765693303735009300) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 5302181895) (lf 134153237332016) (lf 5302181895) (lf 5302181895)) (node (lf 1990771) (lf 115454224334884) (lf 1990771) (lf 1990771)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 13825409102) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804250415315) (lf 74770012209160) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599029) (lf 7248314416) (lf 16980599029) (lf 16980599029))) (node (node (lf 9346855575561) (lf 107214866939962) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 1008926171352268890) (lf 12282388627) (lf 12282388627)) (node (lf 876647) (lf 3221520396) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 1098997069622706246) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 11274616856) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 81371108990996) (lf 138001260044443) (lf 138001260044443)) (node (lf 131957033566376) (lf 81368827068436) (lf 131957033566376) (lf 131957033566376)) (lf 3260741)) (node (node (lf 6509830161) (lf 95668786282536) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857080344584) (lf 14967046204) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16309182643) (lf 127550328750116) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 1677860873) (lf 11677491246) (lf 1677860873) (lf 1677860873)) (node (lf 837765199679471754) (lf 138554572243056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 765686708007419912) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 134154915053616) (lf 2105535) (lf 2105535))) (node (node (lf 3422773267) (lf 131954482544752) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 122610043125768) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 101158828245004) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 12550627467) (lf 983064) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 127550328660004) (lf 516151) (lf 516151)) (node (lf 1639378441399517284) (lf 118758396182564) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539279)) (node (node (lf 1315106069458231330) (lf 7822284270745919422504) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695889) (lf 108858027098182) (lf 1695889) (lf 1695889)) (node (lf 1135041812513980628) (lf 1044926379994775590) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 11677925422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361377491) (lf 1098993770618060882) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 8560118005998136262698) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033385995) (lf 15033172035) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971431) (lf 1135002771931463726) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980386005) (lf 74771354583048) (lf 16980386005) (lf 16980386005)) (node (lf 17249050865) (lf 14496071740) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537312389) (lf 105562780467216) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 6375899148) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 1098987168514752524) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 778267) (lf 1008926169741606936) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 1044940128319766570) (lf 1597507) (lf 1597507)) (node (lf 62129856946225) (lf 97863783039012) (lf 62129856946225) (lf 62129856946225)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 138551552344088) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 138550948364346) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443416787) (lf 1044909887320064008) (lf 16443416787) (lf 16443416787)) (node (lf 9298289549712696230074) (lf 945857082320945200) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154239499) (lf 1080971124630487086) (lf 3154239499) (lf 3154239499)) (node (lf 62125695639569) (lf 1008911877701107776) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827031) (lf 9002956938666584981512) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 7248363588) (lf 3293449) (lf 3293449))) (node (node (lf 14429642887) (lf 8265006115321614434320) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 134148203995148) (lf 1531963) (lf 1531963)) (node (lf 8121098345) (lf 118757188304916) (lf 8121098345) (lf 8121098345)) (lf 3522875)) (node (node (lf 1564815) (lf 7084333436405832597532) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 122610043469874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986896947) (lf 134148203708452) (lf 7986896947) (lf 7986896947)) (lf 3441009))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 127554691580040) (lf 14228062292) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211661586583) (lf 891787497707962376) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 1044943972181000240) (lf 1056879) (lf 1056879))) (node (node (lf 10035172900632860393480) (lf 963883583041880142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 12818571312) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892581) (lf 14495809548) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 127557845188682) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 1008898681950502936) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 4228349988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742795) (lf 81371108769812) (lf 7315742795) (lf 7315742795)) (lf 3375433)) (node (node (lf 12953329809) (lf 113260972589096) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 12818399300) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528306159701) (lf 1098993765584617508) (lf 66528306159701) (lf 66528306159701)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 12483584058) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 9297978763947629002798) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696389844703002650) (lf 765686710691774472) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023663) (lf 118759201734706) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 9663873040) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1098983321566609416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876069) (lf 14495907852) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1286173) (lf 1008901980485435416) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 7248535588) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 93461709930532) (lf 7584211047) (lf 7584211047)) (lf 3342675)) (node (node (lf 1368103) (lf 864783495485456424) (lf 1368103) (lf 1368103)) (node (lf 1974497) (lf 108864469827654) (lf 1974497) (lf 1974497)) (node (lf 8121147479) (lf 91264431718438) (lf 8121147479) (lf 8121147479)) (lf 107214597963811)))) (node (node (node (node (lf 1138823) (lf 107213658325016) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 14967046252) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 118758664863786) (lf 8389615707) (lf 8389615707))) (node (node (lf 93468824289419) (lf 16107044931) (lf 93468824289419) (lf 93468824289419)) (node (lf 1071961176664260774) (lf 864791192066850870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980385949) (lf 891787497708224520) (lf 16980385949) (lf 16980385949)) (node (lf 17248952513) (lf 14496120892) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 123154966773776) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 12818399244) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 134154915053580) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 6375833648) (lf 680003) (lf 680003)) (node (lf 13577380161132323242088) (lf 945857082320945188) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003))) (node (node (node (lf 2483200005) (lf 783712100156727324) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 119859653066816) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564368533) (lf 6789068426640514777096) (lf 14564368533) (lf 14564368533)) (node (lf 68727732019261) (lf 1098979471933243440) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956875) (lf 927848737836482614) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914795094032) (lf 8265105228598277226574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 193520556818464) (lf 1044909887589253128) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293453) (lf 14496399428) (lf 3293453) (lf 3293453))) (node (node (lf 31337759301653) (lf 8265096187314162008080) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 81370236190740) (lf 67624059232283) (lf 67624059232283)) (node (lf 108807751488355205487820840) (lf 828743699860488212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193)) (node (node (lf 2214830105) (lf 8265006121918684200988) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177349128326) (lf 118760075100216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577896691) (lf 7248314404) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 927848736896958504) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 14362280022) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061472918) (lf 74774038741000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974959) (lf 127550328750128) (lf 974959) (lf 974959))) (node (node (lf 9731956873) (lf 1008923977362178134) (lf 9731956873) (lf 9731956873)) (node (lf 16443138197) (lf 105012487553032) (lf 16443138197) (lf 16443138197)) (node (lf 1876131) (lf 91264028819468) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 1098997070428012626) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 12482723864) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 6375899172) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 972892978165727252) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 303139) (lf 131952670539816) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 127556167467076) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 127550597431332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 12885450816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060971) (lf 8265006131814288850990) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698569883) (lf 74771354484744) (lf 14698569883) (lf 14698569883)) (node (lf 9445859000902036996286) (lf 1044936275599589432) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 1008885487810838544) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 6375637004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7047258149) (lf 1044936275599491084) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 33537050976269) (lf 981884780365135896) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221944865) (lf 105014501015590) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449927727) (lf 1098971775351734308) (lf 7449927727) (lf 7449927727)) (lf 3408215)) (node (node (lf 88858040197222780681601030) (lf 954855488033030184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429406352) (lf 14497079370) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 972886382303821862) (lf 7986667575) (lf 7986667575)) (lf 89619861536784)))) (node (node (node (node (lf 1204363) (lf 107214597963800) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 12214796342) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 127550597431391) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 1044928579018244138) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206973497100812292) (lf 16912769148) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737416622121) (lf 1080963974181027894) (lf 35737416622121) (lf 35737416622121)) (node (lf 2072733) (lf 74774039003144) (lf 2072733) (lf 2072733)) (node (lf 3187075) (lf 127550597431356) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 7084333429808762830864) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023593) (lf 14497079308) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911015) (lf 828743699055018004) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 1826977) (lf 113260167282716) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 115461539381296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132188991536) (lf 1098979471933243428) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3211625))) (node (node (node (lf 9933226117) (lf 878304192388087836) (lf 9933226117) (lf 9933226117)) (node (lf 89464347826474012186542088) (lf 138551351017536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1761367) (lf 972858892499451912) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 4966613040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 8855446078252865290324) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1843417) (lf 81367081844748) (lf 1843417) (lf 1843417)) (node (lf 3440913) (lf 134148204101700) (lf 3440913) (lf 3440913))) (node (node (lf 10330428900450345598996) (lf 10469212184) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94902964506261946789871642) (lf 118760074805268) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1080992019110461608) (lf 972878684514353172) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)) (node (node (lf 2214797329) (lf 8265069172313467502620) (lf 2214797329) (lf 2214797329)) (node (lf 4765294601) (lf 108864469516348) (lf 4765294601) (lf 4765294601)) (node (lf 16577880275) (lf 108858899480612) (lf 16577880275) (lf 16577880275)) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 1080971124227833896) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 131956428636256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159866687700) (lf 747672309497905160) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105595) (lf 115455969345584) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 1008926176385433690) (lf 1543675923) (lf 1543675923)) (node (lf 134152768077972) (lf 105012487864328) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892515) (lf 828755793682972684) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 1099005860212736104) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 14362001432) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 115455096930340) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13429788193594314408036) (lf 91262686642212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 1368227) (lf 7822203205952626606120) (lf 1368227) (lf 1368227)) (node (lf 13893165199) (lf 134153237332036) (lf 13893165199) (lf 13893165199)) (node (lf 16443662549) (lf 828753594659766310) (lf 16443662549) (lf 16443662549)) (lf 3383707))) (node (node (node (lf 1138699) (lf 14228414548) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 7822347324439237607470) (lf 61026049810471) (lf 61026049810471)) (node (lf 16980386011) (lf 1044909887320358920) (lf 16980386011) (lf 16980386011)) (node (lf 8658067553) (lf 118759604437048) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 92368640737296) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 12818186252) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564549) (lf 108856349327372) (lf 7852564549) (lf 7852564549)) (lf 3260711)) (node (node (lf 10537361557) (lf 1135007169977434136) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 118760074952742) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194319) (lf 108856349163556) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 100617059377319) (lf 102266258800686) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618214931) (lf 127550328922186) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 1098969576329019430) (lf 16577781943) (lf 16577781943)) (lf 9663963152))))) (node (node (node (node (node (lf 548875) (lf 878301992559493136) (lf 548875) (lf 548875)) (node (lf 100617059360903) (lf 119858445107246) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 122610043732050) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 801734196187250730) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885804043) (lf 14631329882) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 9298167915131978907694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794205) (lf 7748461248061741924360) (lf 1794205) (lf 1794205)) (node (lf 8657969249) (lf 1098997068683182136) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981046450943836164) (lf 95667175669776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 12818284556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 134148203773964) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 778273) (lf 981897974504865816) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 105014769352746) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040714415) (lf 7248150564) (lf 16040714415) (lf 16040714415)) (lf 3408225))) (node (node (node (lf 872488965) (lf 123158389325848) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 123157785346106) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564368595) (lf 74770012012552) (lf 14564368595) (lf 14564368595)) (node (lf 16846250203) (lf 101159633616944) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973575) (lf 1008913530592428078) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688721) (lf 954868682172563520) (lf 62125695688721) (lf 62125695688721)) (node (lf 778319) (lf 118756383211528) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1098987168514752580) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 7084369458605781860368) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 12818677772) (lf 106115288719529) (lf 106115288719529)) (node (lf 66528037642343) (lf 828743699055116308) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 1237135) (lf 131951865233436) (lf 1237135) (lf 1237135)) (node (lf 6912925767) (lf 105015306387506) (lf 6912925767) (lf 6912925767)) (node (lf 7852679251) (lf 14496006180) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 107212853674012) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 138552290541646) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441748119) (lf 828737101985251336) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249050869) (lf 134148203774000) (lf 17249050869) (lf 17249050869))) (node (node (lf 26939175854093) (lf 107215269593152) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 9298167939321234718810) (lf 16308953267) (lf 16308953267)) (node (lf 942187) (lf 4026826764) (lf 942187) (lf 942187)) (node (lf 3227925) (lf 1044943972449714246) (lf 3227925) (lf 3227925))) (node (node (lf 1946378259) (lf 819747494782369816) (lf 1946378259) (lf 1946378259)) (node (lf 855786745484361882) (lf 105014500835364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925227) (lf 945837291111743508) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 6510092321) (lf 100066832859176) (lf 6510092321) (lf 6510092321)) (node (lf 180326886850568) (lf 127556167467068) (lf 180326886850568) (lf 180326886850568)) (node (lf 9224480056519836713138) (lf 7248363556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473785))) (node (node (node (lf 2751602697) (lf 13087653934) (lf 2751602697) (lf 2751602697)) (node (lf 1053944579064422562) (lf 16912449656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626072694859) (lf 7305676339897124077576) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056439) (lf 127550597431344) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 1135039060579942512) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 1044940126038065160) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 4563795980) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 14698111115) (lf 16912449560) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 127556167467044) (lf 516143) (lf 516143)) (node (lf 1639378441600868452) (lf 1044926379994693668) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451)) (node (node (lf 10773348921001831055364) (lf 7896071247040891846696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079631) (lf 945864786217418822) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 801731997163995174) (lf 2023543) (lf 2023543)) (lf 13086515224)))) (node (node (node (node (lf 1204357) (lf 107212048367632) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 138550143057966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 127558315868264) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 828755797172748330) (lf 2056315) (lf 2056315))) (node (node (lf 5033517067) (lf 15033983072) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 7822284278442500816950) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101239453) (lf 891787497708158984) (lf 15101239453) (lf 15101239453)) (node (lf 17249050849) (lf 127550328700988) (lf 17249050849) (lf 17249050849))) (node (node (lf 14295474325) (lf 113259361976336) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 14965833740) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449927751) (lf 127550328750092) (lf 7449927751) (lf 7449927751)) (lf 3506479)) (node (node (lf 188431) (lf 123153356161048) (lf 188431) (lf 188431)) (node (lf 565315) (lf 105014769844266) (lf 565315) (lf 565315)) (node (lf 62129856913457) (lf 101159096746020) (lf 62129856913457) (lf 62129856913457)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 878294296783290396) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 113262583201856) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916693) (lf 74774038544392) (lf 14295916693) (lf 14295916693)) (node (lf 2072701) (lf 118759604289584) (lf 2072701) (lf 2072701))) (node (node (lf 5301723147) (lf 107214061633582) (lf 5301723147) (lf 5301723147)) (node (lf 62126769446929) (lf 1080969471739166784) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827023) (lf 1044953869933412360) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 134148203823172) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 8855301925681393827856) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 105013292859412) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 1044916484390125588) (lf 66528037642281) (lf 66528037642281)) (lf 3277117)) (node (node (lf 1826959) (lf 8855220867485170778140) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1044940128856637490) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332435) (lf 4966613028) (lf 8255332435) (lf 8255332435)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 138552693194836) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9076798002144061571270) (lf 74771757039624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056863) (lf 108858899480624) (lf 1056863) (lf 1056863))) (node (node (lf 10035244966473436872716) (lf 1008919579315667022) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8929061901273685835922) (lf 127556167467103) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 127550328438796) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 14496399434) (lf 3408153) (lf 3408153))) (node (node (lf 3959644179) (lf 92367030124568) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 12818284580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 7748524305053594992660) (lf 7315742763) (lf 7315742763)) (lf 3424585)) (node (node (lf 15100813457) (lf 116559507521576) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 6375948356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867109) (lf 127557845188644) (lf 68727597867109) (lf 68727597867109)) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 12765696389844702937114) (lf 9002776794681489833992) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023615) (lf 118759604322360) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 819734300642705424) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 105013292728332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315726437) (lf 127550328537100) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 15944730714125) (lf 1080959575597105176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 134148203995172) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 93462515236900) (lf 7584211023) (lf 7584211023)) (lf 3391829)) (node (node (lf 30239724216359) (lf 7822347321140702724136) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843345) (lf 108858899685446) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 118758396428326) (lf 8121147447) (lf 8121147447)) (lf 117660831105059)))) (node (node (node (node (lf 1204359) (lf 1335320) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 117659958689846) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 134154915668084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 93465736675370) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 8265123229802647207990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2072789) (lf 945830694041976840) (lf 2072789) (lf 2072789)) (node (lf 17248821441) (lf 127550328750140) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910035) (lf 131951059927056) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136297) (lf 6375948300) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 127550597431308) (lf 15638257863) (lf 15638257863)) (lf 3326257)) (node (node (lf 1319063) (lf 100066027552796) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 12818350128) (lf 1630403) (lf 1630403)) (node (lf 13577312605488510992432) (lf 118759604289572) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3260771))) (node (node (node (lf 4630683653) (lf 783712101566103580) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 123158187999296) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704738771093) (lf 666607516205088776) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926889558125) (lf 4563894320) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 8265123242996786741326) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1585337444088922144) (lf 9003056017858387312648) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326221) (lf 134154915053636) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 8855391997673941401616) (lf 31337759301641) (lf 31337759301641)) (node (lf 32439015923739) (lf 105013293121556) (lf 32439015923739) (lf 32439015923739)) (node (lf 132506789404841) (lf 7305739396888977145876) (lf 132506789404841) (lf 132506789404841)) (lf 3440961)) (node (node (lf 2214830097) (lf 864776898415689756) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 122610043519032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846332147) (lf 134148203773988) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 963877533915988008) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 138552827412566) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 1098953083654012936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 134148203823152) (lf 909407) (lf 909407))) (node (node (lf 10805715081) (lf 1080981571400237142) (lf 10805715081) (lf 10805715081)) (node (lf 16443187349) (lf 105012487651336) (lf 16443187349) (lf 16443187349)) (node (lf 1925351) (lf 118758396182540) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 127557845221480) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957988797898440714) (lf 12885426200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 14965833764) (lf 68723839311901) (lf 68723839311901)) (node (lf 137454927306922) (lf 1044953870738718740) (lf 137454927306922) (lf 137454927306922)) (lf 3244363)) (node (node (lf 319523) (lf 11275272232) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 12818677828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316500) (lf 1099005860212703268) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3473789))) (node (node (node (lf 92368171745412) (lf 13087801408) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189316623) (lf 8855301942174068244526) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126021967331868826) (lf 891787497708060680) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105473) (lf 101162318069816) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 79172890460176) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 105014500835340) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 101162317971468) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 10477894764999764770828) (lf 1008906378532012056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 70922862567473) (lf 105014501081126) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449731119) (lf 101158828245028) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 88859811120685952419553314) (lf 8855446054063609479208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 14496292938) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 891803992932794406) (lf 16577880279) (lf 16577880279)) (lf 107212047581200)))) (node (node (node (node (lf 1597579) (lf 107214866432024) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 138550679928886) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327135158293) (lf 134148204101727) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 1098997067743658026) (lf 16980599003) (lf 16980599003))) (node (node (lf 1206980094371930122) (lf 16913031292) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 26941189333009) (lf 8265096210403906191418) (lf 26941189333009) (lf 26941189333009)) (node (lf 1135030266031145116) (lf 1098953083654275080) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3219847) (lf 108856617779268) (lf 3219847) (lf 3219847))) (node (node (lf 3691175955) (lf 7822203192758487072784) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 14496292876) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 81368826806292) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 1269911) (lf 116558702215196) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 14967046192) (lf 1630279) (lf 1630279)) (node (lf 16175194345) (lf 4563894308) (lf 16175194345) (lf 16175194345)) (lf 3178861))) (node (node (node (lf 1105927) (lf 927848736091652124) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 116562057658446) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12618104422856248672278) (lf 666607518889443336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619436) (lf 115454224400432) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222791) (lf 107214598504502) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 9298167936022699835476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2105569) (lf 828743699054886924) (lf 2105569) (lf 2105569)) (node (lf 3457297) (lf 118760543961158) (lf 3457297) (lf 3457297))) (node (node (lf 10330428896601853558792) (lf 819740897712504856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 118757188689940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1080992019110461608) (lf 8560117993903508357140) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567)) (node (node (lf 4362346521) (lf 8265096193911231774748) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 6375948348) (lf 7047012361) (lf 7047012361)) (node (lf 16577880243) (lf 1098987168514752548) (lf 16577880243) (lf 16577880243)) (lf 3252619))) (node (node (node (lf 1677795335) (lf 107213658980392) (lf 1677795335) (lf 1677795335)) (node (lf 10994736881380117200906) (lf 15033368672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564376788) (lf 972868788104249352) (lf 14564376788) (lf 14564376788)) (node (lf 2105591) (lf 1098993765584617520) (lf 2105591) (lf 2105591))) (node (node (lf 1812111379) (lf 1080987068958376032) (lf 1812111379) (lf 1812111379)) (node (lf 134152768077972) (lf 74773166637064) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990891) (lf 891806189405683724) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 14698127515) (lf 14630469656) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 14497079332) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314408036) (lf 828753594659684388) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440975)) (node (node (lf 1400995) (lf 8855220874082240544808) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 134148203995204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 91263492030502) (lf 16980549861) (lf 16980549861)) (lf 3441023))) (node (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 7896161322331974303790) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794261) (lf 74774038839304) (lf 1794261) (lf 1794261)) (node (lf 8658067521) (lf 1044936275599638584) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944596496389) (lf 6420223621556246741008) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 6375735308) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564517) (lf 4966613004) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 10805813397) (lf 864793387331960856) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268288176160) (lf 122610043371558) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175194287) (lf 4966449188) (lf 16175194287) (lf 16175194287)) (lf 3391835)) (node (node (lf 96218610196615) (lf 105564793733166) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 7248535626) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 93462515286058) (lf 16577650871) (lf 16577650871)) (lf 10939924496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963877532305375248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 123156980039726) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 1044950575089516626) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872496543863466164280) (lf 828755793951522858) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943849737030778894) (lf 1080959576134516782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16980336797) (lf 972878683709046792) (lf 16980336797) (lf 16980336797)) (node (lf 8657969217) (lf 1044936275868319800) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312403) (lf 100065222246416) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 6375833612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449944167) (lf 118760543928332) (lf 7449944167) (lf 7449944167)) (lf 3309867)) (node (node (lf 221207) (lf 1008919572671741976) (lf 221207) (lf 221207)) (node (lf 140750441922720) (lf 105014769516586) (lf 140750441922720) (lf 140750441922720)) (node (lf 8855513644349823500462) (lf 134148203610148) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 131954482479128) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 131953878499386) (lf 31339370061861) (lf 31339370061861)) (node (lf 134704738771155) (lf 74771354189832) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846250171) (lf 891813885987192880) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 1080959575597105187) (lf 3154255887) (lf 3154255887)) (node (lf 35737416572945) (lf 981890279936835648) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843423) (lf 1098953083654324232) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 115454224449604) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 819734305072136208) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 7248535564) (lf 12953526441) (lf 12953526441)) (node (lf 66528037642341) (lf 81368424251412) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 1564823) (lf 10469965852) (lf 1564823) (lf 1564823)) (node (lf 5839052807) (lf 118760075051058) (lf 5839052807) (lf 5839052807)) (node (lf 7852679219) (lf 127550328635428) (lf 7852679219) (lf 7852679219)) (lf 3375473))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513416) (lf 123159530176596) (lf 101166412513416) (lf 101166412513416)) (node (lf 119311441649815) (lf 74770817515528) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468946164) (lf 108856617779248) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 26939175854089) (lf 1135012667535654947) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824083) (lf 1080987063925211232) (lf 12550824083) (lf 12550824083)) (node (lf 876611) (lf 4563697676) (lf 876611) (lf 876611)) (node (lf 3277077) (lf 9003056051943247773766) (lf 3277077) (lf 3277077))) (node (node (lf 1946378251) (lf 864783491727163416) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078634) (lf 105014769303588) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449976939) (lf 118757188468756) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 10805813393) (lf 102265856147496) (lf 10805813393) (lf 10805813393)) (node (lf 180326886834184) (lf 12818677820) (lf 180326886834184) (lf 180326886834184)) (node (lf 2007157) (lf 134148203823140) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 2751668233) (lf 12215148598) (lf 2751668233) (lf 2751668233)) (node (lf 1053937981793255562) (lf 7822239238048180518958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033349713947) (lf 972870987127537672) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056431) (lf 134148204101680) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 138551552344184) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 105012488142856) (lf 30239992635415) (lf 30239992635415)) (node (lf 1597603) (lf 108856349163532) (lf 1597603) (lf 1597603)) (lf 3522847)) (node (node (lf 14698373275) (lf 819750793317302296) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 127550328922148) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 91266713174052) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 10773348921001831055364) (lf 8265006128515753967656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101190289) (lf 122610043633734) (lf 15101190289) (lf 15101190289)) (node (lf 8121147507) (lf 828753594928267302) (lf 8121147507) (lf 8121147507)) (lf 107212852977692)))) (node (node (node (node (lf 1335429) (lf 1135014318145765392) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 102266795671606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 14497079404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615731) (lf 118758664798250) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 8265006136212335362102) (lf 131403384938639) (lf 131403384938639)) (node (lf 2072801) (lf 118756383096840) (lf 2072801) (lf 2072801)) (node (lf 17249050817) (lf 118760543928380) (lf 17249050817) (lf 17249050817))) (node (node (lf 14295408773) (lf 116557896908816) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 108864469516300) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 127557845188620) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 778255) (lf 131949449314328) (lf 778255) (lf 778255)) (node (lf 581699) (lf 105015708942384) (lf 581699) (lf 581699)) (node (lf 62129722695729) (lf 101159633616932) (lf 62129722695729) (lf 62129722695729)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 116561118134336) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704470319253) (lf 1098953083653816328) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727732084845) (lf 1044936275599491120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301723143) (lf 878304194132918326) (lf 5301723143) (lf 5301723143)) (node (lf 11215908654132681310224) (lf 9298239982621621616704) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843297) (lf 118756383490056) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 118761349333060) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 864770301345923088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67624059232307) (lf 81370236092436) (lf 67624059232307) (lf 67624059232307)) (node (lf 7584161833) (lf 81371108605972) (lf 7584161833) (lf 7584161833)) (lf 3350935)) (node (node (lf 8191210140627507527822) (lf 783712105122873372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 105015709040696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255332403) (lf 14496071716) (lf 8255332403) (lf 8255332403)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 123159664394326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191327264458147414166) (lf 118756382900232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007735) (lf 115454224449584) (lf 1007735) (lf 1007735))) (node (node (lf 10035244966473436872712) (lf 113262784872526) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416606357) (lf 105012487356424) (lf 12416606357) (lf 12416606357)) (node (lf 1990885) (lf 7248052236) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 127550597431370) (lf 3424537) (lf 3424537))) (node (node (lf 3959644171) (lf 11677319192) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026781) (lf 6375833636) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 891794097328144404) (lf 7181262891) (lf 7181262891)) (lf 3457353)) (node (node (lf 15101075617) (lf 117659019165736) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 14965882948) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867093) (lf 14496399396) (lf 68727597867093) (lf 68727597867093)) (lf 3375485))) (node (node (node (lf 756683911430455428) (lf 12885426211) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 837765196256067630) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825607806998102042) (lf 828737101985349640) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1958111) (lf 945857082321043512) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 864770297587499024) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 81370235961356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 134148203610124) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 33537051025429) (lf 95665565057048) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 105014500917286) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 1044928579017981988) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 30239724199943) (lf 7896134297435675148328) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974417) (lf 1098987173548294214) (lf 1974417) (lf 1974417)) (node (lf 7986896951) (lf 91266713419814) (lf 7986896951) (lf 7986896951)) (lf 123158389325859)))) (node (node (node (node (lf 1335431) (lf 1597464) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 123157516910646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 134155385634932) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 972886382572257322) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559941) (lf 1335416) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 8855446061760190873654) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1745053) (lf 118756383162376) (lf 1745053) (lf 1745053)) (node (lf 1157563658807279808) (lf 127557845188668) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1677910023) (lf 9664659472) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136281) (lf 115461539381260) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 134148204101644) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 1319055) (lf 102265050841116) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 108864469516336) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242032) (lf 1044936275599491108) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 131954281152576) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416725) (lf 666607516607741960) (lf 16443416725) (lf 16443416725)) (node (lf 70926889558077) (lf 14496006192) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11745239183) (lf 981891933365026870) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 8265105231896812109908) (lf 1466419) (lf 1466419)) (node (lf 1585337444088922144) (lf 1098953083654602760) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375377) (lf 127550597431364) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 8265123208911926280208) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 891817739512496148) (lf 67623924949035) (lf 67623924949035)) (node (lf 132506789388457) (lf 828743700263141396) (lf 132506789388457) (lf 132506789388457)) (lf 3473729)) (node (node (lf 4362346525) (lf 9298023790048298139676) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1044940129259290680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 118760543928356) (lf 16443662547) (lf 16443662547)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 981891932425502760) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 123159932829786) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709622509781) (lf 747672308155727880) (lf 123709622509781) (lf 123709622509781)) (node (lf 909375) (lf 118761349333040) (lf 909375) (lf 909375))) (node (node (lf 87970662170760) (lf 117660831383638) (lf 87970662170760) (lf 87970662170760)) (node (lf 12349489300) (lf 860288693024784392) (lf 12349489300) (lf 12349489300)) (node (lf 1990887) (lf 91266713174028) (lf 1990887) (lf 1990887)) (node (lf 3277083) (lf 1099005866923688040) (lf 3277083) (lf 3277083))) (node (node (lf 10537361555) (lf 13825064984) (lf 10537361555) (lf 10537361555)) (node (lf 1423172670715281436) (lf 108864469516324) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 68727060930667) (lf 118757188796436) (lf 68727060930667) (lf 68727060930667)) (lf 3293515)) (node (node (lf 352291) (lf 138549740404776) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 7248535620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798484) (lf 134148204101668) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506557))) (node (node (node (lf 92368641532038) (lf 13825761358) (lf 92368641532038) (lf 92368641532038)) (node (lf 61026184060967) (lf 864786794020339758) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101288661) (lf 74771757137928) (lf 15101288661) (lf 15101288661)) (node (lf 8658067577) (lf 1098979471933341752) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 85771570872336) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 91265840758796) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 14496006156) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 10478020867438799962132) (lf 1080963973643681816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 96716463925156082222497824) (lf 105014501130278) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175194347) (lf 4026925092) (lf 16175194347) (lf 16175194347)) (lf 3473751)) (node (node (lf 88859811084653856798556166) (lf 1008898683561574440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 14967046218) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 1044953871946678310) (lf 16577880247) (lf 16577880247)) (lf 878287698908119056)))) (node (node (node (node (lf 1335443) (lf 107215269134360) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 105565599039546) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135043605) (lf 666607512983797768) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 1044928579286925354) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206980094170578948) (lf 878301994572759086) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 927847084408291392) (lf 62125695688745) (lf 62125695688745)) (node (lf 794719) (lf 972886380290555912) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 945864778902454340) (lf 3252619) (lf 3252619))) (node (node (lf 3691175943) (lf 8855220860888101011472) (lf 3691175943) (lf 3691175943)) (node (lf 66524279021593) (lf 14967046156) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577781927) (lf 118757188206612) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 5839118407) (lf 127556167467056) (lf 5839118407) (lf 5839118407)) (node (lf 17248952553) (lf 108856349261860) (lf 17248952553) (lf 17248952553)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 123159127523406) (lf 101716168335497) (lf 101716168335497)) (node (lf 12618104422856248573974) (lf 9002677715489687502856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619388) (lf 14496071728) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892968591) (lf 1135014320695902262) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 8265123247394833252438) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843361) (lf 81368424022028) (lf 1843361) (lf 1843361)) (node (lf 3490065) (lf 1044953874094161990) (lf 3490065) (lf 3490065))) (node (node (lf 10330428900450345598984) (lf 864776894657298456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 122610043224084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128108541542568) (lf 828743702544842772) (lf 128108541542568) (lf 128108541542568)) (lf 3178821)) (node (node (lf 6509830169) (lf 8265105201110486532124) (lf 6509830169) (lf 6509830169)) (node (lf 7046995977) (lf 14497079356) (lf 7046995977) (lf 7046995977)) (node (lf 16846315731) (lf 115454224449572) (lf 16846315731) (lf 16846315731)) (lf 3375481))) (node (node (node (lf 13745036271621) (lf 11677319203) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 138553498501216) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034163414) (lf 8560036922513145774088) (lf 15034163414) (lf 15034163414)) (node (lf 2105583) (lf 127557845188656) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 123158389522528) (lf 3422724115) (lf 3422724115)) (node (lf 16376021140) (lf 118760074706952) (lf 16376021140) (lf 16376021140)) (node (lf 1925315) (lf 118758664650764) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 12550627475) (lf 15033171992) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 14496292900) (lf 532543) (lf 532543)) (node (lf 1639371844329750628) (lf 91263491948580) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3457359)) (node (node (lf 1466531) (lf 7084369471799921393704) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 134155384815684) (lf 1843407) (lf 1843407)) (node (lf 16980549845) (lf 91264028901414) (lf 16980549845) (lf 16980549845)) (lf 3473791))) (node (node (node (lf 1812045835) (lf 14362632278) (lf 1812045835) (lf 1812045835)) (node (lf 61026049777679) (lf 8265096203806836424750) (lf 61026049777679) (lf 61026049777679)) (node (lf 16980336853) (lf 6789203534629336137736) (lf 16980336853) (lf 16980336853)) (node (lf 8658034801) (lf 9002956965054864048184) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190542357) (lf 7084306408210998558736) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 105015306240012) (lf 135801968418967) (lf 135801968418967)) (node (lf 6778560549) (lf 14496071692) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 87971467575444) (lf 1008911876090232856) (lf 87971467575444) (lf 87971467575444)) (node (lf 96718788228421268019740704) (lf 1044926379995160614) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943823) (lf 115454224236580) (lf 16040943823) (lf 16040943823)) (lf 3490139)) (node (node (lf 127005338443943) (lf 113261375242286) (lf 127005338443943) (lf 127005338443943)) (node (lf 102157552558725185994768402) (lf 134148203995210) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393785) (lf 93463052156970) (lf 66528440393785) (lf 66528440393785)) (lf 9664225296))))))
set_option maxRecDepth 524288 in
private def p28632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e821c2c36707093e360ed8f8c9f070da47c14f95872e3e527afc5211ebd3eee0e184b69ea71a247a94f618b863d82791c38d1e453e5e27c8f269e87013c7a14f0786da3c1a149c36d05250a661b6829887bb12b41ee426383ba098a133c1dd04cd09960ee826486070dac181430786d60c1a184c36b061110361cb840c869b0da41a6434786d20d1a1a2c3690689083e0ed820e8423076c108426983ba09a220ac3970829103e1cb840e8413076c10443b5872a0ed222ac4ab08a9114e255845288a312ac228430186d60c02182c36b06093ba61b48ee8859b077c166426b83ba09aa1d9c39507650ebe1ca83ae87630e541d84413872e104a226c4ab0899113e255844e87070d9c1c1438186ce0e0223ac4a908e90ede1ca83b69f170e5c7c544e789ce3e5a7dcc1c91ed53c762558f1c9e5b0dac796405383b6014a7dbc7d30fa218fa7dac13b1f671e1c367c7c30d9d1bfe3e186fe8ef31e343bc471f8f861c7a7d8c57d0b413ebe0e483868f731b243dc43b780ae14841db4fad817a02ec0114fab89b200641064fa9893e1a2425a4fa78d1203fc4a38f5b1f4d354e6a9841d0832351a6a9cd53083e3aba7d3c1b7069e3e960a481768dbf251c0dc878f02ee1cf436f4fa3838a3e6a7d0c61f068d12e624f84b89f3f145c29f4f9d8af215dc27449df837225e624f8681096a180c4b8c7870f831f0c3e04947893e06e425a494592e225e44a38311128925e618e831713bd25c618f8315063625c24a6c97912993e661cb84389cbb3e644d34d319c8a34c420d8e5c9f37127c34484b51eaa0df27ccca39069e28a27cbc4d90032083a1a4c369069127862a680810992096c3cc87098e5e1c224bcc97906320c3c4f0497993d60c4c549494d92f2253418689829f2b03b42094f93802200640374f919f123e327c7c2cd0046097c0b1834a9f1b01341074f8b895212ac2064f898a3e146c33942bd83b20af27c3c41b192d3e161528a7688230e5c07684109f07187c1a44f518d163d421c2c68f07093e061cb84108d571e043554f03872a14541d9420b83b6145c105470b9e061c2a7bfc0a705090d2e1b4834a9efb0da430f834a852f0db414b4f7b86ce07241c0425783ae020412b4f798b0616042744f7783ae020412e4f759eea3ac41de8ea09eeb0efc1dd8ebe9ee719e431f4f7180623d3e27b839a8e8b1e043a24eeb81c200cc20e8f1f1e2a040a364c7810d911e4e26684cf0c551c162908eea8d7b0d9c34a8f4e8bdf070c342849f0ade0d94053832b0f061e243ed87af0dc21c2c3ec86bd0f5a3db414280cd019e165c2cc82530a16010404080250a9a13b412e87070e0a1e043de86a50f261be400384c903f204742f781910cb2050c306834a9edf1a540e783869edb15bc1b282a5014e0a0a7b5c68f070d3da633e837a896f127c34284b69ecf072c1c3476989ea1da27b2c79b0dd13d8e046825a8e2f1f2c38b491b853e0aa448d4ebb9ec613f427c8eba9ec736cc27a8db49ec303dc20a42ef86c60bba7a9c35f1ea53d7e17a8eea9ebb1f6c3854f5b8f0a1b663e986d88c33186c30c84e8841b076c1064eeb83b63baa1c4c36707113d660a5846c9eaf15bc14f85989eab1ce43c5c78d0f153d4e0e2837e9ea315dc3394f4f839e0e2279fc0b70396035a742c4c91e7e158a3cfc41f01be04120f3c4f303cd1a7e04884db09b21354135815f00451a6e2758d951ce2074c01b81e91cda1bb434f879f0d363a042808e851d0613ac31d85631e9b152c73d4f4b8c3e19ca7a4c4c11e8f3cc43764f458ee21f6c3654f4389a2132c1d9469b8d36148c2814f4189923cfe3ce87cb0f213cf62c7855e83c7074c0f14f2783a63c9a79dc54b0abd3ce62a6855e9e6f0ee47384f358dea1e72799c7411e631ef43cf4f2f8c76175a3a9c16b02211a6e6ca8e71006e074c74184eb1cf6152c34d81e7045638b234dc6e90d361d4c738838d0a023a0426884cb1cf60ee41df8e79190e013c1d983d3079e020c6784f2d8bfa04b41824f2b83a607a2794c7530f961cfa793c02f03d13c96009800b00e13c8e27d8035083e0e6a790c41d01c2041278fc4fd03d13c762fe812d08a13c6e0dc8f19832212d437087db0f051ae606787d10fa61ae278bc1051e2b1bbc363c7a50d8d3c4e3a987cb0d593c4608d85eb1e1f04fc786c6091e171b4c3c687c69e13065c0ca82970cd60c1a783c57d052d15961b181190bda0bc42b0c60900f31c743ed87be80ef01e4004807680a7145c12082f700a6083a260c56509821582782c54b0ac5039e07480e7035d0a561b682949df312b42c283dc8e073be43814f038fb61e9a780c7cb0ea51d2634d87488f371f2c3814003800600042a6825a8ed318ec2b146a38d461da234ec69d0f351c6635187189dff1d543de87669dfb158c77dc7531df31f2c3ce4ef78cf2166237bc7cd0ded1d5e2808db485230db414846a78d4e1d5a77ac67f0c091bd63e586f49de71e24778c7af0d79049e093812b00453bbe094812500450e1e1b383869ddb029c15080ce9dd7015c1074ee983920e1a1bec35f06f93b9e035806d00453b960ed801909b20842771c3b9077e327a0f2c1d303c93b86331865b02b60d2265cc05100a606ba490c2a3055a2482618cedf186200940148cb898633b7c618802f183d3b7e013802d0066308276ec1c506f5) (ReplayFast.packedGroup 6 0x3e3426a826881eb03d407881aea13b14bc1e2509b821a05fa84cc00b002601d284bc681200706fc8015095852a0a4432f858307120c9c1908f8ca12731f41dd8e4ca123056c0bf508f82b60d2a835c06320753fae091906a8e4f1c9c3994fd3838a3f4a2a1c6171fd515062a084cb0a85423605481b513c2422e77980cc840b02f410282969ffb070c7fe80ce9e33127c08d8f18a11301040fc506f8b0a41ba843c291034a0c22842c063027d420e36987208e531ca40bb5081807201c283fc125060141f61ea907b8ebe1e2283cc1bf1ec541de0968452a0eb0aac4ea4f6389723d8c31f50738e461e62838cfad052d41be05f8296a0db0634067506b8be60bba805d00b0eb941a63708762a0cf048c2f98f08a0bb0c941c4865d0cbe4172394c6dd0e51419636786d6a0c701847a8506186c21c94354833d02260adc182505f829611aa82dc1fb05260a44335905aa0bb07ec14b905b834a0c1a82cc52100ae0ed27c7c0bf1f1d415e04d90558d6a1d1a829c25d00821c1e3528706a0a316141f9504f80b207ac826c523049d412e7b184b8a06b06e407f9035128d41263ba8786a08f0df40bc90458dba1ce2821c77120831e0c25c41598d263d9a0abc15702b23b9a81fc167035d1a8608b8115057a1c6435050178292405a81ec15702b2008a80bc353202d40ee08c813e9ed7072c7b550398a5e01943a15037897240d67d98140a0671ad43d145f58bea19ca2dec5bd0ce540c60e4902f8d260e1a816c575050540ae39c878b097140a6018809ea04f013c03846278c4e0d2a812c6990dd23caa811c3550cfa0df2810c787203f1d341e2501d86a615ca80dc7890f5a3bc43c18f5d0556029c2b78f570fb2089406745ef854a17ba80cc6670695405e30a833ea02b0df432090138f4a1cca808c5231f61403e3a78788a01b07ec18381a51e0d402e3ba843ea013018c067459b814606242cd50079f7e165a802c1c300c6400e25c8fb3027d400602c81eb04953ffe14882970b0209a2068c06301a23ff677984b89ff70dec7e2813e9ff33bbc1834ff781620f5a7fac62908e93fce07f813a9fe30e7c7f7c5f31fdb048c21f45738c2a05241b0867b0372127c3c187850e4a1b643d2833f067a05dc0bc86410c7e246c040854d0b4e037c2af879d0f361c5c373825b057a17c42b987909f370ab47cd4feb82a611b27f4c04d04193f9e08d813e9fcb15b41ea4fe380ca033a7f0c4f91fbf3e5c7eecf470ac5192e7ae82828b370cfc12982948b2b166c32585949fb706dc7ecc68706f93f5e35f87389fab02dc14a4fd38d120df27e8cf5b02f13f3e7df85989f9b140429f4fcb8f5a16627e4c73b0f653f1e0c681389f8b1b4c39c4fc3873e0f127e0c56d0b313efe25c8fbd8f161ec2776ceed019d3e462be82949f1f161414a4f7f8aea0a12380c7010f651d0e0678eed0b311a8e35187429ed3184c2354f638f4a1e127accfbb1ea33bcc0674f4f844a360a384c7090dc93cbe05380ce9e3f07241c44f1b8092012c0d74f0983221e5a776c6c10f6513263db84c89dd7184c3d74edd8152033a4f0c67b0971253620c8d26928b15f4149472b8e561e3a48dc63f09ea19022f7c3690bdd1f8e0ef8f8e8fc3075c4f047df893e3c6a3eec1db1f2112d634084b48fb713f47974565862e159230dc61b1ea11f661b28f7e8fa725144a647d18556246a3e6c35f1ed11f2e0e98eea8f870e347a747bd8a9e3d8a3d7c4a11eb11e7e0cc8f088f1b00cc78f41e783a6079a3c0c0350f3d0aee0ec82ba83c3074c0f0437f86be0dfa141c365050509660eb825884bb075c12e425b83ae096a3bfc1c11dd90bc61b182f083f307540fc41f583aa07d20fbc1d503ed07ce0ea81f2850b0d9414243cf87220f3a179c36305e50bb61b182ec85d70d8c175428786ca0a1a140c36505010afe0ec82be8e7b0d7c76e437b86be0dea1bcc35f06f10dde1af837687370e341cd4401872610021d5c38f07550ff61c983fc880b0e4c20243ff87260ffa236c4a108d90f5625283d48dc31cf4370473b8e7a1cea395c73d0e551c8e39e87228e031cf438046d58e7a1b52360c73d0d8106463c681908dbb1e3436e47618f1a1d82397c78d0efd1afe3c686be8da71e3436940078e5e001a38ac72f0e291bce39786f28d6b1cbc35a471b8e5e1c6a352c7810d491ace3c086b28f5b1ebc3d6475f8f5e1d7a3a7c7af0e9d1dbe3e1876e8eeb1f0c3ba474d8f861d323d2c7d30fa11df63e9877c8edb1f4c3b647278fa61c9a3c8c7db0f211aa63ed86a88ef71f6c3bd47718fb61dc23adc7db0eb51c963ed87248e3b1f6c38e41558f4a05523dbc7a50f6d1cb63d2872c8eab1ef43aa47138f7a1c4a358c7bd0d611c463e687108dcf1f2c37346998f961a623b2c7cb0ec919663ef86588f331f8c32c47978fc219623cac7dd0cb11e463ec865889931e5426446e78f221322372c79909911b8e3cb84c883231b940c846e18dce064236bc6e303211aa6370819082ab1b5c0aa40078d52001a352c6a5000d1a8635080068d331a6400341e983a613d40f4434186c20d0219dc36106750cf61b0833c867f0d8419f446f894211ba235c4a108d510f6251843c887f128c21f43d7894a0f5a1e6c39107990f461c883d087970e441e544038726100a258c49f096112ce24f84b29f5307147d44fa186d2)) (q (ReplayFast.packedGroup 6 0x90456b8bae95bf2b6c1b58af506da082c1098adf165a079456d8adf0de21d145738af516ea3c8c1dd8b3695cf3b9456fcadb15ea0dac1b6820b0426090c568803303ca1bc43a28f2315b12b6e1b58af506da082c109824316ea19c40d5819915d62fbc27e8be515b244f40f286ed1e622b7c25d8ae701ae0f7456d83f30a9644c25f2caeb17de13f41b58af506da082c109802903ca2fbc0148aeb09fa171c57a836b06da082c1208b750de21d14772839b08322f92772c6f10d6600a45ca8b09019244d404d4bef95ea2f6e1b5836d0416090c5ba8b57226e2d425ddcbbb054223ac187890697770dac1b6894f17630c3c4fc4aeb95d62bd41b5836d041609045d78b9517b60b4c5d28bb906e20da41b38b6f143e0cb45c34aeb86d62bd41b6820b04862dd45d88bef15d52ec689c84ff06d62bd41b6820b048644f4109851716ea3b940ed8501227e079437886ed0e8a3cc43e1841717622b7c29c858907d6157c88e854509d12ec61b58af506da082c121913d227213fc10981e50de21bb438986ab0a2e084401e824116ea0eec5d88b9717762c3a89fc36b15ea0db4105824316ea2b9c1dd8beaa2730dac89c8af4a27b00dc0158ad297770dac1b6820b04862eec575836b06da082c1218adf086a440a5ddcb7517762fbe1dd8bee97770dac1b685170416084c5ba85010776018c29c858917760dc415a513b8862440a605c36906d6443416685b9181544e61b6820b04862dd45ab913787762b4a89ac08317952f9616c910d07762f92587c06907762e5c0648b0e95af0dac1b6820b0482090c56b8b7507762ec2899c317063a2842898c5890abd2dbe1b4836b06da09945b78262a25f1c7c36b512d93860a844e4512b8ebe1dda894c36906d6449e07582cca24b3c2c09d5123855a0a945385121847e082288fc08101352f865ba83b917c143d62a5803716ea3cac3768f310abe0ee42c78b96a08b1ba40f14b818a9e0f3a596c029004e2cb25bbc4a501620642476c8ed062223ba5bac36b06da2dc6290805704212dbe26a801304212d1601b84ff07361d1c3798f2a95eb2dc45b78b4516ea2e0457a8b7709fe00dc87a8f9701061ba437886ed1e021acc79883d1013e026c2b1855f029606dc1568355204641140bb511d834e19b42db845508b14456041911496f7110402783b496e32dc45bd511b8106027a5b8cb712227105c881511188822dce25d845a96e32dc48888b4500661bc4364810522262e0487a86ed1e622dbc5b983550ac544465a2803322223caa88cc7450735445e39086d30275445637886b3013d444e5a2911189f22e025bcc5b70bc52dc607080df16f244345b8510f8cee1592886c36906d6442e07b85c305994426219910389761182880cf310ab92dbe5b78b8116e62d141b4836d06ce2bd401789fd143e440c87a82a52201441e0f09105a1e6026a881cb4509f23e5c87a86f10dda1acc79880a106a6158a880cb451f2e1bb479884f90abd2a465568317152143fe51c8a11062e255287eca39061e286a87dc63b14c543e62768f3ca1ef020404f50f58a962dda7bbc54d1eed43ce35886eca1e3163c0f186ed0dd63cc434e855f098614ca877c03302063c540f250ed88821042875c4410a2a0ed2874c5b101ca1002873cf2b0baa43963db86eea1c716dc7ca420986d60db40268208a1c30d8430a8790a1bf1c7439850dd8e761e6286dc1dd03b60a4a2dec5c10b79436630a8640a1af00cc0f050d58bd6180a869c56f054a1662868c9710c15433e32e866b0b4141f60e180a920fa12e27b1c67b1ec502d60df8063206d02ce05980b500453f5e7eb837ea19b052430a833ca1971a24864416d836a1e0c3c486a91de205b406550c9838612e2863c5f302460bc2862c353144d430e08d85eb0879392e72583bb1c81430615b85c705bd42fe2c987ad0cb142f60e58380a17708b46c150b98232019c80150b7a16e42e46cb82291c5d42e611b82311ae942de6378c890456311285ac1bf216142ce3c387890f821eb430486530b2542c625c82eb215f1c8c3c750ad86420e0284fc2970cbe0e1a84ac42708a91b6e3d686daa07f072c54b4fd18372052c75fcfd1097104be0e5812f152f0c9c1c049f5862e42824bdc3e307650bae18b81190bda0bc2097c1cb070204bc7b38693016e197c14b86950cea0c840f582ea92f314ac4fa42eb94ba257c17589f5152e25ce2988564882b257c52d82eb942e14ac2b2412f9e7e3d9c34980b70cbe0a5c02681eb0d2a198432d865d0cea072c84a80591ed60d9c75f80f507020c8403a8f8d0e0a002c84f84d509ae09a41758415025e40fa175c30b12e6114c0ce8349056e044c80182ea92e7109423042eb87ea24ec4b289730372278420382ea92e725444b18961127625944ac85ed127b14ac0dc85cf12f10bae3c387830e3e1dec1758973127a25ec855c61320bd42a67478e8b07723a5a75fc3e31e7e3d9c05b81cb1d7e0e0279bce811e6e39e2853c12d08a93afe32f8297009a01d401c86930a8207ac34a805906160c84382865d0cea3afc22f846109621154218878702260b7c367871f056e0bac4a890a5837e04fa75fc44d1d7d428e2f586049d7f428c4b1894312c2255c4ad852d073e3afa851c1bf09721e1c367813f142b046408d8a14a143046484b509f8072002c7bd90910642) (ReplayFast.packedGroup 6 0xf4c89a855ea2bb187c1608349033a0c028adc14b22ad45660dc8176a2af06e40bc5155815202b4356809aa2a70c44187898ca2a31a0485150438d0206fc82190c2a29f1d94200514d8556033a78bc0331e2e07928a5c7710f7d451e22c8bd09e2b3c548a35149883a1752872d0e503c9451e0198102a28b0ee45e84bef88562fba8a1c7470d6a447a8a0cf01079d44fe0b5862d093944f62858041044a07da89cc5ed0f2103b621680eca26f0714344837f1eaa3ea289ac58907e544c6365813ea0d341a41ea512981523ff2603c039047e301a793c4f31e4d30368098c0ca243180c88ec7c10f29446634090f5897225c4304505f8b4e175a823c11b037e19ec816cfb50971405618f8f10a027129c255845e9f973ca43e140af80821a62056c0ad015e1a627c5c7c10c111ee63dc85d69ec302c48164f4b9dca0dfa79ec6851f763cce7de85989dfb1f0c82a8aec9dcb3f2c39b4c0ba02618fa603c04d00e903b625584a901d92fbe2db8f8a81db03b42074beb872e3d825f4c04f07612f962f5811b0d060c741bf87350d9e1dd43e0813f17c310fc1de860897b718a40b3834a979719f43099014976f152c572c4f715c92e5e0ed8248971f127c2e784b512e218125bac68b1e952d9602381f696af145c53745ad8b5a16c419e4b258de63e5a589c1731e2e3caa584c26709aa083257cc62d09812bc60648aed8106026a0aec15d08e92b26285804103ed0f3e041854b079d29be17a820e9363187c32349ab8a1642224bec35703c91bde2ee86468b5f17f485345ab8106152c77e83ce8abb00bc0148c268573039415f82b91e550d76351839a86b308540f243578dee1baa080caf11612040420b8b44857713f42d381e5057a0ae638b86e884d73f740f241ef836e411a0aac0e502a905c627f80371e5505562d8840282032c14578846d033206845848aff15da05fc01b84ff1e561ba437886ef0dda1bcc3648f3105ae0b7c0aa8b250e2e037c15f85a3098a0aec3cd838d15920bcc0ea836906da040457c8b131e0a157c31685e3099a14041358b2100f614ac34c81ef14dd055606f838d06d60db41b3832d15f22c4c0b88b251e0a0d444d58155136105c658983531e0a2c920aac2b905e607541b4836d03e207bc37286990a8a01ec13541018e5a0c2c06f82f306ba0cb42a68171057e0aec12c825d0c7218cc2d582e704de09ec13c80890f2e04040c881b302a905c606f82f306ba0cb42a6825904ba0afc1ac835b0576157413d8279011216ac2d7868702e20b9c7844155865a1cb41ab81bd0cfa0dfc39c873103221e4407180890c260552080c36906ce04041aa897c966f158c31685e2966b1cec3e44b2d857e1c6c3724b298d060dfa515c355145501160ea8085008a001a58bc0ed02212c3e26684dd0bc52c0e2a6856295eb1a643614ad78dea07da236caf115ae11b2575c03715b12b961cd8f330abd2b3e20c839a959701c4123446d95ca2bb42368b0905e600dc10b81e50de21b248868b1701c2106c081810502d60da41b58367160a2bec72e8371062e2842236cb09006e2b94567910d15962b2458b8aed160611b41688b2888db11b40f24acb85e6085459882f3042a2b2c5d182d1171d2b2e1798215006e44347958b9b159611b62d2841d01c20e4c17981d506ba1ba437886ef0eca1b243db840108063c8408185d50bae17ac08d8613029606cc33b86091e221f1c020872f03221a64043846c95cf018c4a74ae5961200dc16782d3221a0bcc58b8b2916061064572496786220c744b34ae5842e2b6656c81e4959f4434179821b161200dc56782d32252168c16781e70dde1edc58b8b291606106456fc6010ba92b3e5768b09006e0bcc10d81e70de21d1479182f30a4607ac1b4836b165216e41df82cd159e003400a82d1049201d256dc41b07352b6688c86f095a3006c166472383c614167a3855e85e71c8c56d82f309e63cac56d82f309e62bd45ba850507722fac87a8be08a0b1bb4798850517292b361dc8b968f332b7c374472395ea0bcc56d802f09e61e64104821303c61c8c57d479995b600a40178ace8e472b6c01b86ed1e62141656d82f309e62f5479e854b17950bce56d8ad105e62b9401b8bd285e72bd41b5836d15b20134108850515b62b4460c84f903a62b9c5ba8be9071e082410981e30dd21b9c3768f310ac6183c5cf855f0b1616448908bb7159a069c1ae866d06ce2eb48868455180e16a43cc8723178a0dc45188a1102460bca572cad115ea0dac1b68ad9009a08442828adb183213e40e98ae716ea2fa41c782090426078c37486e70dda3cc42b185b116422e7c2af858b0b22183c1ae8acd0b561e5c39786f10d663c045fc808307a2417c04f4ad995a22b9456c8bd295cf152c5fc4adb95b62d4256fcf01079d2b6e5688af516ea2d941dc8b5695b32b4457a8b75077e0eec5f44ad195ea2f6c5688ad789f213fc5ea4ad186d62bd41b6820b04862b6c568821315ae0792568c033165a2b4256bcadf15b62bd41b5836d0a2e084400a820b0482090c378874515ae2b440198ad915a20e6c20d8c0b05ad2b5e37886ab15b62bd41b5836d0a2e084401e820b04262dd45968ad715ce0eec59b8137161d2b9e57a8adb0de21aac56b836b06da082c5968517042200f41098b95166a04dc03480c916112b5e1b5836d0416))) (q (q (ReplayFast.packedGroup 6 0x2e4532809d14bd02e631d8dd50eae091462a83f307b20eec6de40a18cce197c32385f1169e02e431d80a114c9311e2f686088143164451d82ad12320dcc18583ed14be0c8c04ec4b9143a1e1c2f68f8a80030284000809c8173164418580b91476299415683731232182c3e3878b09720a361f68a5e81732d3c6ea824518aa09046b4804103aa1d5c015838d0b220c2c2658667188e0a8c1568355236202e41dd8585051a37446de84bb1e060ebc1f98013088246a47ff8dcb19a2371c1a482cf0142020c69086ad1b3f038434c4c479472182c6e887c709761e2c2588a34969f197c5a78a6313a6463431d8c47146e0e1c0e58961122a018403b8c54988f274c3338355054e269448a815b038e2d2e5a58348969f197c31b863b0a8237525a5c2cf02fd17c6333865f0c8e369c2f88daa8c5f013c78145f19b3a0c2c2a08213048a09046238d5f005617c4531919f176e36822f8cc470cbe17c47b7838703960fcc1ec83bb1b3d17c62c88c47099617c451d83bb1b4a367c1ec83af0882368c20c8a4d08ae297c39e81c5205517c62c88c47008200ac5a78b4b099a132c2b3862f23863bf415191c507c633146d0858715da02dc35680d70dea06c40f981f706f617c486e51c5922e24142e78585121e12241f94efd9472173c6628efd1b41470e0648cc48c6f275c31b82a91ece28ea8e0d1bd12160aa447d51bd85560ab44e446af8d5e0f8c388858704da0aba88ec15b069136a603d809a8c6f275c155891886eb0824333865f1b5218dc3238375070636641b88dd7147628e417085cf1b9e36ee2198a2e96d30c7c4aa46378a02374a318d11d0c110dd61048da91b76375c5b58b690cce197c3238567064e18dc1ba8a63233e0d54524849713490dd61048da90ace199c32f86471b762da45b58dd71ba60914193863706ea090415182ad236202e46e98245064618c205cc4cd0996161c4828a0d01720d5406b81c7132518c61858da90ace161414691bd0c62299450e91bf8bda164c30490bf8f821eaa318cb6b16d236a42b3863106aa35b44ca89a70bda42fa8dec919122e0d542e788f7121e12341f951b1a37a423c8d8899306aa28328ded139237628341a889faa37702dc148513992320d444844637946e28ec51c86370c62164c19187a7227228428d8c34b033e0a426ddc2090a82374a147c7890f5a164a104c28f1b76163c32f83830a4628dc8d891b71b1a08241288249009a132c333865f0bba46e4531918d04220d54145908f1349082632f8383146e46dc6c685230cce19bc4e98221216e357410491b9899a197c2ee918d058246528dbca61236b0c744b051b3854228228d8c58f0cbe0e0c51b86670c8e298c53091b106e218ec6cd51b19b5618046c64dbb8cbe0a3c1c185231b52366411a8371139209446b38dbb077236ca8d7c28b0b0d46b64e489d706a2271a8d5c9930546266257acaf5020946a60c9819f01ad469e0e3817ea34b046c80151a393ae468c4e3819302b60e1c8ce51a386a20d4c4e48faf1321468602783b2a33f173c530519782b6362e16883489ae3161428c428f851e148c6b88d8b0b1e464e28185dd20f3199c32f918d14c60c9c1688a3706920d540ad89a49b17148c6d98d8b0496359c1dc8dba9fd30f8c2c34f4387b214626c5c23f077e314a6b8c5231b52163c6628d71049636747a183d91b153d0e7a18d8b8772367a6b8c4cd099608fc62380c9122a0f8c2c381fd077a0ecc6cf4d6787b23d0a537c4cd0996465a147c28f0e0608846b3858f20f11c0e4e9852b13a90a3e333865f0e061bdc26686670cde197c147823714de163c531918d0c76465417a820905a23152537c4cd0996197c629804d1fd229bc14591951b1635c48c69193065a0aa450f428f899a132c4e9858f199e467c62980c911f60f8c2c3828f1e7e035c0e3919ca33f1334265804d1fd229bc14591951b1635c419689c69adb071c06b4703899636a4662858f13a608dc6238fe904da0a2c6b6854d22f61c0c87c519d93ae26441aa89c8a3370a9c51b51998f7e18128c6ca63144e46341a88faf146d465e145820d0026099a8cac667068e0d24145809104cd464e1c38faf231a0aac0e5919191ee24241a98918a31f199c32f86f6a31b26948628a62a0f314c4530472389f21c8a15cc5b1057140de0df90369e3306fc78c40d18376034256fc4ef15bd2b6e01a8ada962700bc5894b8f8cee2e3a835c67b20f11f760dd906a841308243ee518ba3021ff2845c1c32115462601781e4a30f00cc0f24b7586d22dd28c2c03107353c1627b8f0496ef0d945bb4f9b83863e6a25ac49f0969460e3408564a2cf04a48b350a78bfa429a4d5c2251355157601b855ca19b0d4c86650ed885243b2811c1b72045438e0dc89e09ee30e347b847bd83ae1ef23c6c1d30f191cf6344873c885f10bc8715181853a212a8bfc8710536212a8bed0b7044e08d4628517b8102153412d50778bfa41da8bcc5110a2619ca8bbc5ed05dd45d625c907b07ad45ce0338313214945c633586670b8a3e728b7c4d909a214e28b6c055076145ae24b9169890a104a28cc5190765459e1008306a17708cc11c90baa2cb142c0fb516385e6086410a8ad4a2c312b405c81aea2bf06f409d50a7a14e04b4213845291d306dc0e081bd11d1422e15280a721163eea89ac3cf0a96) (ReplayFast.packedGroup 6 0x250c25c87830e4a264432f9135231e051a89ac66b061644d46de8305231e0adc16089d7219a271a909cd8d13a548460fb90458dea4112907d18f233943ce01790f3223d4836017800121e743cc0f2520b899a132c0978fe8a41332bc903ceb307763b02902ce19077a387a8c1c3d918d638541dd8e18a1a3199c32f86470b8e298486884b48e7b197c7b3463787ce27420a3c991139218dc8ce873d21c5050604e919b0cbe0e0c0a08147042a08ac8cd832112c2298450c91831dfb3dbc52d4141828e466c32f83830556085411583211dfa367448391831ede244a09ec141030204f2901c3b91a1148060c38176828f466c32f838309d6051a8ffc4951399051e8e085852336197c7b78faf13a6264419081d311f6272c42689d11286078c4ea89c501521a143788363023227d43ef805f00b605140a386a4a3fb1c7c8bb51db883e2d125a7cb4f132147068ed89d3122a0a74504519ba382274c8cd89149ae3083402b8d70a3f7118422f91f9884a11528fbc15f1dcd47d63418ffa988308cc10e8c409ff706f47fd4c51808e4592106c05704190886620822118a147ce627821f1ac547c66e6858f1b9d3c362f68f0d0fb9437e34181bd21bd2cd61bd8b350c113b8e2f68b8e996b32b47718c969947328c65a83b9193947be1918a18a3db17b408c8f08a3d737341108d62a3d301340258308a3cf1a048f2c1bf097146fe6c791bf1889476e8ed829f055624128f1c94f053e250a8f0c9c513a2477e08c9002a3bb23ac48981bf21e92b9e1528ae6a3b723ec15289c2a3b3018c03388faa3af1d4439d837b036e00021ecc3d900ae0eca8eac8eb23a70a944a751d193f20a9448351cf91f6019c47551cd80b20c444ab8951060e044c096895b0bd6471280fd01f0eb9472e4aa82a3129d47266278daf077636da8e3c417233d47161cf8fc3087e1dc43a5433b8ace19ac2f88a3923864714187858523760f1450d8a4304a61d2c18187250eb60adc16083d71452062419d51c58cd628e48e1830f0b0a286c5218307073e04b452951c3a32e28e286fc2eb21be0dea8dfc3bb1b2146f6525831d145d46de51c82a3061e282c0fd8a1aa3630c444a8519f87da11828cbc2a31415458681582a9145a0e7c518502ba056272a807d00f097144d61878313139143ee1f68a16a1bb19fc8df50c58f7e1f2438e873b05e206041bd47c58e9e1f1283ac3ed14b940ae1cf89ce9f1706f462a4efd91d60aac4a14dd5862e0c7c4e24dcb92860aa44aa4dc3863a0c7c4e44dbd94220aa44e24dbb838a43d26dcc1b921e936ae0e381cd1345368e1cf843e9b43255415688ea9b3b41d448b4d8d9b1a0a8c15489c29b1b272414f89fc9b1727144ea8317128535ce48782ad145d35be29889d28d4f1a9c6b4c1a501ad33461de83bf1d4533167d4873d9eaa1cf262ac68920561cf25b1c1cb071129be51c82a913a91abe25d83f28be328e41bac2ad122d0dce48b828d854a282a104c209054a0a8c485420993fa0ab448240a194760ab448c409d8cbe08241ba809d0706199c0508a37051a0dc46cb85010c8e43ec6cd428d8cbe0e0c51b91b71b19028632f809d0706199c3358591014217c428086470d5e28ec31b82a3055a0dc41b98a0d123229943ab90f505191d5e2f585ed14aa287409686f783f60c1a357c501099a132c31d8d9b0eae0dc46688dc700621bdc1098a6f12161abc5764a6f81820a944fe858507e612ec6e846f7899a132c8de91c113922bb41f1821d053e1ab42c38d690f360a2c8bd8d728be3028432f809d0706199c6cb83710be21bdc51d45f19b2e0dc42c8865f0706133426586330c7636c46668dc3006217c41248a3914de09b4152858707c6242a537cb6716c6159c4fe81fb142217b489045f1a37a2724576821d053e1ab46b2879b14de45ec6b740a18cbe02741c186671b4e36342808647014228ec532831d12c902866ce85011b56197c1c185f101420b822f8c2a3055a4714662803107da368457686b50e8e3dc420b84611b49028651c85cf1b76369204ec6670cbe02742808da7014217c451b83871f5e064c4d28c551b1643122f8c5011b4e17c462ac5dd14c517c6333865f0c5a0d548c691971349028662a832718aa084c04e85f10a0236c46668031014208fc6b38d651b72011c28785dd14760a8c15681f71b861bf4690c6b315d902862808db10bba333462880c91476246415183ed141a370c05b854b0141315604e85f10cbe177431b4b4f855623da353c4cd099619c48d480d722c202dc2c345f18be20c9c2f882130a02369c2758b4f047e359c6b28db9199a1a9c1f68dcd0d6310c423046a78a1e011c353890b05460d540fb80010d621be2353c50f008e0a940fb86fd0df21a9c7988dc31b9a12ec89a4b4f8a0236c426684cb18a2092c0158ccd1b86032457686ad1e020f3c1e983bb0b0e36e40fe83b28be31404316865f0be20e1c7d78193039633345a7807718a12d3e6d38667019223ec8c8821f069629bc6b245f18a0236c48de91c107da33346e1803115da1ad43a38f711b9a02e620b8460814333340418c5100562bb435686b501ae3c043a381c707a23dc423184170939027618586670cbe191c2f8809d14c618e431d8a611ba2182c25d87c714b61e2c258409d8cce197c32385f1169e0c2c2c880a11ede0e1c19281b10396)) (q (ReplayFast.packedGroup 6 0x84c2758567010a0fcc001808d00b20474124830b12c206ec29991890dda1c4c79882b10982157c316854b07aa1d8c39d87cd20f2140a299c1bb0152084c2b380cb0d6e1d6c1ea811f8a961c8a08ec21304da000c2528567051607ec11f8a190d7a0d8c51b811d23121bb479884c10abe19f42a5854907aa1d7c32c85ed14c1047611f821319b6338418890f0811b132c125828b07b202340648c6918ca0ee4631408d984633741de8ce0810b001448a8a41099a132c2c3826d042613ac1f9811f234204741248085005e079437486f5011a2b5c762408d86162454109856712c2023405483b91bea0f5c28581f50eba1b3c3ee411d84da084c2758567051607ec11f8a190d7a28dc2c8802f03ca1ba4375811d0d3a383470f8e1906221424299459199ea0e8e1888a60823f084c27584cb04960a2c1ec8c2d019232cc635408d9d460e8c75b4005823e023429180050f3216141b9865f070616441ef8ae68f33487c00243a199262d9462d411f811a148c32f80050ace1f142c283730cfe164c3d8878b064e19fc35e8389244206c42598912811b001410984cd09d60e84792811f0b1e023401791890dd21bc43cd8f010d66487c1e98585079e099c70d808122f60a9404d408d8b1e3c9410984cd09d61f141e9858504ce3434670808d0a961e6463647c59ede0fca08fc00507423c9410984cd09d61f1468a802f03ca1ba437a8f011ace2e0c1e9858504ce3b3c0418b81023d2e0e6b38ec504261334265858707e609b435e823f15af2d946fc47c5800a14ac7b783f30b0a0dca1d1cc511bdd0e86002832704a1096e33f856484af00dc0f240058412161491184a504da001410981d309d6132c2b391a104ae16442c787c50a02090c2f883a323121ba437986f515ae0e8412d8b83014208242c2848f07e52e0e1c785570dca172430785e71706448256bc2090b0a0fcc24780a1240a173c3578ec2874708242c2922304da2b5c1d183a1242232de3578cd495af08242c28cfb1a160fcc247921716891f1612b858f000a08242c29223042613ac63686e90dea2b5c124820904da016410987c504b6468a3e2c30b0a06171c2c785910be20f143e2860a95af13ac109858f18da1ba411f8ad698db07948c480371a012b5e2c78c6d041209b43cd917b15ad31b6104828b2432382a56bc58f243233ca12bc4cb000a08242c291a100b2084c275856704ae148c28082430be219fc2c987ab0e9a0f1482282090b0a488c1368ad7005e0794378874504b608242c28dfb07e6123c0504ad799ae096c68444c795ae1ba212cc01500e1095e2658005041216148d0922304da084c2758085005e079437482570dea09647628df904b70e8c1d081f684b314ac2f840859ace021212bc2090b0a488c13682130ace01340fd828b0a32051c042802f03ca047c08e86e8823f387c70a83b91c3104763cd802f03ca1bc43598363094a074c3de808104ae43dc879825b029206d405484c720d2047408f8698810b34549018d02800b32dc2758213233a15740f286f10e8a1acc35586e90dea17c433f850104121614911826d03a6132c2b383f3091e02842ab8005010a096412391a323fe31b49028aed0b9e329a12cc90b0cfe148c104821303d607ec120828b07b2051c12c8565062201a40218e08810b140424780a10be2021490285cf097632c2902c4891ae5460e2e7860a98db30bc8c18c2684b331b48c18c62810b018c6d040058f3612943de825b04b2001404283610c2a0f543af86590bce17a437351838b9e1f0a65bd19d041216142b385f109d6084c2ae81e50de21d1437486f50f36140426583f3091e02849029183048e37ec8ff8c9b244a32da8ffc20904da01040f982e323fd37ee6f78dfb244b173c1cd52058a4619fc2c987b10ec21eac38f9223041209b412987bd240a0f540518290a33b46741285223945a0ab44865205841207ac0fd814705d63682630c5850426092c0f5828b03fa14646168cb3240a3182659d0f3019232cc650cca10772326a616cd15185a0ef468451dd8d024852630cc6b05163182573c30b064a47442f691dd054a2b9c4a789f5140d488615290c9140d487e1f9921d864e1af290dccb31d6e0eec7625219841207ec0a38da1062e17c2880d1010dd9000e2a6855f0f3a1e8c3cd86f30006079290bc5cf0141460e1459182a42b070c907c4b91de6032a5b2c50f16c9482e2b289608ac31584863519da33a092a8ffc5f11b4214ac33f830b028e17b408c86090f8e1efc369871d0fba0bbc48582b722be03e416f519d8be207ac8ce51a38be24676295867f064636842b2814794220ab448341418282482c0a351358e3a0bc2868c1b706aa1f320a3c09d028e08a41158227028244d451b83ed21a2296a8cac77d0e6543464b08689038a133432f866b20063e2c0898119143243448c682c1232a0c2289ac2290456089c1548d8d016e0fb451a8685099e372c338866f0cd606fc80184b90226046c3c38a310e9a44d41e28999073a071c22a80f522d544d681a8b45078d051e0a09213016e274c0a3805907da274434289c9226a0dc48ce920f13920dc402c83ed13a21a146e586710cde197c8018113035e126c8d1519d838e250c4c8919d206a47fa89ac14113a60fb44e889c912863e2c6e18a6e828f0fb44e889c9038a1a1406b8195038e) (ReplayFast.packedGroup 6 0xc5c30441418d0a0a3c25c409d92b23b8c4b24069995a163c65740438d12400a01ec5e10a05000e0218141007a01644b08003064e28dc5308683048a0c2c0348a190232464c7fd406982820c8c001c04314c2010c00181410182084c04e84eb0782000c021803d00b2258432f8b63146e01a419d8a5a80d31a0c18e866b20063e2c4fa90370226286407c830723720b82021c03d0282010c001809d00d20fb4265866b0b2216148d0868705460c2c0f9896312be14ac0e290f50bda0c8c4a841f38d0e08fc122830b00b206f40f98a5d0a560c8c50b869d8bda046478741f38d0e0c2c10984eb206e0e8401981130232045c0f286e90dea07cc34e852b0646286a34ecdf708c2117c84a85028b230a8c1b780592396470c50389f5064627e21d0c685200501a601e804300d20c9c0a0406982820c2c00180590182084c04e84eb12aa28e42958069146a0e8413682af0e221bac0f2803700660f1c3a5813c80d327d434e404382820274021865f00062d8c01e80c100d20fb46b3824903d60164109859105461a1c353852b1416258c52e81fb2006046450d46a789d633cc8c4802f0de21acc5768e7c8b23255451c867f0a56159434d8a110787118422f90a70a0501a60a080430492197c0018b63007a016426684cb07b2255451c83c3062e28440fd806887b31e648e5896303f646c21e1c955146a28e40df83170d0a14ac50884b90f0e1d343e083c5073a140c2e385e121aa118483b8a308087050401e80030cbe2d8c04e806d00860fb400143a180060cee26684cb00d30f9c2c340438486140429180590426199c32f85670cd6010c343806914ba257c0de831d067647d409f86d10da6191c3d687c714be164c31d860a8677044c08c8307142d01a634382a30486148c02c866b00d20cec4b19003022604641838a1a8677071434386670cbe159c33590f5097231543c387890f821eb4323860b0b2618ec3ab8a0c80d3090c291805906e201a419d896280d3090c291866b063a472c2c291cc8087074c26984d109d621cc4aa8a35147206fc34289f5097228443c383070d9e1d34089812d1dde04e41e28a3100f600cc8c383a72086367c374403d808600f40a08a610786296c034824b03d61a041938a37038a12e43c383230e3e0e82034c523064e28dc0e28068878700f400180c10282084c04e84cd09d6132c1f38587078309b415987110dd6078a1d0ca1905d62582034c681061643d42f691ee808700f400180c10282084c04e84eb0cbe2d8c1238a3714c22b9c13681fb0566286438883110dd607940148037190500f602180030182050404e84eb00d22b9c35381c7039a00f4109824b18c20a2c2c78c6921e630aa01ec58504da0c2c060821309d6132c2918501048215740f286e90de21bb437a86b30e8a1c4c79882af0d0e0e841ce83b3001200f400a83c1184e326c62d8c9d078607dc8eb84c30ed10f060f286f10e8a0e6c20b811103ca1bc43a283c107361acc5768ca7083e30da1e0cc1f1e4630ba1d0c3c107360e821e0c41708c21d7464f40698086050404e800315ce1a9c0e681c7036213ac109802903ca1bb438980c104da0abc34385850de21aac18584cb0cce197c2c8839d07b20ecc1258009007a0054291850100d22e041e087510e9e1cec3c4837b097236ac323835514bd2e0601481e50de21d14359839b082e11840888b81241a026c07f80831aa12e066898f231981164613684eb042600a40f286f10e8a1acc37486f50b222e046118aed17062d946f54c2d88c2101c22f4c2399a62d9467d4b8187760e6c20b84611a0e2bb475e459184da13ac109802903ca1bc43a286e90f3609041458c610b1e13ac6118590808702740a082470006030410984eb0d4e15740e681e50de21acc3a2804315ce0a2c5c0839b184e447c6314b81882e1184614911f18cd010e04e84eb0282084c2ae81e50dda1c4c37887450d561ba43cd80030d4e07340ca84cb048e0f6432f8b63018219ac573826d05160abc61191fb1702010c03487991ce1308e1dd839b082e11849038e1722f6341a5c1ce9d15da33ea5c0ce9d0f7a3842573c4cd09963fa40014ad7946a25f61518a068f8b27f418e894e8f330c748db47638876117a1d5c50f07551d765b28c5c8e971b543a8469d8646284232cc97d16c9164628186b11d6114ce340811d827e00167858604800702740a08003000a161432f891514120a8451b8383054202361938a36810b420c1754003899a132c2c3826d013a0504002821309d6159c33589151482129405480030a46140453083f3091e298c33b808500b2091412186bd146e0d7c0e0808d023a46243768f310abe152c2a483d50ebe19642f685eb143229440fac12d060d047602c80a9196e032c35b875b07aa0f5c2a58b651e6a157a046c2130ace023401781e50dd21bc437a87451bf62d941e283d70eb61d2a046cd031a2e173c5a2408594c219dc280852301521294136821309d6159c2ae81e50dd21bc437686f50e8a1c4c79882b106be07040428247061602342af84c30a9615241ea875d0ec61d7c3e0873b0cb2460c3e685ed0f8618ec0fa8df0811b15740f286f10e8a1ba437a8677015237ec5b283d70eba1f048c18b4519360324681408594c2148c0f581fb24162862001c09d0282001448a8a4101521334265858704da)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac20485db0b892b2605b82c915912e0e2958c6087b3000c2c285830b021bac234857d0a72010c335917d20ba01645c183d9196d2e0e0e284b70f0e1f0434286670cbe159c2958b83063a3a7478886070b8e18ec3238a548e23071425b87870f82199c32f85671cba286c388852b1706181c2e3863b22e5372e6e5889909d22b9c2958c6123070e5c1ca88810b5e21a2375c46912aa000c825846914721614516857d0b0614e4060826d0086084c2c0866b037e12d43c387750f822b9c518905d1cba1baa82ec1fb22fa04b48d0830920ba16ba8bec1fb0646093a8bac5c70b8945ce3238a1ca2c30b14181512d88ea28ca805d00b055a21c443a84e8a1fb1024095c451089a04ac1d94e5da26643f2564cd6d1cb91bae34282af14221bac38789f5188e1bd4564505d83be0e5c2e184e888d3197c021857d0b0a0c9c5b183f28247127c333856712ae2544475895b06c6048c2f681c3015212e483e87870f061dd43c886a9087a11a40a183f508ea25723cfc32520ba07ec3cf504fa16a27d48278c46a0a3205440b84e89133225c44c84e89b9721dc43c84e89b87222444684e890f721ec43e84e89a2b0b1418240438afa000c828919b1a2a15f451b857d12c23fac44a8f7907da15f44e9831900ce296c34490030226046450c9173008534562be905123360fb48288dcb0b0a44b4154852f00ce28d40df84b70f0e1d343e083c5078e0e748b08a3920a215f48cd8feb0006370c30389f51a2a36f420f9069145d44b68288dcb0afa274489689d4a2e716042c185850cd635c41d991bb0612004c1658268a25b27240de84b70f0e1f04333865f0ace35bc6e187571d3a181c31d912c8c9317cc09186670cd61dd438f8648a25b171c32389d6a24b06fc25a8cdd0f0d3ed60df80ff1f6a251a890c39d20ed43c6740822b1b29437608d90432146107481650958c2e054c2355051825e414283cc5eb0ee21efc304506b89f20792834c5af072e10247bc50519ede412e2be90509adf14ac6b7502b845237327f5c1dd03b646ea305d1eb0456182a324c43d1fd60fd415b85c48c1708546fb46078c161924303500b90021ff42744d9d9b3a2982767d17d046642da53ccecf14f1386e70d89d09f17245c1508a0a9bd737ac4894f758936264a686cd0d13a136e63408db899f733ec4c84f45921e0a744e64cf599ea275a79ac08f04cd3c3e08c917298db048c6364ecf94ee173c5384ec583d60922751d04b21b13a7618e8f8a98db0e7c2f98c6c9acb117c6b284609c3f04641908a1a9c37281c14d8a349c33046470b4c5f8456085462f4e178cf6400a70ac35513451d7e19089c480071d7c1f780029be314c41e34d65880e16ba65ac237043e08a46b2475f80060fac6f889131be223ac001857d0af61d7c29b8cb51be2242c34481c50ace243448280b1007a245c25c8461063a1e1c3c1869b0f821d6c19183d71b3e241a706c1bf171e173c327906a9c1327f418e8f8b06a20d544fd899302b60d2415b82c1184e27e26f8c75f196a3834001857d0a6e38246f88e118bba140a706c0030afa282c1508a389c13000c3af85370afa32d46f581c31bde15ec2b384b50f0e1e0c3c786cf0eea1d6c39d8e090542029c51683d700c62b9c1ce89f51462284483b803d08c138264fe89ff063a1f3457387dd06a2280c4fc89fb1bf70c8c6a84df9945a0a844ff4df580c631aa6f8ca0d054228ea6f7c94f054225526f5ca350542281a6d5d1250c09367e4fa83bd188d32d665a875e9b1b3ed4259475f800615f43af8d679ace3634485829b1209363647d8d67a25a0a9c14e89fc9aa30b047964d17825a0c223afc0030afa3424818857b0ace463c6a88d0b19f633d418f875f121a241405891d91ace06cc63589110cee40d48ba890f13ea0e7468b89068ebf0c7c001857d231e33d48188cfb0af60a7403089ff0ebe359e1f58d0c8ebf159c3af8a03015219dc0d9866b22ea0e748019035022628048fc84529aa3250c47d89d723b20fac2be89c3014e06ec2bd89cb2062264432f856713a219ec8ba839d2056354418583829aa3274481a91e1139a345e2d7842520ed345634090369a1b244c14e8a069a1723ac14e894e9a13275448b829d141533ee47b829d132533d648c829d1419338650c89f514c1337608c86cf0f8204fc11b8c4699b701844fa4cd794ba0c5c50b4cd380b2092a660c1bf0376240265bca5d14a61a148d24cb58cbe32ce1938382994f14ac86e4c9986421af2649c913054a281a021c31914b6010c08981190236286452890770cd647ea636d00b07ad2a6e1fb843c8eef0c741878a9a8ebf0e7c5738c6b0eee060c3af83d698d7046c5738f45027d31a61f68a5a98cb298c4d28c6386aa33120a0c1bf028131861888c4698b707ec191824887b30c2c1ec824898ab05042958a3895cf046c5734c5185823e0a61bcdb104523262617c2c11f0630ae0ce8308984f04648bb4c23856e45da5c1c52b038a05025c0c68121692b9e1cf87998bd610fa3aec119027512c634284b0899313242eb47578a5605023a8c0f90e9f0adc16f46eb946a25540df86ea8e970d5450e4711998a285a375c955146a284451c868521611aae7ba8cb484b714ac12d46a7841224542c8d1b3146d0f069098d8d146e0a6c504433b92aa253c1518960851f0c9c5b141f38bda) (ReplayFast.packedGroup 6 0x12e43c38b63138e0d4c2b94b63853a33744fc45739092271c426857295af219414e884e9593460443046f98aee199c1a4834b03be0b241338143803a3e72091c681093e0284002800312c223ac4a78815102e24ec37c857b0386029c7ce832512ae048c204904106ca159c335875b1fee050c1ce86a902261152396c65f1f5e197c396838293bf0b04182472d864e1cb249eca49143204647da472d861600146848cfb1a1a1a040dc86f90e5a251c07f90351f6a1e140c381190db205d40648321120d1cb67a28a008df3342c4a140a1800a028437c91ca8dd717ac870435b86b628b20eac3b30b5d0286050800503aa135c2c484dd1fd1102e0df8b8e856328141518a3283ab001437c91c305623974394840b000a0754375872d093646aa396c0050cfe04647da83d5127a07560df849f0bda04641b1867f000a199c2b384b5205a42c43c3878303aa1c7c3e090e10f2245dc70486050c1e184406f82a303e217344398b2c8e5327e41518a108df3197c7b380a086b70a8c4ff42b18562125c1ad46d182b60b041a442b181420fb400282b1235606cc8e1835b15ae1cb418e8875127a19ac002858907820c8c3b7849f0cfe000c33886670cde197c2b384b90f061c943948f2d06060c1437c8f89033a17ac27490e10aa20d34368472d800a1cb449ec4950dd51dbe0ed81df06051cb6002858907820c8c0d9867f014219ac25c87870f061b3c3928729060a044c0ca81a5027e016406b4729856e0b0486686d08e1f25c43034583a40204ea1adc35b0562160c00280a10e52001437c83d5238619fc0df84b920861e1c1fb87c121ba0c742428a328b0700141ad82b10df2470c05091ab0b06171c39485eb0e1d160e00282b10142160c394c3ed15ad1c4629586088b07001415883d52356470c1ad86f90bd624f42c1470f8a56277a37cca03054628c2375ca3b054628321adc00505620d6c205c40b15ad1b4650f82a313f51926866835302921ca2205c3ed01410f6628885388563028432f82b086b7028400280030ce2199c337865f0ace19ac34281bf06b60dcc8e183d5081646ac25c87830eb60f640fa8f2d03b63e241618649063a27f443a84e90afe28b47fb839d22d216ba324c1bf0d0a12e43c287a50f0e1f0432485830b8e1082324c6850b9e032c303864f0b1e18f22c1c65f0cce00142c182a30c8e28ea2c1c65f0cce191c50644698546264a210c52b0c0d102e002865f01420d6c1b983d50d0a000c33886670cde159c33580ff128e1e1c3c1876f0e4a1d6c1ec81f51e5a076c7c482b70582102c1518875143e13a4866857f147628b47fb839d0b5e191c1fa85c70841102e4fd8fa713f90f66002865f01420c8c1ad43d594020a8c5174373864a2d8a1adc58907820ac61908b628143028400285892382487410440a1800a0dcc32f8589238208248ea8c93014247441928382814306fc33f84b90f0e1f042c491c104120c5c2f689f500b242c40f58327209a1822045c2a513f5010e2308f1c800b000c13680430426028400280c105661c3c37a857d18d215f44b0857d14c21a0444888951ef206fc0458a510c92286418b82b0811706fc2be8a610d0216142c0858304da19ac1ad8a1902320c5c2f69003011642d21adc53920b90bbe0e282ee811744f487a40058afa02840018043000a022c4b042ef8d120c44158c4b908161e1a045c57d14c215f41588a5b122a16145208891112a3de404582ef14a20cce0dd8df485df16142c1866b08ae43f2158c57d122a06ec44888951ef219ac5308681096a1e1c1588a5108d2286418b840a856316142be8a41122a02a42b381bb14c212d43c1875b07ae0e74448906907b100162be80a1122a001452440e3934a0d5453140cb8cee173c30240058afa02844b0857d01420014530408b86160c7435e8a36800b06ec2c2857d0142290405484a50006224444a8f791126223c021821304da159c3358063000a192450c8363062e17b408c87dd0d961b4438e875b0d523bc417882ef07ae0f5404580cb16ca011c07186fd0df61be4352872d0e26025c158868323ea1e44199835a8c9315f444888951ef219ac23440058cee173c2348a19062e17b400287dc8c6703fc25985f19f6604e21ecc06319c10cbe1878a1c828f355c2c78d5481430f641f686eb1b421bac2f8867f0a56161491184a50006160c2c0900b0086159c33584691cba051c3888363023217b46538c470f8e1efc3e486d30e3a1e4439d87dd22ee242c48882b7037a32dc1bd8d73065e18cc3248909014223dc0ad8f828e2341e457346eb87b2487402146498bda046418e81bd0d0e0dbc333865f01fe457c36786d30e6a1f1c1bd860506aa171c32380a088d30c8c375440b8f8219242e390a287b3010c001846907b228d44af8a5d0a5615f42c185390d0e16142c0866b037a0c74205905d22fa293c20ac0591e21102e18e81bd0d0e285c20a8119170607ac3e386d319a604fa0a1c6670286052c4ae840b08e91bae0fd916087b31a14021857d0b02160c2c280030cd61bac0e284b70f0e1d343e083d90e222e0c4b147118a7225448be905d12ae258c02c895b0a563f0a1ecc4690dd6071425b87870f821dd48258feb016e1a142c085830b0a000c6e583d91cba1c446628119200601645c18a43159235b47f889a714a63ed45258cb78cce)) (q (ReplayFast.packedGroup 6 0x35a66b489a4953312dc2958f3292eb14ac2cc48c5a2a62a6418e89748aef15dc4624e078516091a6fcc14b22b137d672f8e49077238fa6f3cceb1cbe360470184f321e52d2e343837e8aef2d2c18e857685db17b417645978d0e165a694c43305c125364a68d28896312c46e5cfbd0b2936ee7168e5f0c02398a6d5c0eb0221367e34290069aab35544d14d739f923f626b4c34f144d35561a78a249a1b10cc2304d09927a06f40db89408e57438c39590169533454c54c48c5918a20a267dc3bb19fd33d62e78f6299c3011c0fc4cdf8cee12e266ec0630a5617ac08d91c4996f17b418b89810a46046418b91f52002437a632c4bb1db1308e1528a7e97c3448c5f08aa291f306f40d988f897c30a845404935925224d4151891c971f1a042f590f4924f03dc209487b858221ec1a449258bda0c444c048f581f20b821d5c047075523b647a88ed063a0c5c49248f5925e23d4187892696ef070c88c4b638d0636ea543c6830cfe24b249cc3bb1d85248649c8921155a0a84543492192423e1249cc939124224ba5a7ccd504de337a5a5c5770622206a59ac02f20d52316462830f11792b260ad8b4a9553058c8fb4a9188c21a6a1e2d00f078914ce0df8532949f00dc0198d4693bf1a0c1bd49b38d021a0c55449818d062cd24bbce830b1e3a024b8c977062226023bbc777152124f60e281b9037e24fa458c50107b122360ca8d688cdf25fc0d989b28b0f19c4333866f0cbe45e41ec84cd0b0d222e6f3826f1c0d221e2a882669103035c05b83c090f7067418248318036044236bc3170dad121e18e8486903f0c740f8473d80260eca396c11306111be60a587de82870c9c0a146d78cee06cc07f85db8b9e048a2c8c2c92239160e18b81428aef207c18b88b08ae707740ed81df210d12665a789a4881f0e7c25c907b1fed028603c8c46800b08a462e400380060fac05080051ede103a243c11b0bd606f434183550f9a3fec39a87750f822f820b7c1b302de0dea207c59105b70fb448a41f181fe06f41aa87cd02df1cd439c86cf0dba160a091c1190bda36aa001c0a10246000c1f789608007048c050800307de2982001c1230142000c1f78a5a800707c424d8002824b0e5c1ca85af1101000e0f8816f00060b6c72e840f092a1a04333865f159215e42bb887b024a04647da8831105e3e72207c6810142269424a893c85b7028400280030cd61b5c16d8487092a199c32f840f159215e42bb887b1f3a20c47d3886c890f0c7433580050d0202841e089a50646121c24a8a48890f3e9c7da8a270226277a16dca3710ea3e742ec82878cce197c32341f182de028400280030ace19ac16d8a5b146a22244468e1b14be15ec341831d037a3e7451f84a503e2121c512835106f61cc487085ed0bd6285c5278323025a34520f8c4a50b4628d40de831d0d060d7c52f8a07110e222c2b389a306aa0dec39a87390e621c7c3e08f5d050e285c08c85ed21be45dc5bb90e10f2207c40a28611165a173430242878162199c2b3866b06460b1468a8303022606740f58b77050e0524129834d14490b6e0b780a100060b6c24c831d226615cc51b449985b605bc09180a10932071c086909107de176a36bc8610ede0c8c8bf45db946e298c51385c586a23a7224cc16f024602841f784988ae71a040df86670cd621c443a8f9d058a176c25c8cb70b8a1e1c51883f50eea430a24ccc65146d121e0ad86f885b702840b782db07de048a207c5770cce0b0437c834702c6099a16dc1bf0cce197c51b8a6314920c746318e0d171e26948c685ed0da22862165d1fd0dad05be39e8122824b21a44338f9c8247028400280030246359c6f582ef15ae0b2c16d891512160c740928907028706fc25a89710ae50496482857b121a02c418e87fd10023e741b2866b198a05bc47b81432272345416285d9090e04b409291710932103a0b7c31d02de044c68a42db800a048c1778ad7059637ac0df8d67096a1e1c3e082db1cba1cb42b982a114210b6e0028ad71bd606fc05085910af637e425a87830d02159c83e80a9093e000c333866b0ede0b6c18e89fd10ea0d947ce8d150226067409686a91462410c1fa846722590b6e335876f000a2b5c6f581bf0142164425a87870e3e1a04001866716c60a844328e09141a3e7468a82c50bb2044c16d80f920592d8e335876f037e12d43c387c10cce21d47ce8d15058a04b4518904322a20fd48ba4ad79bde23aa177cf8b14710b2e1858005024637ac6b380a100060b2c48a88010ffa242c7ce8323120e17b456b890f023206fc25a82ef0f0e244438f8c23196d05be34081bf093e12d4662902d0f0605bc3544ad7837e199c32f8b8f12322b262ec8646859700140918deb0d0206fc18580a10ace16442bd8df9015212d43c387830f821d6c1eb82cb0e5a0a846cf8a108e5b06fc25a87870d9e1f744fc42cb800a0c8c6b341438aee199c0ad908f0692077413382cb0285048e002865f024632cc6844123800a197c0918cb31a19048e32f8123070515ce340904e8247197c7d7872d000a048c1938cfb037e0c2c340849f000a000c8e0857b064233742b98905120e24244868b6306ca04640a480b10dad15ce00180052382337405086670cbe2b2456b85731f3a33d42ed864699bb197c37c8ca783260e1a5b1c8fb19ba241a2b9c681037e) (ReplayFast.packedGroup 6 0xe0a6e5c05720ed192e6e58fba8307060c32587a6a26b0c840fa4ddb842e08646374c5798ae376a87fc2a50ade3cf24b9c67712e534e661f8d3892e707b44b94fbf8a5a08f215ec0e505793e2e27981e29db706f47df4d2189b6134c29c4bd5927a43fa5e9c4f709e213ec76d453b89b6134c29d4bbb89aa133429c429983ba0a625dcd077041a07d25d7d03d02fd2e967ce85a0972b00b40b9809e970f13e42828b3496a334843784ad1972a2d445d78ad1170e2ee41f78b9516a22ebc568836b05460e8e1d18a1895a30bcc1b4836b06da0d9c4fe8a11226a0b941328263174a13745684b8786d62eea5a8c369172a2f545c38bb917a60a6c1518b5097a72ee45ca8bd505e606ac0cc836b06da0d9c50881ed13923e2c2c7820917a6091406b4f8b86ce2f545c382f317720dac50881ed06d22d461b682650a8a1c8c5a84bb986d20db41b389fd13f62ee47bac351069e3dd45064b87972a2e1c89a8bb906da0da44fd836713fa19a43318351065a28347c58ba4a26b0bcc1378b86927b0dbc49e4ed19aae3acc20d8ed0a1eb06f40e088f283031a04298831503da311c87a87bf030244d20b2c4ab095a05928d7c6f302e1439627e90e51ff5131e26381e4a3571a4c2d051a383723d8a3bec19507111dce3be8772a33b06e475f41658a2a0eba0b0c16502c1464e0b386290691463e604841b17ad463626984e50bc5460628085e2a2ef05ec088416182c2008a786c3171e1945d60cf84749feb059c7fa407983e601e461346218c4218942745173801e007c0884831801620c2813c039204d41262208be28ab7152c1e58efb0ab5405600a811084bb1294250825c8ea710b47ca43fd8942128c2d283fc87ff1d4c04f43cd8942128c20c85a50f861a8c1fe43cb894a12842a583ca84bb020c1e6414d8942128c07083fe81131e6c044825d029a1a6215ec5b105793e6e347838286b313fc1ac443f896e412421f454f86aa3e6a165c1d70a9d036e06e80db01be0b2a7b2c1bb00c2405202bc0571ec932e665c8210a2e333fc68383b91a1d3d9629083b29a633d94795460b8c1634c289ec57d1e0e44f4149516989aa133429f50e789fa439a8b0c1bb00c23c428aac0130176454e1078f068b7716fc2dd8672a27b02ec13451398a2e083a896c5b50b6619ca891c2411f3d4476083810b1f593dfe0588f7e976b0d546fc4bb3976a2ecc0d747118bd61c42883c37f031a1cd43678f529faf07047eb50fd8bd6182286ecaed1e260f3a7ebcfd7019d42161568b4a9f7f046c2f5868306fe1cd436787750f82457c861841d0c091e6608d87989eaf3efc7ab4f5383764212301c67f21921e1c3c487c10f5a180c5f0c6530b31277618e8f5280ab112c02a83b48f0313ec3c085a70f71240e63c8e5f077e38fa47ec8fd13ba240c15089e8926b2f8449a50a3a2f214e24ecd0a30a8124e675a8939196123f64ec82ad054623f24ecc9d9054a23fa85ad0db00463eb402682968533076c14c50b183820df2385c56f050a1c2c4bac67f12e9428e12385170a71424e26b85389e9f3d3c71f509185c20b5c2dc82cc959b2e545668b9e9cb33964720841b1a593f061548fc0a11f199c843c65b0b412a6633f8a98a0fb14d429b8618a0f708a459a504d8a9643e27e7c68503723f3a557c6850cf62aba2a8c5512099374e27f8dd291f306ec47c49b38cfe26ca7fbc68f196534562fb8d14984f0c5c61346238aea3fda2c8c6230b2107d62fe81f4841b1484106507980fa4552596c1d916591a8608c86a09c4f38bc7138e249c37386c25b4d71806a2eda28dc51b1ae1389e1dc8e2693130c6418d8988a0d337b410b8dae8be306fc2f8505d801a005403a4fc5803201d271ecb451d61378e02785189a63360472f821b1bc10dde09f8fc506ed253671e894d1a61263618d898c8f7b02dc06b47099c5a3a0411b8c868a9f153c38487bc844308846f1504f85823e82826c51b235d0c26168830882df03fc0b7504b9392250c18e89d4a08327144e8894313ea27527ecc1191b1b06e407f8d8c9aab355451a45978b2e3f6280bc067027d403e4e48cc513a13b1e1df83bb1d8d2f960de8be49f93177c23045979f92165a805cd69146d35064ce834f144532d64e4913713a1317e0e58384844332d462f82209a7334cc6a084191a71315e1168c569b570b846d582d8a0030b8417a82de9ba713dc2788dd29d6f13cc27c84ff1d6d39fe733841f1a5d32ae2148b16987f30fc20f841b1cfd30fe73b841d1cdd30e66558c351872106461f4caba002107c20d8caaa003327420e8c949e9f398c20f8d2a9bc7378c63d90011885378e6f18f4f1ab5378e11882191bc5401e63d822f188538f6698841d083e38f2800c2310436315a7fdc5a50bad3fc663c8de104323602725ce4918f20ef472f4e399c822d146c14c759c7231ec63a83b918e538e672583bd077e38e27f4cc791b0208c472f4f859f0a000c3168fe89fd731e471f83bb1c913fa67308ceb1ca238fc2a584f71fbe3602145c28b110d38062a58e009f7b3b6420c8ed09f170b443234f8587da249e24a84608b87170c4934f458102441a799c4f71d753b967128e27077631ba761d0931c853426220845a8cdf34243374e1b8d0a3cca704c6871dca3f6a49ece5d2362258a091c317024519be49e866e930306f418e85eb1301))) (q (q (ReplayFast.packedGroup 6 0x37cc10f8ebd0d56214e8b7811f8b12047c760476d85820c0c18086650ed921460158037189d213e1ca8fea800b47cc10a8004905b13fc0f248218a1e338240bc3970e87354c75a8d5908363b4a333c6650c8d139e2d788d688cf22fc2d788d882bb12cc3c387c1095e006426884d900220e541cb853911ca057403a86ab08be16bc233881310b62174428852b03e5119e008801900ea04947d5822082bb40fc43a414386c60d9444f4125824a04bc43a412590ea049427382e31002199c0a183eb2062211c42081c30cf612e43c386cf23fe20b4787881082870b8c333880123ee1d0c0ae883d108e210c33c814310fa20b20a1c3270d7a21040a1884482bb200408c81bb06c60b8c8fb801909b20e541cb8f6f1ef63ebc472830b064e197432d865f041e057484f829708aa028c42c849f09721e0c3c4875b0d523bc4233885b19b6238a233c81710a6215442b885d1fca119c82148178376205a3a1c80123ee20444108827105215b47b78f7b104a0c9c40982ab10d1199e3a18fb90cce20423a1c68f003213641c38ff7032e454a333c80123ee1a3c1c38ff70ccd139e09288751002213c3a1868f09ce1e7c8fb832123d6199c1c44743872a0e5c3a185af0f3e0c848f588791086216c46a8f1f00c2046c47186bd0cea0c7c80188dc90f347dc43c889d1196214c7b288ce913b21e443e8f7b105921f60dd886c90f319d433c8f1f108d21b615580a90ada40e2333c1bb0392073c41e882d1082210c05480610d0a199c25c4743837647dc41c88b3117e072445e86771ef60c9c42880610e8640bc45d4743815215b4155852d0e85213e427881a90d314b479e484f824a2044856887485f30be410744e79f7220e2092c87509ce049240bc0612299199e1558f50824b20040da91f709c6134426f84d910f2227425280a9024a1e7c434921d1b86438c3c786672372205a333c397029605244428ff510d9049640091f710f202a444e81b509c6134426f84d9109e418c0928667109e47dc43c80a9036a438c3c48ef11fc50496400884f23ee21e405484a5036a138c26884df09b20324155889507d6370c33d90e30f0e1e3c3678f9320a2312c113903510fa11f4442814b237221a48d2812498970e54625839f1e1e460a831c84f23ee21e4054889d036a138c26884df09b2418c155889507d6370c33d920f00c2205a831d1f710f202a444e81b509c6134426f84d9211a199e6e183eb112a15b433c903889cf21d4400848f09ce47dc7fb84d909be13442718dc3112a06d442782ab09c6134426f84d910f22254828884f0152418c7dd44e7a3623fdc34783870afa0db40cb819b0cce3c1c33982f909cd480e1ca83970232046c45c88d38b5e234a403c7970bda17ac40285af100d45860c98388a15b072485648e591ca237c34288e291cb19fc34088dc90b3216446f88dd104a234c296916091a3239446888e71056337446c438583920e1254bc1c9152d050e18b8142a40320e42d7883e9ecb14b47b24667803a137c333861f04d20a528ffc693196547f680e90e2994f1a3c6538f82a3f30b0416c50d986a643628fbc585072a02fc1ee4ef9817e3be28f7cee11f5d42be0df8cdf215e309a8f5c32123613b668258ed8a3c3030403b51d993320a9c47b51d787c2015a67ac35119e94746027901f0a3341bc28c82969c7b38f46e6501f87c6015a4e5cd9707e32d1473943e987d2015c1f1807687d30fa4027906f0a320a5c05b807687d301dc106863707e2272c00183e900b20e748d589d313aa250c0df91ce9397000c1f883e9041a01641ce86372356272c8f1829f0d0a06fc8978a0a93970e7453089610d0206fc897463787de415a1f8c059073a0fc41f183ed140e297451f8531203d0fc631b89d100b20e741f889d313aa270c4e5852b203f407c31141818bda06028e7c6850a560f12897c53107890fa62a083e90c5d415e82b83c0a21b046418b90a49fdb3fb41c3509f832a069484f5057a336000c2324ed993a227244c88c6313ad3ade0cb865f0529374e6d78dc90836347a276ceb71ba636cc2768db086eb28e41ba8a6093631a3c4d8492d9aae107c76c491f9ee200c482b47d18fa224b448f4fed832e0a5a496c29d053624b248fc91f054e29d215fc5a7057d08d611a82271b99119605b8296887b17cc7f6843d073a11941ee85670f21408681084b6a13b12dc3c3874d21393d5e29786851ead40ee0e184b49fbf1a2c7d84fdb8006168268bd1cf00ca018c4a14c158bfa345a607c4d7099f133c29c420b841e082c0288294980300e4026824300e92fce0fd8296977f04648978c26974f0d3c7ed4b5d82920d4c0bc4b3b861e40ea58dc26f22f50ae65688c0f23a2305415c8ba7221a0b4c5ae8c011676106c5a242b9857200dc5ae42b9977e2fcc8e88c1509ee475c58d8b5d0106152c7cb8fdf0dd21bc478086b307a2027c2318353085e0ae460051d7977e2fcc59d84f71636020c0b9809f0d661bc47958b5ca3ab0fb403851d1977e2d7401b863b03d21bb47988f0517e517d625585f4a39b135c267853e931f1ddc4c751cb89fe46128e2c67f0e6a1cdc3e087ad17c32f8430451b986c604643704ad385e62b4c10f8b488c7b17342ac863c8edb06741a444238972108c3b6878483df19f40a581eea36f029c06651b38446089430451b18d26) (ReplayFast.packedGroup 6 0x14c440940dd8fca19ec0dc84b90f0a1e940b5838b01c205cc08184e30c82246c36186c50b92152c3b286e70d323cc420085e902420ea421f8f3a815f19ec0dc84b90f0a1b640a5816b1fa205d41aa812510ea2064393908b0d26209a01fc03f092e204201fc03f092e211201fc03f0d9e01063c391e6807f0f241ca8397007e16bc0208497095e20fc08d90a500b2117c08f404187920c2c18e831f024a21d47bd8041217a1fda020c8370dca0c2c3f3867b093e0e2c8d888430ade3eec2f7878321c220ea01fc03f06160c5c2bb8f7b107100fe0df867b09721e1c3e0803f221a02ba01fc1bf0cf6127c1c5871f007e017405781190bda309c0f982eb027618140ec80df09de08942858041004e3c8436186f50e2e1b9c25c9165029e1e0c2b890e0815f125c41c405d8b521724302403f8e3e06fc1ca8397007e04ec08c8839021a35141dd8d4c807f06fc33d849f082e0e2c01384b90f061e3c01f80dd020a1b0c38b80af08ce054c0a8814f0fd6017434c414f8bda309c15f8604815f0e2c1cb8ff5090220ec3f38839029e02bc175403f8ef6009c20b83971ed2119c7fa848110761b9441c90e10c12309c8dc82eb04fe141c06f803f044a07dc08286c90df9119e1ca8397116e07cc1de83bf1d3d0f261e4882b037e239c34084b90f0e1f0438f86cf0a1e105c1ca839708ce03e407d8f99105a10ec2d788bf062e309c88681f30a52205c2d383bd077e175c74f914f0f6920b6257845e88cf06fc34084b90f0e1b3c233813b02720c2c02c8d29023d119e1ca83970236046423348178d020e541cb860522a217b423347bb872a0e5c44f85af11451c9e33d88111032251c0dc817319663d9c3c488130fea3bc414e91b68dcb0e541cb85eb0bda4802287c4310039138e8d18f63037e204226fc35f06ca049445244d9873e188a268c68705461662263c56d0ade100e46691f711490ffe24688448793125c24a8846874b06dc0a5817684af184c33e863e843b1af443a41f98e4e4332039c073044e08746b140739b02085c6f0404789fe095a010cf29079d007600e8021008e33c408f8395048a45c2023c11f00223f12010c01d0042047c00c84d109b200441ca80471b2a07e41228072808f0084018801d023e0064008807100ea0e940608213048a20b45a88e7a803b008408f801900220e5403880750182084c023801d1b6e00dc41686f10d662bb4683401d803a0f24023c0190022047c038830b1ca2213c749401d823e00640088075074a090c1098021003a137c6758ccb19aa13fc01b80470a1e131c1368267169d0f2608f8011003201d41d28243042601c40608021072e00c4041809b0d5a1ad435986f50e8e1bc44168dc91ac6215c56d8821230a347c172841910b10e9608f8011003201d41098071018200841ca81f909fe00dc0f286f10d660f241dc83a51d950f26010839503f200dc0608ebd074b2bb48b8407380e60fbc29e41f99b6e0ee46e64155894612842024021804200447548daf02aa105c1d28cff005e020c0fc8f2b0de21acc1ff43a59d66055440b8daf149e105c75484e309a213e42a58f2b0dda3cc459b41559b5e05540fcc4f91d6505561cb8eaf0dca03942d88daf03a63aa41ca8ea1071607e45278f2b0dd21d940aa8401074a0e9c1e486e683f3100c75a83971d5e1b9407285b11b5e074c75483951d42047c1c587bb1ce207e46008eb10a1208bc0f186e90dce152c75941f99b5e37b4834904503f1100e1cb8eaf0dca03946d78ea9072a3a8408f838b09fa100c6a387bb1ce221440f1822f20d230047584851872e3abc2d8811f0dd21bbc38b87b7057a2b7c1728eb1180237b23ddcea9072a3a8408f838b180e37b40238cff03a61eea372c38b072a3a8475483971d5e36bc73588691d6a100c3728d468f7700bc04190248dcb0e5c75785a509fa0b3c73886e50baa1eec379885d03c51b963008eb110a245ba201c5a509fa074c019878d01c21ba437987650802100c1d283a70dca0f261e4869890d30b447458e71023e0064008886900e121464288e3e83f3011c28781f905ca0b4c735487989fe2baa434ce3f109f42f4427485d844e38fa42dd01b0bdd21666c482d31ba1215e27b8dce90ab00bc2a58b87055a2bb2428c30b10a23a2a08fc8550426047c64b8ea909a2136442b85390b1236bc0148eb30a9613e428281e490af0e543554855872a134426c853f0d55214e33d8ebe90a346c4427c37110e9047e08f8395109e47244288853000a21541dd8c5d10421bd4374835890ab214c1ca88552391214e1ca86ab09a2448c1ca91c909fe2144355884f09a213644298ca5190e089c0f286ed1e6214e42c48f3b2411214e1ca91c90d56214c427411f872a1aac42791c9023e214e1dd822910a63af208fc395239213fc428811f05c61aac427801909b2320442b820f042209040928c8706e2323a42bc397195203946528395193e074c427838b000a31740f280470dd21a640418c28823f0e548e4811f07760e5c42b82d1059e30e45a24857806e13fc1cb811f077632a44278c87044e0794378874510ae0b4c5678cb090af00dc27f884f023e0eec643822703ca1bc43a28397195230ec7c3839a823f0b8c1ca86ab109e006426884d9193e3af48e48229023e215429e8241042239e409283711d1d21564278395193e)) (q (ReplayFast.packedGroup 6 0x86600b887082b3005c438812b10960a6c0ac801709ca134c27081db09b6226c43583030cfa37745c98d77042e0de439c8731043206f48284303887e21c210cc12b06ca077c0ed81dd1bba37f471081ed04f609e419a886721c206440f7c5e50e59056644d81df03ba0d140ad8159105d059e01890f682b3005c0ac835510e10566095830302b207b4425415983b6357c0ef81dd1bb20d140ad83470c1a059c1958017025645fc438884b110620bc18681b703de0e2c5e5802f09fa34c47bb401783be077400b815904320e1422a889b0cf212041a3860d08cd12061c28017113619e422a821902b221ac30a84678256212c0f6856f06ca076c29d8897102a14b42f682eb16fe41ca22ac45506070c0c433445590ce04ac1c2856f04320d940ef81db182a212c44d881510d621fc33c86150946225c2f587950f8214b418f90fc870b005c0ac88908607077c0ed81dd068e0d143328c2a843340fc00bc3030432005c0ed800f15950c0e19382188533077c0ed83250605086610c829900ca212a14cc3850ff108667b78889113619ec095918b02561ff40538ffc80df005c0ed800f1aee3774037821918e104ae43081db03ba46ec4308299025611541f942e783be076c08982e710ce0c8c18042e9866e0b9c1748f0888ab076c0ee8944887f0d44435443d837a0c64142440f905e0d3c435438580ca019c3f94299817e161414c412b90c2436c0ed906f03ba0a44051866b0ae612242b384bb09ca007c26d8479082604ac433887718da21fa181c303060219743be434d8bbe0e148b9416782ce0d32205c6831fad100e1908f1e87ff199432e916106910fee1cf875b0ee20f5c3298da282eb05d486543f98d02311a1e4c5ed02321b3c38f87c10276309c30280f921810ea628b82431f190e5e2209058872b43f48a58798871719f46058378869b077c0ee862906990d7e3e888fc86af04b42fe91fb20ed0b8e09b8c78850b1a1c7a5427f84fe322c1de8e8c84ff0eec1dc8c90844b090c29e416f8ade05ba10ecddb18ad05e64108357008d05d6779877e82df07ac142414f8bda053a0aec5ed062218120a8c52b1ce5053e18b840a823f18540e28cf4812f19fc04b401d82320c5c83287dc80330c740de908480231a0c18e816e800f0074008800708c1004600c80110976475408f41439f0a1192098c531062a2dda092c1bf20590486340894681bb3ecc25a4007892a001a061c11b22bd02d605b8bf2815b15d42074087855640e201fc6931e3d001e0038087007e125c420408787da00fc00c801100e2047c22b80ad091a20443fb883f010e0f7c41e40ad807e0ffa04bc52b1e19021e03181bb18d60c2c18e821c807f001c01f88e107da203c1f583df003a115c468403f800e122441288df007e202404b88a507c623340588575010d025e01f88090366480c3f7838b23ee04944668355063a02bc39a87390d9e1b74397915f01f603f41f788dd098e021c0c480ad0d5a025c7758aed02f100fe901803f010e131c46e83e1119a15d4452812506aa0c7403191f4815f0c748684087810e025e23e88da810f19dc0d9920309be0e541cb84a10c26052c0c891ed0f2e22e42f588d2807f02a40538402800f02bc1e4803f0a1e001c23e888480bb0d4c7d240078cf606e425c878f0e761e143d287830ef60e2c309814b1dd6025c07d80fd000e21d41af835518c6408c75f8641063a1fc405a9079018a4372003c36f024a025c07c80fd01f6184c33d81b909721e0c3bd814b08d63bac3c38775093e105c1c580c301ba04840a1805d0146063404380a7015202943f4889f1142001c857843d0ed643a2090c32105c101760dc867b09721e3c24f91b901fa03ec3c387c1082e0e2c0a187eb0fbe046c08b813302620174200876b23ba020c00340dd8cf606e425c878b093e0dbc09288010242056444a40c386de04944568365016a02c405388cf07c6203205ac1b909721e3c24f8395072e1f7c8dc811b09ce22f204bc14b0cf606e425c87850db21e3c24f838b176a37e4092887506a6025c3f888ad1186037440680a710b646e447191eb1179025e33d81b909721e1436c8df906a62ed443a81250c261e1c367814f012e02d408c8317027502d60dc84b907161fac44f88af10b622ec8d8830b0169025e33d814b037212e43c286d9176a04946fc861310ea053c0ba80970f061dec775808306a611ac3d287870eea1b3c1c58395072e0b8c2d791eb02a2046c3cc83f907f604e402d80c901861f7c1b286570fd222ac79e8d9f0d4a18f4284854b0dc505461c587ed1182235442d87ba829f19ec25c87870d9e053c06e880b236247ac185875d1009053e33d84b90f16127c1ca839701ba200c1b2856f100d048643283650ade1e5c2f585ed230503760e5867b09721e1c3678395072e3d9c32e838106160c8409d90470226046422a88b4815f0f2401f867b037212e43c286d90f061dec3c5849f082e20a423e88230c26052c77580af08d61fd406e8bb5024a21d440c81cb02b20d94413856f07021e5c19085ed1035037641481b901ba0d5443a815902b9037633d81b91d7e00b404180dc815f19ec0dc84b90f0a1b643c1877b0c26052c775846b015e025c04a80dd176a37e40928875103204841a9881c82431f943c387c10716216c41391b123d60c2c193881b188e) (ReplayFast.packedGroup 6 0xefc646476ba36214e2075c0eb00451cb678a90d68e4f07d422f471b8eee25c44c74513860e144c29c4717848a1a82184c53f0652144c184471184261a82372c4fd230d1b8e0178aec8d8b152c5c341ed8bda07b210ace2d1b2a08546f446a18d4201da361c54b072213d42d28f411e751a861f785408caf020c32b467382c2024a2b0cc6314b9057e0b1815f004507b60f683150ac119862f2865d20224462320d1e71eaa2772312d10d077a07ca2d6c1bf00ce42721ffc68103860194897433d8c4a45d41ee42bd85820ffa022c617037212d43c1877b0f5e0e440a5846b0f0a1b6439287870e3e0d84340915b22b20cfc19e85ad010603f407d81d921d21f7c3b580450e360bac15e425f84be058c80c82948c671694287461b8d0207cc785910c8c3302440cd45bd8c2a0d4c8d145bb9cca390c1df83b918fa378c72645b599da33941df83b9184a378c67345b38bc6165c2d985b50b3a167c0d14597a126178a272c4f903c503b607684e4895b03b485144ab81da16ea254c0ed2259129e0768cb8881b03b48bc43f781da2dd210bc0ed0b7903d607680f4835f03b478d41ad81da186a0d4c0ed1f11039e07680e6834703b4339419b81da06ba0bcc30b21763b3c803412381fe048a076d01301d9059682a8f2281db129c10b8c1701da129c25684ab02ca2fa45f39145181a068c0d681a9033605e45d98245042e305c27d8b1f00622fdc04191850e8e1ad48f0809a82f3085c60b84a7163e00c425684ab02ca2fa45f39145181a05e42a091cd0b12304c1fb8bb717ed0fde25384ab0952105c20c840d180905e62538b1f02ca12ac254821304862d845be804702f21bc4172874517562fac60284192395085e25684ab02ca2fa45f39145181a06b40d4819b0346085c59f82d517660fdc1218b6116fa0b4c30c817887ef068c0d681a90336085c59f82d517662d8431986610336085c59f84ad095605945f48be705aa0e240d181ad03522ecc5e1843717de30141fb839f0b2e279210bcbef180a129c58f841b01c22d8427f8b13178505e6253821702f118ce1138b9c894f2d54586863317be129c25684fd0c820fcc2c48bcf17b23e5c34ecf471e751906586802f0c662f7c27e8641018244147954699a20a3c9a32bcf97005e44121fbc4ab095212b44f889ed07ee27ba319c4a7095618cc8a3464181062f3a0b2d01302c903b620c841f180a03b459f416595c6059460683bf17a118661728baa82cb059430c8be68c6710c45e8462984822d5a310c3ef00ed186657183bb17a1183628091228c0b00bc87345ef89fa417a2ebc1e30dde1bb43db8f310bae13143b445a989e200d41cd459786e22e722bbc009202915ce15185968ae306f465b453d8cf640121ffc32107fe21ec182865b0ef914ee0de86830d3914a612480768a1f038420d84008a131ab487b40cd83860332283c685128d13a60a58f69232a4342273c1c31eb1137e064802916a241ea0b4c4df068605a2188c68302b20c442f690c489cb0d6430d853889c706ec0318eed12e9089628b822489c31a040df8067225d001e003907089bf001c31044db800e2e920b0c00702c1134e0038bae89a3001c85a44c7800e40f2240c00720f9119e003911c88ab001c7fc443f800e2aa20abc00702ad02ce00380b2881f001c7bc4409800e3e721c5c0070fc50e16003861886f3001c7774127800e049a1bbc0071dcd008e003802286b3001c274434d8a5643521a3c5a721cd0d1606f85a716590cde0de837684f706e413d43358372214a13ac68104e9095e1aa8256866315bc26841318bda04c2195c2151bb50c3633f8710860706fc7ab42e9806e0d620eac40903a90b9e8b18ad2838b071487a429b8382421214cc689155d09f6003826d02563eb213dc67b1d4509e60d9863284eb0c5c89241d983b21a82111c02f1e8908663418b8283ab135c0ea41418ada05020f7c1b319bd076e18b87dc83230c3c86f41598d06318200fc21d1ab635d41118c42802f005c24d801e80df479c18b83c90f0d007e00f848f002d007e00f81df03ba005c7d0812b03b60864435882f111205240dc81ef0536377419b827b04f20564433819110e23dac14c806f10950566095827904f6127c1b281ed05d2212c344815883df127c41781b903be077400b8fa110d605240958365081e0cb41988871102a225c34081ef06160c8443385ed07922efc13e879483df005c0ef82d9069a0b5a0c8c49f02560d940ef81db0d123f4c39c8731032207bc3c8421983be077400b8fa1111208643fe8f6b10e2103c27284d309c2136c40a8e9d1131086600b812b01820a848c581599fee21c200fc017025605647b5801f1fee462a00fc82f002e007c0ee800f1bfa33640b98d23092a04420acc21903be077400b8fa1025621c48bf81588433222410c849f03be077400b8fa102560d940ed8871105e103c0e28689029237647028dfd04ea0b9c0c8873906f60b944338c1508be383a10cc1df03ba005c7d0886a82b3103c6fe4017802e077c0ee8219113605641818355068a056c41741598656226c10c815909ca134c27084db20a20c8c4338897061619f40de830d0f990cae40a889b0432077c44b831d06560b5c16c8355231a0434417432b8256076c0ee888b1c450c361e48734853704ac0ef81db03ba3814710826f1bc9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc1aa899c82cb0594795419d833a21d20b0c16108e90fa61b580ef20fd0ec633587de8687115432e8382862737541898a1a81e7478c4b040ef81de03ca111d19b1e0e359a0c0c22303010be62c78eb285ef1a3c30e429380063f541e04165806e0592111c531112a2ab20c0c89513d105a622985f4807b00f40c08168840f00dc44b4169901e01dc01e8169040e1884111854107da118420b88130b1e272a111c621007a081c1f4816900ee0fb423084170a8229844e987bb0a620fc2103c169007a01dc10387d307c60fb422f81f5025a17f402b91fa840f01dc06086210a8220420b4c03d02d2060685e807682d3188401e8541101e22220b2c02f006632fa05cc82b12a901d60278f42807b01dc1f6807500ee18841858059007a0c840978f6b108500f603a800320ba426403b86210a82005c19483c120ae0dac1028fd505f2301c17b82072002214c01e80b902ca196c1c285e282cb000c1498645034502e626685dd04d20d0c149403d802e00f42ef849702d20a4a03ac07701aa0c2c310805900ea0c847b7812f1ed60e1c82088450cea20fc0c089510606286203ac07701824264310854106520fb4451807504c6220c16086b11a1a227203ac62100ee0fb419480c10a8201d46fa845f08c216bc20b90a708521a6203ac0770c420fb41f185410652228c060804f041a0ec403a8c15044600e41688165017221fa451c0d307c61df426b8df4914338dc67581731a55227e25d84d6913b01dc06090990c42150422f84610bfa305420b91e916121a62448c19f05291a6671c816519ca37fc040869882cb2d146618d871ad634640188165223d20466718e2f1aea38a40418810844733946bc8dff044622447204843a08221144218181053e286244dc89b132108d611a90f0913727444eb827b138d22662078296912f00c466148958a5e14ac4f5469999ca349c6bc802d0d3122466ef821b1af1222e0189142911338b41f48f36910b17dc22a48839cbe33ac71f8e511b0200c4041869890ff400482b880690fb020c5ca4875832a05fa091c1b3024514ee18e853a8bb719dc2ed44d3802e134a107c289041d0576341815c869b19fc1a64007a1b6001a3c0c68710e915fe20f8780867b15fc19e425f8176097a0d4c1eb035121de25190668bb70c5c2ed463d8cfe42ca0ebc363177d02260eb808881b70d8c06d43918cfe18f2165c391059521d62978fc090e30a9c89b486b945e2734153890e90d30b1416b4839907228e2410c8211461203e407904a8813005c20448079e9e211a3b7c8070edd219e8158cac844f089c63c486593e6278c18e8948900f201c18c831f15551dbe4f389f7063a252a0eac45f03aa118222ac76f08a91ee646287b881e703cc0cd486195da40cc79d40b3802e02ca42ed1a91f05216e55e8a9d06a22a82204c4090aa9216615b90cc90af257c52e831d1469214e06a80d3033517d62fa81a290472e0450e47f990460642240c0170a4612043fc8606904b20944af485194ca0d445144827904e255213dc35304f520964aa896518c624ea10fc21d1aea311410f8d5c8657209451a421d843a0cac114822718b121064208e2c800b00147f8484f9b4a2d14745484b9aee2d1471a48479c7e2d146c04819846e08ac627480b88be118421485ae86f30de4662880a842b20644aa407380e60852422ca5d12be285c52f8973140d205640a8a4a830306044b18e1914c9210e506867b107d210664382291b2920fe50389f92172253a41ecd51143d20ee1a98a1e9073269c1aa8a64906f0d3c51547f98b8e1fe2417c61f0ff1187630e81a2905b44dc52e482ba26e257a414c1b31fe5209e4b2835112a5209670a8a5e90470d445124821933e0d5452a481d820e042c011481b8d0619f4532481992ca0d5449d4817823604fc1fd86ca902b258c07f89a6902739d45a28d98902300bc34c480f901e28e418c8962901f0c6c5b4480da2023caa0d4c2f30351202e52f895f14ba291c40f89a286f328d451c8955147638345174093833a024c1bc433782320cda088c0e7022105e60bc90b690130c7476d45e38952178a38cc0e701ea10e226bc35708bd0afe38c82be8997132c26b85e2900f26344bf48059b96305211ccdcd0472313a401c3bf18f920068aa82648ffb2b4456a83bf173d1cf6132826309aa1cf23fcc68b0c8d1fde6c18d7b077235e22e0c5c105b11fd606a801702ae426a3f9c0351a311fc608c911705d5014e0d28053052d1fbe83783f2889311240d145558aaa0d623f6c09104d11fae33f86088fd313ec27f8f331bad1f9e25484ab08711f966148cfb1a0d1f8e6a783bb1879114e33681a708a5042608480228fbf19943ef46a39e461a8c31947df8aaa17da3eec3270d4d129e34585a0835706640d580d68527000c34b81a2841f2dbc0cb8f3509aa129a028c36d05260a54028820e89a3004c26847d189ae3e022fcccaf1d660efc76a420f8352083a268c00909a117d62fa85f906b11ee654787b9155517ee0df88ee8bef17ec2fb83588be317c48f247cd925a3aca3ddcd8f1b2e0ee46c847b9862e25fa34fc3b12342111c34f819a8f6b29a4187896e820b1ee408247afa4361dc66688ca084ff09fc3b88e888a3f46a48d342f98a3e0be23cac68b1fb5134600a84d08eff45a4134477d809e015c28c47719d22) (ReplayFast.packedGroup 6 0xc4619383108aa7200c721447591163dc2188c3e30496015c18883ed08c21aaa188c24b07da1c0c0f5830b0646043424a831088ab1154295882c8217154c1334107864e11d2059c107021602ca188c74b06211c0e38182410a460fb4191832705be11d4001846507921254241846111e6170c3a143c987de249414c83ef124a243c0df84b90f0e1e243d683c890cf1a1453043c992de219c1e48a11066227e2433ca390662282a37cc8a50cde0fbc00188b911e2119466288670df1249651a897d14b5219e4339118917b194c88c48b98fbe285c52e8925146911d6185832308e908c676a82311a1d1be654f8a7715562a4c4c18aa7136a02c41b286850df111d61f788b9105a26cc05c806f08ea06f451a4475905a26cc03783c9146a1cd423a48a5917a22e4478856f105a14ac4ba85ed114920b64168a388e070c9c381496f943229840378a5a8e070fb43814967941a28ec1518a6281c7038c51b47038646092c8d491a703d60c2c188874b12ce07f40ff897b111a1c0a4b3c30b049607ac8d491a706460c443a5888d11561c0e355870308c11d2e412883906562e044ca874b14211c0e38191fa9297163c159431187de23c41888cc51472284412d8954929312ec7a7493f89761d0a496c4691b1a3552234c469133123ce1f788f2923720ec51d490f87de0cea486c2a313260d3c4fd48fd8a9a3802479c003145e292423282a3140123c61f7896114b6298474e8a36816702cc238466b8cd636ba32bc4f91fba2cd22fac68d0c8d08c66e686571d9508ae115823088a706042fa845285270fbc14948e980ae31d2234c46913490f561ea8a4890cf17b450847e98fd23aea188ca17146a297418887df94b614ac52e47038cba19943ef42f985f23ac20f6c52d03d91bae3818d6f0dd520667f4881910cd220629591c48bf70fbc44045f58a6214bc2fa4453a26e114a0e2c1c50bf5239e0e288e7037624aa420c1b31081239e0e285fb12fd234e76e80cf11a627fa472d01d03dd238e4d18a5f06a62892150ca3305422812115c22b186d238652d8a6112c2428450c48df80062fcc35348dd83f641ba146c28d122d236e00186a706da068a146c28d14c1236650889551472176c51d48d7837a070447845fb838617ea46ac907122e23ac5c0891291a7029c058890c823f2424489890b1232047c48b48d1941a264c4fd827b140d233e48788f7120e246448b86d711d516fe5178cc5148d1136474893e82d316fc2268168919b127c25184a51565232e0d482108e4f1c9c71f48c582920d022ebc63b0bad1876074861c9133005c44c42f786ce0bda107c19f041d077e191803c81d7077c075469f809e1a7a1e4c31707910c2628083088c4b1a0431245b38a0216ca2ebc4f50bad21de1b18876866f0c3c19b48c38ad215ac37343af81260eba3dac7b514ed23061c18eb7070122fe5068919054a298a22ac45514b522f64fe9137140d22ee4c982a5134922e65089137142d22de4898a5b055a28d245ac1fb03e917d65639137155916fe32e85f489d30b3412f8210889310b4224425987ea13a2006c00d04b113ce2798bd31b6a13bc6d8444d8b7e1132459c5ed02320472457cd19168a349a042c08503b51d463a88c268c7b14ac31e442b88562de237cc1190df111262558448845708dc1158c48846335e4720823118e522b62388576915708341918b7084fb09f414a48a5a17e1faa3a9c56f0f2d19ae6e484191ba111c60be817b033511263a9847108921042279cbd309fa13cc75c4411895610422fac6650cd619b42fa48a3948a28b41a88a20913b328c7638ea5077a3ae2282c54b0a09225e4fe8623145922561c286468c33259c4fe408f811e1862272c4c11e8e1392408c8111b150b8e1f582e291132d1462243ad875a116a197c965065e28ea441c93b061e2652426ca3b226e297a2e0c5c10d310b8e12382e28e4f325c0648cfe85c7007c171406f837e01ba171c3ef05c61c9c426487f91d6245c4898583120d21d643280630171219648591371225213668b90408127069404948499216245c18e88ea908b46f44ac48439de612ca420c1b511e520fe219843105c11f7e21886468a0b13e42828f2a8f7721944c48959063e2a92384c4a923011a6616c912705c1001e2be8006843f1a640bc821f0d7a203c3dd46eb8a5e298234cc2e30a8108e602b8238878b14541ee422f98a2271a10fc21f045e203c64387090d3108be171821f045e27444a189d313aa127c342852b23ca3a0465687831baa345c15e8c5f025e271c4eb89c3177215bc37589ce845f087c11742e387de46c44078d17190d08ce42489d1109a26444eb91fd138d087e2a083ef1a2e1624291821d13a2250c660821f13aa0e7434083c4844f38b41718d2a843f21244e8884d128623ec66089d520761a043c387c103e6271483b89cf171e203c7bd8f9b057a26444eb901d138d08764208227108208cc3ef401f803e087c10e8c4090230c4c4b1831512a117de2068358875f17dc183423983ea0ebc8b6851d060d08be3848239045e2042105c517041520ae07782cc902706f45a54109821e0422408c22d19591f7e63c822d1b011eee34c8c86844f089c62746999a2e27541f78d6f0a823a02310c56f1b3d1876219917688eb2d2c1bf89b3158d115689b8a3688a725e44fb43f1949a)) (q (ReplayFast.packedGroup 6 0x2664031840b111605d4433812d13260c8c37b402787de23dc01391ff1321009e0e789a3003226a433d81bf09721e0c3bd8061063e336c70b8995030e00644d481cf13460ffc1ce85af20ee0fd46168f69134100660e789a3037e0c3431680191322019c06f83ef11ee18344cc89a711161a0418f83ff0a62009c88c91e7200640dc1ce899f0bca193c2f485e70f0e1e0c3c4818d030e16bc17b83f70e9a1f04392877b1de2033c1fa89a1132e37c4303829d08de15fc27d82cb0681037e4d289a7039e268c0df8019132212dc3c386cf1e1e26542d6839d004e0d5c4cf40278032264418f81cf13461a040df8b8f234a14b40308586803300647fb89988033073c4d1836f0536269c00c85231f5244dc3c3823d0f82120200cc9a70536073c4d186890032105c3168fa9226e1e1c38f87c103da265408c815913ea05746138125004e13bc2d380df020907b61b78c5b0f2a11a200cc1cf134607b447b837313323ea43c7873b0c1a264430589a50032269a306c31910e1182e4d381cf13460dcc4cc8fa90f1e1cec3c387c1063a277434584811fb517ce4c988bb1e5d13660e789a7111613643cf899286e70dcc7fb899086e70dcc4d3459791ee01840e789a3037e26943428fbb213a406c436839d13263be44cd437383da23dc0e789a30d1e336c4ca8321070507b60e789a307de269434291e50f0e1f042cb868f134e118429581ed03e6267c4ca837320ee26441ce85ac8b2f073c4d183ef134a1a148f2878f0e760dfe4d38999134a073c4d1852b047a2772147c2a906320dfa0f6c68f039e268c1f789a50d0a04bc1478c5f0642264c4c881ed1329159e367811b1ea5138e01e821e839f269c0e7899307da23dc2b384d9814e15bc15284e2893344ac26c41cf9ede26640e7829b863a269a0e7cf6f1332126447b81cf133e046c7a986cf0e6a0a6c4d28063037a0f944cd80a9102d12667b78999037a073c4cf83ef134a12644c883190552204c39a86cf0236405a24ccf6f1332073c4cf811b061a11940fd81eb132a220c2f990c70e421de46d1860a839f073c4d3423d934a19fc1868498839f08f418683eb134a19fc29581cf0933266423482ad055223dc4c8846503d607ec2b28994839f26940e78695071212641478991053e04bc4c94499934a23dc24c8097064a265211ec23d0b2e23dc20589990ace23dc03185890a56025c2b7899513261e7c4c880770a820c7c1908c888b2f0fbc4d2856d0c1508f611e88f707de26944ba852b0f561bfc3e0860d07de269433f852b03e6265434a83731322019c18f85971f7d08f611e8995012e159a11ec40b133208f42cbc1eb226908f6205899900c6165c053899307d61e7c4d289910dd625d418f87010479165e271856787d62692205c1bb00c61a0c18e91071fad0c362b38003134e0c344d283ef0af615f447b899b132602a449d806303763b7435d86b70d9e1dd47ae81db15ce1f644ca899f03d607d4185840b226a2662186c93b061a23dc00189a70ace25d43d886bf00c606ec2718edd014e165a186c9a70a56000c2b3893b061a18364cc81bd063a0a12186c003134e159c4ba87ab0f8214ac33f893b03e6265437f865f06e62644033831f1f7e0c340f59135133d182e1f3899a87f702a476e83fb0d6d165e4c985851335161e4d283ef11ed13ae340867b14c9131e193823f00b20c2c191866f07de000c4128465124a0a6425c87870d9e429408c84ad93f228441518a1881bb06fc06e813a83f307e48114331854635cc19843a387460a8c5d843e989fa13fc73b43a387de0e8a17fc3d5121e03fc234420787da00f41218245040e117c0fa8461082e00f402c90bd05fd0ebe66b895e85ff084c1f78bd511c20bfc0018465124a243c34291df0e510bfe71288791ae9081e1f1862f07da0ae406983ef1a42303c5dd803d048601ac03682450426016406090bd075e1a5c10382ff095a0fa47418d950a3639c47368e2d19e2165c492890f0c7213dc81a920c87d32f54442876d04ca19cc31542ff87de0f8c01e8243181e034c31783ed040e161c12290bd00b201b403580d5075e1a5c15c8d211776148c280869b17aa215c0fa83e90eda0b641bb82650ce61e4c0d182ff10a6131c3378dab0966105c3c3884f0e9a20847e188a2840f084c13684651132000c2758e3f1bc2360472482070cb10ebe10983ef075e11944588286875f18b41f78d211776165c5ea915d04ca125424d83af0a0236aa2cbce831b2a33c47a686568a3739c443c8d94889314042cb407187d61182002cd811c7e00dc15c8005120600e4603803d0c16011c3788df50d66013c03880c101aa034c6f380e719d607746d48376800b1c5c71f8d81000a011c3768f3105aa398c7308e511e0a18ec71b40059c7e360415c8213000a18347318b4508323fac72b851b0892167c2a0406980d231e2496c2ef1bd624b44fa8ad6925b27e45088175120d24a60ed88b9a106309a452caa5151a2a8c494809712b1222e49d89a3132a269c03189f490cf47644c8406f8d0201ba401cd170dd631ea3a5c09714391c0e73f8e428df3114c11843c98d02219a083c31107de303c1f183ed04821c0c291830b06460b3c193874b235222340598107121e0f2424a8f83090615dc2308f9511e61be4781892d089e28523a5c31107da09042328003020d) (ReplayFast.packedGroup 6 0x13e4135457580ee200a2a8ca3912aa28dc04b8a108a4f092c45582508a3f22e48524101820220aa088c10102211476080851e811f040404742f782020bda240c1010901041e080810681670404059441182021042285c101115911c608084708957040438444a982021c62077c10101dd11be080885288db04042f1445d82021f9a226c1010d3d03b608080ec881b040425543d9820212a21dbc1010819085e080821681eb040407a41af820206ba073c10101cd068e08081a2833704040cd43a7884e11221c9c1010b650db60dc90e31eb62d721b5c9630a5625821b4c06323a625821b3c1bb20110b9e00c82e71c6d0d7e86387210ef21b4c7f783bd1fcd0d1615382a912320fbc531432d837a2cea179c01905cf20dc48d42e583661d72171ca990a5622f2166cc2721820572165c3ef0b0a1544703820704910ae6191900c834f17a43f040dda1c61e1c3e0856f0f161e0c24f867f062e42bc2f68119170207cc8708ef5034e037428585270c220d12137c52b06e500b6340811b20861e6478c83a7027201fc0168392803b06ec00e41ad820214d400b868b035a1aea11ec213007a088210dcb711e3a0eda0e7c82f0efd06d68a086e8835703e4392885905b9069e1b2875283430ef472641998a3a23e4226410182020bcc0cc852303d60b2c0d081010a461ff20ccc1a10202148c3fe81a115a2040457d82f31692086c01b81e70de21d14291819917423dc456682b9082e409c22e844107b1066601e806d00d606640d382b88333068457d819905aa134c11e41a783422b440808afb05e62d2410d803703ce1bc43a285f30c0e472a0d0c1a7061606820d3c10115a20dac1b383bf034e06ac15c81b5097623820dac52b0c7106ae080836d034e28241b6852b1415069e08085230ce2198c2d041a18202148c17981eb0596040429182f303d60db41b3824f05c606ac1af410195a219a41b486710cc60dac336836d06ce04040e781a7178a2e2c5fc8b21006209941318c190b42137400d84f70342236c16680c1121e06ac1f68bad10c2046402c8925036a0e820d3c1a70db60db4179836715a208245a38b8d0aea2e220d3c36d06ce069c1b4866d0db61a9c1f583e10e7a47ec15c41cf82022b441b4836d17222e145cc826517422bec2a284f7039d08f63b98018839f0da41b382e7169208f432b8355107506861b4836b06ce283c508834f06a211ba080c10117420bcc1b4836d06ce09bc4fd89fd1eea2f1a080c10101f22b44179836906da0b9c0d0826f13f6073c2368b05065a2bfa0e7c36906da0bcc13789fb06ce27f427b803102ce0b945a68351039d06865688b4902ce2bea080cad103320684080817f00320b943b9c77316610b96179836906da0d9c1378b1b13fa27ec3cd834f0dd20ba45a641b586ce0db448782f306d60b941d18a1082cf13fc01881e50de21bb479886b30dd21e6c87981b502cd1b6e10381aa836b06d479c917b1eee059c581867900ba1b6c86941a98c8619140d447ed800646aa1c9c39301c22bd2318c3630bda18c23edc0c910c11e563ca8cf68f57323c658863b195d07260e4817e8f2b344c31d8d108f2706dc594477382e62e4217fc3ef05fd126624c8ae68d7714dc17b86ba8e531edc3ed470f8fea00f20afc01702bd1c0627b8f3a851f06f414742238c6e088a0e2c8e7095e071237bc1b9108113a600984e88d8f0c5c3f846bb802e2252189c213062511ae235877321851ade191823920ed1a760ab91a88d2f06fc4f0451d836606d40db88ee88a3081c165444f88a2113c28e83b28ce70c9c01e4667864e093a32fc529049d1966109803c8c730a8c51c462b8d223f6a306c45d08ee117a1eccb3108362e6a1e2c3d9078a14e2094c1290601182e6118aba8c0f2e8c20c8b9a8bef106443c42e7842600f417345f3884a440a28fc51f111a02ca2eac7ed02fd0f46486900a805f00bc8828b3482bf057c7be43b18b4a452204fcf970de21acc3748f01005e152c04183d11fc2027c231913e8207040c319430783da145c00f409381260ec418345ad847e00f22cbc5150b0f140429c439582e60062081c5a501c21b1c3db8ffb0206175433b8137072915fe2a08f9f05c5133e28a84cf21d915d627c869d05d1159e01c8caa8aab090c01e453d9432160c4b044ef8d1e1a2c8cd44d9864205e2240c50108620bdc8c0446f81063c148199028870b0e142aa437f850e129a1b9c70f23cd0c362b78e1a8607197433342f78c8a190c25485f68597092401e429b847216ba11ec02f222a46220f6c213007a05e20e7d0f720662c0a0bac6931f61056684082e0820b0ab4205402783d641ba00cc93b004e26940e789a3003226a433d81bf23ca1e3c39d810502b22644181828f132604bc4cc4159839e268c00c89a90cf6009c8f2878f0e760dfc81f8105820a23dc01389a502b20ab426c899882b304140e789a3037e23dc0138019135219ec8f287891de2018c2f99129133623744454105804e165c4c84027804e269a06fc1190a79009e0e783ef11ee268c00c89a90cf606fc24f8027133e046c2f584b90f06037c4c88105063a0c5c4cc89950f3e0af44c9899721c215d41f0899a820b19ec0df84b90ace1e1a06fc061063e385a013c3ef11ee00644d481cf1346009c2fe899502320c5c29e4027839e268c1f788f7004e))) (q (q (ReplayFast.packedGroup 6 0x5cc4998abb0c7e1f5c3e787d50d7e1c943d6833f04a63e3c0e6860b21a60efc0674177890611f407280ed02fa05dc59c8b4304ba152c78083930f3a2d0487c8b3282ef05940aa80ed231e106c5f883fd16b505360b2847d079603b40aa8031093e26f40bb814d08362fc20b2c483079605f425284a3093e0fd40b289bf13760f841d583a7076d05960be848308fa03b40aa80310b8e19543288185031e193424f8165080e2af41f183e112662aec043887905da05cc31f87d50f5a2d640d783e709e2164a176c0e501da05540188b39035e2d0a0b2c0e501da0c64252849f01fe261c0aa80ed02e60e6424183e1069a0394076817d02ca0bb437483a71e0209745fd835d17c61104306434d81da0554018817d0b8e19442528185031e19345ac8b5f16d643741a683a70b562d9c31f858f077e1ae21e5c16b02aa05f425084a3093e121424d8497157e2ae40bb841b07560e4c1dbc0ed02aa00c40a68bfb17e20d7482443ab81da0554018814d17e905de07280ed02aa00c40a68b3881cb05f4072848505a6464c00c80e509060eac07c817d0b8e19440c581850c9a127c1db81770dba1f5c31f8a5e876f0eac0728485093e120c47140e587561294250849f156a03941f183e1158205f4250849f126e10bc2518abf086a3c7454a898b012e2b0a072c17d085e03b41db8bf518060b4c07243b787561182072cba904ba3bfc07243ab82fa10dc25284a107be0fb425d847909222614498857700c64204570435d8772055218ccb3916860ff459742ed97ea0ff4608415582aa2f5a135c5010b3e0edc29f41558a3203b20a6c25d1e26446a076c0ed161503962d880e502a903b658e8afd164e05f40768aef086a05341c98b230b1e0c6458a414d964e05f4135814d0a023842135c17d0942128c2d185b70b722c6458080e5080a1d9c1d58b14829b18b459380ed15de05f40a68b2305aa0bb45798017042600dc023826b0dd215143a483590a2e145457b835d162105363168b2709ee128424f84bb09062c542ad852b158503b65938b0b006a03b420b817d0f861cfc3b2814d1632109c58e43ab8eaa0f2a076cb0b075605f420d8b19163a16dc25d83cd164614041c986430c8a11641db8017088603b21e6c4bb0772342458843ab961600d458a81af164d07261098878835f3f2c1e5417d82fa2c9c58a854b07963c043ce817d164e07243b48b0682fb07240be84f5075613ec01883cd07ce2fc41d584fb039205f427a83e70942128c24f8567167210b45fa84bb15722adc24281ae8acf07240be83ab09f600c427a839b0e8e1bcc3c683e716b1101e252849f119a101c55844fb979a13ec0be43fd894a0ff21d5d11302fa0eac28ccbcd09f712945a983fd879e2c943ac43ab8caa12940c2818f0c9a00c45fa83cf21ba0d343ac80870de6011c5af435d894a128c1d541af8ace110456e83bb17c505f65eb8c11039213ec0be8bed035e30242208bfd07ce105c5b941af839213ec20c851882fb00c40e484fb02fa302420c835d07f905f61dc8c1b07762ba410381c909f6146420f8b430ace420401c861d02fa06ba28ccbfd07cf097479491848393072460e431986320f2a1a6c3cf06333bec38041c996da2cac2528bdd17fe0f3c8d78758816702cc0e442ed8d4215fa10bc21705b90286176867701410b2e34885a0851f018c0dd87870f121b3c778813f031a0d9a0e6ca8302ae24740e68a7b12d206ec1478319150219fc436810513b60b2c538431987d60a3e541896902ae247403181bb039a29ec53f846106321a0425c89f513b61e1c533877515ce1adc53e41cd9506073453f83e115020f9c147831913b50a3e5418a7f02ae247434090c90f0e1f040e1896908c2018c8e7839d051e025c53e907714cd0a3e0ab891d00c60a3c340834d0236171c47a85f087cf055c48e868121921e3c39d893514e227744b44319950629fc0ab891d07fe0e740988a670a6201940e1868112d2118418f8f1120ee29f20e6c1cd07ca2a020e6c157123a0734538831913b6019415585890a822a0c295865918f50c6654182cb8d7a0a3e0ab891d064a299c04b8968839b055c48e8a83020a25a20adc319226d055e2d98157139a0fbc524868712b20a3c39b87ad0e721e2c3c08fa9147a0f9c52341578b6628040ab815b06de23cc0fd8a1303d625641f78a4904b6292a0adc15b07de073416581ff0b0e09420e6c3ef039a1194458824a839b090428c8461039a1ef228cd01f1c95056e0ad80b70b5a01ac28c8207233e37d20adc15b040e02dc8e88e2682af28042d9812b07da055c1b785bf02b717cc509830f12b1055e1b7815b0c0e0fc42c0825f02ae0b2c03581068b030dbc1f881c7016e0a4423285811ffe209c2ea8d6d011e03e402c811307da216c34485f082b702dc0f581fb0c22056c6b685ad0b8217d451183511499055e40e865705c2055c083415b83d607ec30881fd04be056c32bc81d234d18461b783f11a82187c2faca1312b217d45258b81148d181e1438464859702dc23282cb0521178e1f78207020e15022d9c5b30bc604bc50045e392b20fbc5388aa30cfe14ac2f185f3151a07cc3e3878b23ce0fb455045f3816e07ec1918c5b08ca0a441038e068bc725641f787bb13c6150403383ed08c23a0465681df065116ce552812f150516162a0823c84d7) (ReplayFast.packedGroup 6 0x316c100803f07de212484785a10596102433a81c510ae1ac42f084b9108a1e0c3c483e1090a45ac768877b1de2086c4698dd3215245c41508371013e150c50f420187d60e9c185803f07de07142bd857d071e000c1c9825100b208021d3c30b007e215a1ccc3e111d10e4e003838fa062203a1a6c11b15350806424884311a504a61008128866318643da42b5823606ec03183fa83a300f463d404b8092012c285417d800e092a0b4cef907e5039651a8331140d03868d6900e81272004134403380920f72003c03301c2148c1f78007048a001419182d507d605f407287ab0f2a0324038407f82aa241a003c03323fe03840b485370426091c00383ef2102012401c8177002e142c20b851b01262f52003c03301c205a41f78247001a00e40039081009205dc792805923fe084c13382630a8a01fc1f5850b086e47e449640e183a20ad400185370a6a00cc00b85890b3e11741ac8545082e084c07041d1856a0fac00185370a6a00cc10981d10b120d321c6cdcf10f23aca1a6c34d1b9e355c52781e10de21acc7668d1110fa3a621a6c62d098213943d08d1f0d663704665887d1b4907462cf80170b120e4c0e887e90e8610341ac85450f9a157c3d186f3069a011c68f841f1ba10d3667f8b351b5d07462c481d119fe3acc6d7809f1d510ad60198d2b1cc238fc6c084ff00661624109918710f21bb420b8f4f1e622be41c940e181c2074643c8dc11b9e35c468f40e19b5e1c8c759407f8b1239843918d8080fb0e341c78ea080e3245c4838155122500ce1a682130b12148c881841708661094218803300e212ec3f48c3103ca1ba437886ed0eca1acc3898f3103a201f403f8e431a063aac06486e280ff157c79d84c1098a38ec7538ead19fa18ec07087cb019218142008981056901f66a58f3b1a8501c601991030862105c10980370fd22b62019c4bb220610c42128433082e01c40198d791b0a34646c38d7f0f861cfc3b287630c6501c688184310fd210942198417069a084c2c483e1186201c41cc839b0e7e1d1c3a086f50eca1ad438a8f3100fa333c6e28af118a501f66188bb715ca13046268dbf1b8e34746648d61098615242a386350c66032404d807f00fa000484482b5036e21da1cccc491b6636b43ed8cc683a330d464a81d11939040e01b810286ff1b9437787b70de21b24374876509fa03842d290e508023c8424383b083a303842d287630801066e0e8819a86bb03dc16e434d848a0c661f58217907e1182038c34d00ae167c00180710a6e448c12185350426005c2c483190a8a0d640768216869b44ec038853722460b82038c16900e210cc0b4c1690486105c109858923ae48248e4872310f20cfe2a58ea882d30cfc12185370a6a084c00b85890b3e16741f080572412472427c855d03ca1bb4798855f0a8a05a41ac433f8b3e0f8402b83eb0b3a14dc1218213002e162422c841106320cfc2a282f708d90cfe90491c912720c642a58ea90bee3b2218cc7e524122e1c8e44311886201c2181c03f17a90bd64588bbb181e1202178cef31f7504ae136812b081d0bb610f830b103232d2043c24904a20134465401d810e0072166c0870c61075e04381d6850f021c8dc40db810e036a0b6c08702d9097604390e0839b021c83041af810e1aa20d6c0870dc1063e04387968317021c3c84185881628d2019c0330fe635e2019c0370066349a0bec287060606b41bf4177809642020b2c913054e27420aac8eb037e05543c384b482ab05542f6831702321a04367871f0f82429417881f3236601640f585230cce23ea0aac1bf1216055448587871f51055618b81190d9e1c7c3e0813b827603e4166413d895e21fa079c30b000603cc0aa813d1226363408d89110bfa0c844858fa718c6242448c83f70646466a09ec0f306420fbc0798323027a05364e88a5b055228d209ec0f302aa03fc0d9830b09661e1c367813d00ce05320aac0f311d60c841f789610006255448782a9016a250a079c30b02ca05540bb88eb07de258407982a9025e25520bbc30b02ca055401e817712260fbc52d82a9053e28d40978a0682ef363408c890707de2864154829f14223cfc4fc416582ee05941858d8d0232241c1f78a190d0a06cc07f84b30f0e1b3c09e8059020e171c2118a1b077e0dca0b2c0ff0366000c4898a1707de0c9c492816514b905de4af895111d60fbc4b085070f0e1f04001832712aa243c4b1846502ba09042d685c70621059623281eb0d8d05564a189d11fb227120a6c16b06160c8c0ef89c91db218dc807834f05ea21744e340ed8a020f641ac40e5943a297c48c8a6512ca13ac7864087810e11e40728087094a12841ef84911371039604384bb01ca2cf407681731781021e072815501da1294250849f079605344e080870732105c24e862d02ca05cc59c85ab168505962528bc90b562ef2043c155029a128424f84a5156a0f8c49b8185031e195432683e11582021c43c80e5165e128424f83cb029a27040768173157205f42e386510c9a059424a8177158a3edc3d441778942127c0a684a5156a03b40aa80310caa06140c7864d07c60f8449b8ac1010e164c43c81af16b105960aa80ed02fa13c41f3843117e905360aa80ed02fa171c32884a5031606140c7864d093e11f424181651fea05340bb8ab1157a0bb454e83e307c2)) (q (ReplayFast.packedGroup 6 0x74070812f23c6014c0f58061053e281c5058b81023d0186070812f00a607ac00e91e300a227544e88b810ebd014e00e80e1025e478c18580510b12014c4ea89d1037e1bac88c85ed0ebd014e00e85890b0901467b780e0803b00744e983eb003a27444e9894300a2271408c83ef11f6275440886812009014600e80e113a60144818801880a3007407080510146275a028c16b01c2007431682bd06421af4119401d81c2007403091ef002e01447b78a5b003229840298a190bda0c543758db880c3005c00e805100c2298c530805314320c5415b85410dd608f40f580a080c3005c00e805100a628640708f6f14b629846538f6b056e2584494815480a7038415e801c80a303847b780e107de01444b188eb12be0af4098895080a3038434983ef0006014448b8a5d053a018415e8a0b0626286c7f681190b42145c105826101da400c4d884ea80a303841f7805112260af403f405181c21a4c001829d00c2014450382bd13f2186c29185a080a314c407086930006014c65383f70c3e46c47f6825f05fa01442d082d1039d014e070805314be09d415e8a1c80a7018418f80e10d26000c2d080e1057a000c3498fed0e0a07ac8d8867707de3ba400c86f7007a014c105851704c203b42b287ab142e19848fd401d81c2007400c903101c2007400c809301522454059830b14c20c847d7896114321a5403085ed023214cc52d40b38616126c5318a610b8e173c524810d06423ebc4b08a190d2a0b7c030811914b60adc28f40a9807a03848d4888d0165024e00e80191ef6038200ec11b003a0fac049896311d6254c4af8d0b0d0202a44ab90c90f0e1e0c3a6877b12be23ac4b18d1707fe04c42988fc3073a25444ad90770b5e35941fa909512b902a608e8ef8812700741f0811b003a0fac07080a90126244c0aa91eb120d024e1f580a9063e018405f829d01c21a4c00185a10642000c8b48093227a281c13a89f88127145c049820a817f00f410f8461082e222464140a981c21bdc349891714522974521829d00c202a450580bf0712065c7c882530e563e6c53240bf82920d841858e1f017d047e19089f8803b00744b0411d873a0ffa00ec11b122a367418f8061003902fe0d79130803b289c8e080e10006007414a82531ede296c470872b14c6028e1908f9a803b36748e080e1014602fc1f98a2702920d8448a86bd0642007450c411b87de31a41f7896101c200f408e854109b1038601b80e10252047c0a688f102360fbc0c981c701c63144805414d8252047c01b80e1101e05344e4900f0236064c0e380191db20d3c117414d806e0fbc1e081290c6e0a4c144803d101e03840a68a6f037e14b46b68019096e1e1c37f874d018215040a980f303d9054e09480370c6e07ac0338df1168a08ea094c03707de25544a182a912c1047e01b83ef01c2053431b81eb023a29bc5c08dbc823b274c50c827514c1046e01b803d0bf503861f680378006005c6b3919b01c213bc08d9169006e03b413585170c3e44f201bc11b006e466c0708d67023a44e411189450176073a08ec11b233603846b380030012004c00a81cf04f900de8cd80e1006e0fac4934037807a046c08e8003233603846b382050a4618b42c4821f061618a41f583e11e0620148e49209006e130411487a3235e325a08ec11b22d2088c0cf919b1ace0384628913c823703848cd84ef1fb50386070895501c228e40a98a3b0b9e272418f821b146a14c41b940e182a6466c08d88fb13aa203c4a1818f0402275c2e7919b095e053c1b980e1138a148c84786d082370a9c08d81530252206c2e788eb023a207c00c831b2336000c10d8165023e0dcc3688523210d086e1f5919a823b0a9c47581bd007a046c18d83290436007c08c85ed03d6047411b856484372714153890682a7203c0a98199043628ec4aa89c91216018451c8677233614c47868f11142228c41f58a3509c20e741ab421b8032203c8cd818f1232318c100c3eb02c9063e8cd82a707d63b620a9c49710d504a61a28a3a8237245c1538a38806f272447d89d513a2273c0e08b8e805700c40158037184100fe5218957063a28b2016c49b061600fc1f7838f07260804094821b18b60b0c17788491bde0c7451d8a1f0c2a19dc43787c5014e0d94162816b0c56215c8f387870f161b3c3ba82dd146217ac08d84991e32410c3cc818f145a054c1fa839d04e60a8419e845f04ca018c8ee85f11c3a107401642dd87de0e3c1c98201061600fc62d82c305de21246f7862b10ae479c3c1875b063a0b7483b839d07c2225a16ec39302520b0c31584610616043417042c5838206ec4aa42c387260e3c100849b061600fc094821b18b60b0c12781eb058a25544a78827103625541f7884921623e8c39888571eba0f947bf8956858b126c185803f04360e3c1c982010252316c161824f03d60b741f78849063a27f405382c50e1a3dfc1f08a2c858b0fbc162884885bb0fbc424896314ca28e45058851037619f41be80a70e720b1635f836685870c2c8679167211e316c1f790810cbe3c94101826305ba140c162840884370804094830b23f10806185830282530c2c01f8bd5071e0e4c1f7830b04020b4c1288129210108061c9830b071e0b5c1608c5b093608041328497161d080618582d705820b0c1c9838f049221a412880590406) (ReplayFast.packedGroup 6 0x8603f88af004236145a28e42804300845a2878d1c7606d46724021998635f46bc80211ee10096015855d1892009466340c78c763d240f440b7818e1b9a04ec28f219102165308375147202dc8cb406187de02dc492403b8076258c52e8125061600740038003094e299405a89170646037c50d403b824a007405a8323013a3c1c0f588d50076285c042895e807700741918125013a3c1c0f5823f03fa000c00385a10d16196c193830b002e018409481311702284463180190b223b84163838b04be207401d4061803a049400180070b421a2c193895500c2259204ec1250006007400380b50b421a2c32d8327038a0c8c185811b033e07ac107834b0262257c4aa895112ca02746318497003104c60948131142e1fe451a4131970228442e28a0e8253208c52f411b824a000c00e8007016a1684345832302fa016408d8129143a27d44b24129816a049408d801d02fa01640cb8003000e1684345865b064e0c8c094813113ea28441aa835100322b2450741318cb608545648826825302d4092811b003a05f402c8323064e04a40308954825327d474e8a10823700741918a170236257a092c01d064e040e05a8375016a22dc00e832301b601bc073c103120d036e6d08960816b0fb405b849b00320074060826d01b602d408385df01e6055a05ac003003a02d407380b718be036c1f78bd513b2125454840e781ce036e05b849b024a000c23281eb003a02d41f780590b5a317c3378bd501b6046409f86cb0e3a0bac53083a114b9036e4b1836b12be25542f68b62816f04bc09881290006007405a8e5d024a11940f580b707da0fbc6b6801901b6096c5328561147104c600184650b5a007409480b51cba04940f5826d02620fb402c8e5d07de1f7c1e491de8263081c02c8119018200741098e871b2e13e40f186ed0e260acc12d83a120e904a60928003003a02d41f789630bda0dac0978bd512aa2d8c1f6895e81cf094400e40d781ce0ddc06b4125803a000c05a8a1b025e000c00e80b507de28644a88465042628448998125040e16b4094858f1b2e33cc59a86f10d66215473e41258006007405a8951142206f4899812513be1ce43c58fa921f504a61f78a19040e16b42958e86824b007400180b51436000c00e80b5016e04940948d6d003104a607c895106aa03fc50e8a130bbe041c17041258006007405a83ef143225441b8868707da000c00e80b507de286450b852b206e0dcc02c85c7020e00dc6868072823f1a0c33f8a36823b0fb4353411b803a0c9c0018017000e1684348868b1bd63c1c0cf81970236119c0bf411b946a00741958570821b000c1f780070b421a44086895f010a244a086c3270006001c2d0868b07de2e044b2895500c22b5a081ca11055a286207bd0bd01db0fb41f7830b064e0c84097803d003a1504076822116e231d2076c3ef13a2250c4ea89d3037e0b8a070c3110a8100ce0278032809710cc02540db94b628dc6318a6281b3061c099915880e71a6c06c8c8700e6365473880db044a3a0c716823512ee011c3768f310e0239ea06dce7101b2321c03985551d020ee48eb8e7880e7036464384511d0636546f48e2d00e6007412480071ce20ba437486f51e02036c35386bd07e60f4c67883cf1cf5036e6f480d9190e09b48378b650c5e39e206cce831c5a365467884df1cf5031e2f3860f0b9219dc0c59198802b031c00a83a9006e03646cd8d95237e363c82c90eb08761a8c6c940d9802a0ea489c821301b6038401b83e901b221e473b40d9802a44e410991870dde1edc374876507523b7c28b821104da03640f585230e5a040c07680d91e2e06cc6418c7f01ee32142d290e50a1e0ec433b8f1082070d1c15d910f0bdd03b606c872d230e1bb438981eb0a46018c15982af0d0e0dfc43c8e6f01ee39a41a385650575038601b801501b2148c6ba8e3318de1b9427e86e90dde43bc3b282271c4a3b941dd810321d638aa06dc0c7006e0d7461f40c78a02145c04940bf89aa133404940b3837e1a0425c87870eea1e6436785eb1fce0ef488c40a992c223ac4a790ff12bd028e3e28a0a814300547c040938a7e001c29c407f9b0e2d14722406180fe01840e0836f06e2001c4b18fdf0afa0b2c62d821512a2257c771849712b101fe00383eb18b624f4662895e80c30fbc475405186aa3e8a01bcd331a7e32f40288c3300c21c4403080511866081c01b8d1b008e1ba47808d3b0d5e0f4c1e78d36806f001c8d880371a4901860288c3300c200f2028c051077e34f2028cd1b00a23492030c2131a6600c469f8d3d1a36079c3768f311a4a413469b40519a6608a443c8d3b077634d428a805100a7161c0038fcc80a3105c8888d38803b014c03088fb00a227440e1801d0b12367433f91c101c2000c7dd87830e4a01fc19080a3057a3dec4eb89c7113600641b0861506a6166c2c58149039a17940c5407f803a014c03088fb00a227447dd87870f821c7c3c78783038616246ce867f238209b44e283630bda20444a183f91dea27d41758c2702321634292805b018e07dc092818b01b606b437d8339057d018600e858900a647041368d9d00a203841558913055601fc3ff867f0642028c15e8f7b123224248c880190292438c2de827b066a1e0c2e485cd0b16018412e405381c2072c029838080c3069c395405380a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2822008c011008228dc0768f7a808300dc52d8a61004e190201bc011006e1a54246849300823d9c48a40419492298c53085cf0cee06ec031804108062862020c317116500de0138a3714c2102c16d4011803200445318037146e038c0218a19061e01040f88a488083030c52d8041004e408c39987a50e721cbc36e82572156030c1d285c707ea296c07c84570871010e530801114c600640138037146e408c39c878b03de0c7440f8a5b1492115c23b8f1d04b22962020c47714b100de01b86bd006e004453180190642286453086d70912292201bc01114c6006452d867b14c207bc3c386cf0e3e1f0401b8321064e28644e982eb0bda46cc88640378022298c52d801914c207bc3c187250f0e1f0438f86cf0cf600dc50c82eb03e617b488681eb0a4601648d9824f13a500de0cb8f2c8023010452d801109162922008c04114b6298400c802701fe004450c8317008a1b3c39a87931ede28da008c04114b61a3453080370032010c64c8a371ad20042021c61f18a230bc82781a302c60a2a020ca610032009c25783c90082105c07f81210f0e1e3c367873b13ba28dc0228a190086120c52c4045862e0b92021c46306423cb42e18042808306cc21d80271492010450c807f0d9e479c3c4878f1de21cec4ee8a3706420af423f8c5f144e296448a804501a2018c06781731f8d01fe3c381208083177c02083170d9e1c7c3a882e4806f006401385fd1432298408c8317006e28dc3c987350d9e20a4524848b0c82296a01bc5fd1432199432e80191dfa298418b811907923ed452485df0c8d009e0ae8a5b004e007419186bd023a29840ae8a5b004e007419186bd146e258418e81bd023e316c45a81fb0a46294420a8246804f057452d8027092600647b78a370d1a28645308683006e187c4b0848b1492048c2e38646806f057452d802709263dbc51b900b14320074530857112c1009e013801d011a009c4b081bd14c619f40ae8a5b006e1234524830b143200740018a610bda176c2e780cb0ae203e445987bf032a016438e82eb184e07ac15b824b05be3b842554037804e2584531830b14320d8c0ae8a5b003201fc51b80e3006e19f486889150e6202d45048a610bda207c0c88a4904ee11dc0c5861314b101fe03f8026806f006450c802712c2298c1858a3721a21cd436781db14c1009e4b0819f0032057452d86bd146e286400b830f004e292407f803705ca07c44188577001203ac3668a6300461b64074847b1f06296480583a4804f057452d86bd146e0c3c00c802714a2115c039402782ba296c35e8a37036e29841f68a370d060c3c48a86a71e1a0ccc1af80271481067e0cf815d18d1067e0ae8a5b122a2864530819f091a29220cfc15d14b61af451b8961061e06f424d8a630cfa173c03188b2832f0adc16090cd144d057600e815d0616030c046415d94c2258400e815d0b0628620aeca6112c206fc25a815d032e28dc00e8893111e2a5c15e8f9b0032289c80e8a62832f0dbc06186a7063a05320aeca61003a057451b879f0a79057653091b5018712bc1b791371f52331400e8787032a1b3c3e0815d032e28646a882c10eda29440fd86a7029a030c07c82d6832f258425791371f521e1c36787c102ba00742c18a6082bb00741b7812506461a9c4b08a19065a016408385c702ba29820cac36f2016289c24d835114c5064e3ec90530505063e13c818d09cd061e237844516e505fe65d8cef083e33920b2c7d3065201ca010c02102af001c38b8025803a1624012815707de345a0abcc4318fa141463b402182ae05542f184bb1a1a11841f9841707a600820abc01705ea15042f184bb024a1f720aac01705e9054e14680f70109036e0a680da81e3053456b405581e201520a6c0b5121d04fe263801c82630dbc1e84129816a0e8a00dc01b09d1046e28082f6821f0b04180405588961f4402a410d8ade0a02084c0a721fe3eec29187831eba05bc12641039c76393c20c8e5481bf001c128400f96e21aaa004c10f0011002e08186a68013042408d830b01be0074007800b001203e4191881d00320434291800706ea036c073811f188e3c2c172410d803a0424004800f0016207408d830b01be000c01c80f9049607ac09485a1021a1a2c34883788253007408483230236037c0948374821b066400c801d06460c2c00185a10d161a4441c83f10656043446c8c63143904a607380df001e002c00480f9103a036c0cc86c68237042400e803905aa041a084c0df003a00e40048251048e001c28b811b021204a405a8211124a01cc05a801d000e037c1e480a3026218e45304131816a243c8f287870eea007418e83e30d6e28b45738a308253007401c824701be094400386a703f6046c5ea807282371184084c3ed003a00e4128800701be091c35381fb01ce07ac2918375023e159406d40df81be007401c807f048e07ec1288517000e1af4007800b001203e47bd90bd07020e0c7cd8019117e06c40c981950cba196c18282b7017e014c133834b0212118432487ab06d2242206fc0df0d1e196c0048039003a01fc12382510a2e084435e8f7b070223040c980090072007412382510a2e084405a8007001e002c08488cf02360d24169802b08c21eac0648794823709a426e8b0f0d31037e659801c80ff0c9c00e402b92322594531874b14c9) (ReplayFast.packedGroup 6 0x408c4fe856f011d023602383ed07c601ec041866f00020234191823906560394291827e811b011c1f683e300f60cac041866f0032281c0468a3512be285c51f80e50e721d8419b83bd0c45020e2f983ed01060cbc426408387c6020c048c07b07de00441f6866f146a28b42b6808f953228e2041c07b00320fbc00885f307da408c39a87390f821e2c8718a170432297203dc0010a3901b61f1889680d71a1c08f8a3880af14ac29789d480ab150422989ca80630204383917a80470fbc05a8966803706f408c813a801b000401183e1001a105c02a400d8002013c018802307c2420400d83b500ae0b84000804f001a008c1f083db21020e7402c859700d601b403d812d1e3a34548b58381002206c4041828d239e324a041cd2b19d60e5471b407b96e214a2036c07300ee01643cf8a9710fe00441d780190386473c4b18815028e063a035c073001a016403d871b00d601b203dc12d1e3a3454209847322d6066a036c7b911da0cc405382a509cd01ae0398077116a2f5202bc00100ab01dc109801100aa165c1c68e3d0b1e211a02ac04f00020562011c001009e008a018c001009e0f7c011cf0300ae14a200dc5210a2a14a2000c3ef0036009c05a83e300460d6c000852b238500061f7801b016a0fb40118925004e1a140a681bf09721e1c3a68059078e40841ce80310002081c0608141073e01540518a0b206e09bc6798e0b083e11d202ac2a3147228c430d83571421006e01880d50702006a023c3ef0021006e1f7801107de081c00083ed0062011c1f1801b007a2f5442b905b04721a14051805512c6290c8f281bf016202b43c18a531eba05bc0fa405589ae36ea023c4551c5d00c61f6801b007a084c10383ef01820c2c076801109e600c405c882d005e14ac0d98ced241a360a018c001007a03b41f6830b002e0fbc00880d30b5a0a4402c814d124a1a141d09037022611bc34e82ff092a04fa017c82d05c628d45a588811059008e81f803c800300f410980c101c200040118e3b0106023a011c001040e0fbc01382f907da118406a80d3007a01b41f1809100020fb424a8497027e135c1c083ef004e081c0428bd502a100060708207007a01b400d84f307da07740608031005e02d4000802307361d1c35a809b00f6098c21f846f024e117a011d1c700030fbc017802701c200c410380d501a600f4036806b003613cc1f6821301820004011807b01361acc378804723e1008e0ee802301ae03d43a14001816a00c40ee83ef01820e6c3a386b50136000403d816b0046042c07a84a902c212747b583d4805f00bc02a803d042621e46c0405581aa034c01e806d07c60154048c77d08990156103803d005e084c43c87f6805f038400d841700aa02440178e670832396a048c1dd007a034c06a80f5030e02441bb402f807a105c1f6845b003601b410980d301aa081c060894d020604442388083088e00bc3fb4055882e0384018820701aa034c01e806d00d6006c27981dd042603047a7811108e220740b5807b01321acc37881e51bea015433540e181c203a40718ce481d3081c1f780e91a22010c68740e9a38e0382071c417003600f403680d301aa05fc677811102f61064675818719d1038601e8213040e0fbc00880e110f20342070cccd199e163c66140d199ca34042c78d02811f390c6bc802f19c9006e01e806b00da035410383ef003619cc2d682d509a6004400c80d10bbe050c8cf80e11141006e06885d90bba3e1401e80d500da034c00d808e81c30bfc0a3408f8936038200dc03d040e2e5c035806d01a60354077824906ee038c04782fb0352006a071c15f0202080c1c240e18bbe044416b40d187da0344230803d01ee0f8c068806b040e0fbc06084cb076637d401380850a5608c2068c5e1086210ac38780d107da03dc00b803d040e01641f780e105e620e41958215087e26cc8b88df508de02d4234811302e617c2070c20721510346387803d01ee01ac069839d07da0f8c3be8be91e3a113c08980d11c6e03dc02c83ef02a601840a68bd5212d0346337805907de20e41958215212e473c3bb40cf8022324c146813d054a253c2c189f881971a142b785990306386a061c30b0b8e007409283270d4e036c49280c106e603cc04285df1495028627c880c8127140404980bf002e144408d84cb082e027428a871701420c2c2e381570a823fac008884f064e122406d808504de0caa050c50105aa448c05080072062067418440a18936125c224409d81c2001c0aa404b80964202046ca352046297a03fcf8b02e2435c6a440458882028487540438b1e009a019c8870065010651c80a306e215bc2b9401192c2004452880270082296c53085eb0086298c0228a490d2e20242e7814f0f0e28dc50c8775057a0d345138a590b7a121400c40458086298c0208a5b14c21a040088a510bd625840df888f008a28dc24b847d096a006452c87870f06184c0a5846b0d9e1dd43e0877b0f323bac3128a19057a289c2de827b04ba1434361404594c225840088a51004e2f92021c01114a229842f589610082296c0df8495090612d45248a590f0e1dd41a6404192c20044528802707da0f7c48a82b5148100460088960806f41b484b40118022245401b8a5b079229840df802700c6027486489f506160c7c3c48a1913a63bc445a80cf014e)) (q (ReplayFast.packedGroup 6 0x64a035c52b0cfe01ac3d987c917c101ae36086d506ce06347a940319f761e143d286d90f061c943c7867b06c24364866814916ba185439580950c7e169c0ec8111035e029401840338b1201aa009c013006504662a8809881df150407740e581ca007208bd1d702f9022e045808e819b0bc406641158a5612c2089c00d1be904461b280a7035903d62b48e8480e30c8c01d800101e2018c07a4001800201c201bc001006d043600087ee819f0004067404b8002012a005c0010015042e0008c92820f000414640e78002039a015c001005502a600080a8820700040b44101800205da07fc001033103de000887481eb000449640f380022292077c0010ae903b600088d681d300040e240e58002237a071c001119d0386000919081bb000445f40d98002212206bc0010d4d03560008d16802f005c23340d380020dd2065c001150d031600089208187000466040c180021aba05cc001041102de0008f24816b00041f940b380021ffa058c0010ff502be00088fe815b000448c40a38002244a050c00111d50266000890a8123000448b408f80022422046c01706b1021e0008904810b000449140838002240203dc00111dd01de000892a80db00044974055897a12fc25d800100ee0fac1ef8491091e122422484cb234201b402a8df480db112462d83870022233c2a882ad1be9018620b884680ab487435340478002420201bc1c5105a219405c8875030a479c3c48ef1006d010e2ab80b6805b3a5c67c8e9b1d1a369c5a284170976027c74a402387de01dc003824923ae011c1f78077000e0fac18c8df5000616842538675000e37d479b802d07de0714867908f17aa006442b884900860ae46f780a306ca008a023c3ef00ee001c124804d211e0fac00b81750fda1a4c8d583e1010e01d46fa81d50786136a021c2f3042a21ec72e401b83d2006c37784c50e5101062b587e0804712e43c286d90f0e1b3c03180d9004604e4062816c804f045408b86a4804748540c49156803718ec0504001804e010404980f70046006c1f68001003a3f2417640418046009c1f68fc90046317c00d800107de15040208164804f006c1f78541004e006c011830b01da007424a801b07da0fbc06084610df1010602186aa804f0b8400d8001043e00741f684610852008c1f68461082e117c62f801b07de0f8c14d87d300a9006e03d83ed207e19bc011800107de00440358047096e006c3c3895514721f0429581f31422009c8d48c50804f40fc013825307de004403d801907da19bc023801b12aa28e425b87870f821e0c392806b0a5607cc50880610be627f4065800104ca010405f86ab07c61cf2030c3230a5602cc3f58a310c9e37ec7968a1f056e2312023c3ef00220fb442b802f016a249200dc3ef0022009c129903f00460fb40008fa90f063d740238fc908be041c00d8bd50be637ec0fa80a3008207ac086401b87da3ea43c18f5d008e117c3c387c10e3e1b3c1f7801100f640fc3378cc5005e036c05a82a30262282c6fd801b13f1011e03d801907de00441f6903f0cde008c00080c1008e01cc017810701e602d42ef83d4808f0fbc008802704a640fc5ea85f301460a8c7b083e3007d010e1f18238804f008c7c28fd500f60fb481f866f07de004400c804717aa215c051904f096e15bc3c7873b00862a64013404380f60fb481f866f008e215c1f78011096e1e0c3ad80231f0a3f54051836517aa413c035801901b60a8c51c8a1f029201040218271035e3c6409a8a312242473a021c00118ce384c1dd806c808301ec00c903f07de004405182a3143e052451c83ed0cde010402180db10ae12dc3c1872517aa0c2c011845f08c23cb415b80610682185c23f82b080c30fb42308417096e1e1c3a6878306ca0004060827104aa06bc0998135239e0f1c1ce891f1016307a023d03f00f60fb433780231f0a3f5402083ef002201ac00c862d000200bc06d8925008647943c387830f1e1f04392873b008e0a8c4378a3910e610840598609188e171c27a8a310c9e179c2f48a11020e413c7968073143e0adc23081490682105c2a684c8808f01ac4fe8a0b06f60864098904f13f101061f7801100d60fb4020802f01b624948f280470c7a282a023c56f05463152020c857014615bc31087570081009e5148ba71471008e1f78011004e008c03d80f7003a0fb419583e3147e15b44e8852f146a10f47048940804f008c00e807b07de004400c81b9004e275c0238a3b025e2994506852d0619011e0ad8964804f008c00e807b0032438c3c7873b204603dc1f18090804740fc02383ed00c2008c03d801907c6023405a83ef004e0d6c06d8001010a163c04180c3020d02163b881408107011c1f78027016a0f8c1ad856d07da0184011807b003202340428001111a438c3c7873b0f0e1f043c182990b1e020c8fd85e504b902161f183ed008e01841f780db016a000403d8019004e008c1ad856d011a01f4047839f013227f45189077142203740424099816a0fbc01382a318c604a435b8a02811f438c3c286d90f061d6c64f889707ae318c1aa8189026e4562046d0e30f061d6c05a83ef01b60e7444b8c6302520c2c11c408387de018414c80db0046117c04281f3015e20f45084047808e02340418a3b12ca1904532408380f60064046808307da19bc871878f0e76) (ReplayFast.packedGroup 6 0x3faa015c2e1221200c48fc8011019a00ac24782e6805700cc01b80d90082215a009c6bd0a4600c415b80671362004c12986bd0a460044000856f1eda3d743d380111dee00aa009cbdb00220064000856f1e7a285c52e895f14ae052c038400d8022000c070810911c5001e001805102f20c1c7e64003801a011c026865900a2000c90e804900aa0404285910900c1000e008800d221200e407c8047016e0134024800700060154268867300620a941a18000800f013c0268659004a017c0038df51c7e33ac009852302ce380a02ac003023d009e43c80251c8a175c425400d801a1964028805903be0c9c017830b004d00be00880db0196039c08c852b0a75009e008802701d200ba013c0550976201a006c00d00aa0b82006c02705c21ac40068102804f016c0088f9b017201dc3168659004e01fc3768f3109da158c2a280b704ce23f202dc2e10b8e00c4008805b0216033406e82a51ef6000400c82bd0b7a022a02dc02705c21ac408940278cb2014412282e10cb2014412182450a46074c04e805500b6003402f906f0062018c00883af01520474000807d004d018e02f850101a6069408b405b8cb20144122807280af08f4028c0511ede00744a1803d13aa00ec02b80b51cbe018c09b91091a5901464a1805b13aa0c740de8011003a22045a540419f761e2c0864031806201ac02089fc80630144020803114e501064a78a0b00220414043403180620144035896a806300c4028804115162a14042807500ca270c35e8325012e29aa018c06b0062281a035c065243a270a028c06b00a227f2035ca0b129e0dbc066864080a301040188a0c808301947fb89c28063021c505803113fa0104320894e806300c40328a9713850106018806513862a5c0664031806226bc06b8095106620d403281c30cf614ac8648a990c061e242e685c90f5a230c2ca86e90c76078c6bb4031808200c40358051014901ae0188041038618b42a78a770a560b8c08a8603061601ac53c863b107e213a018c083141601ec4a7886310be27ec1a9803080f701ec040809f11ca0262041c2bd1416020c4a74041819a070c31684af00ca270c19381070022253c067886303de0af43c1878513f6234436c87a50081019610980648187070c0df80a080cb270c0618065010d030e0088a0b138614b400e803b03a102d602b803b18f501be50e896514be01bc532408380de27e2033c1110d31018e03380630022030c171808280ef0334012406d8022039c065825b01b501ae2e788c9118e03d44db405b8022007402d80e9007a037c01d89c900d62aac0368983096e0194810828f195a0e7444f87d280d7016c05a80770ede01ac4bf40b580b602d407480df0972386c3c386530f82203c3f5405b81f62724032805a81f700ec01e84bb01be32b2020c55900821cac091836c8063052433c803101f61b7a086c2a50ade1c343d887d9021a1662091c5e90bce1f82018cfbb0f0a1b640e1803101fa0172020c7250d0a2d7430a90cd21b209741a9872b07223dcc2d3804081eb048c2e880f4824714942b58fce81eb172c300864b01ea3f3a090c4bb0d5503be00e80ee823f0a5c066411d819a1af4067411b8a2e014c12081fb00220334083867f1fee1af415e8f7b01ba042c0458019128e0d4c0a4878303561b7a086c5231d89015e02b8010800f001c08640cf800e033a005c007001500460038010820f001c08340db800e036a073c00701cd00ae003802a8153001c0544103800e040a08cc0070231045e00383c481e7001c07940ef800e03ba088c007181d039600380e481bf001c0c040dd800e037206bc0071175034e0038512819b001c06b40cb800e034a062c0070959030600380ca816b001c4d940af800e0312052c00714e9027e003896c8133001c5364095800e26b2040c007115101ee00388a680eb001c5444071814e06ec0eb405f800e02d2025c0070676031436384ac8077001c2a040359c7612ec04f4025806a31f4012804b1cc100d6721800700b200941df8ec31cc2399404e84cf1cce396c20c8d85000e00ea012c007006a390c0128e6501261c0c6c2803b83921502012c0250aa500d67308e31004a31f472185531cca02743818d85045a21e2012ce61004a1d1c3798d2f1c86361401a809d1cce196437240359b0a34bc01a8e650cb2079a012c0071c8634bc7918e67013a39941df85a918fa105c20d83b91cb639345bd84bb075a0302003c0070076009202dc0af00ce01ea01dc0070079008e056808f06a20262003c023000e092c1cc80710047016c003817507d6008c185803b006d016e02f805b010201d463e8117034101d604a805f0102016c109858900ea02941de8e470d8a35ea052cc770d8a310a04ac08100b6017c61283bd022e339a044c5270d55020602d807180e2037a03ac05b022d01c61f5807080b70fac011807100460c2c1f5800700b646ac01b405b87c202dc1f58007042616242bc80750b76221c2da805b0fee2e1c230854d082e21e46ff405f80be0fac03880810b12001c1098e651ca6152c5c38d8281030fac0038ced00e3001c00191ab00e1017e01180de80b737d48d08902804f15bc0538365038612dc273862121fe03343c1878f00b6017c7ae8f6d0fb215340408027011202542844027850e06bc4d580270df902560538149028a))) (q (q (ReplayFast.packedGroup 5 0x4424001800b06460c9c0178c788017003400780112212090400d821306460c9c43c8417023200141568055019a002c00b848f01c500360078323064e000c00a81eb2212003200ac01b042600a483586ed1e621bbc3db86e90dea003c16a830b077e00b488480148037003c8848213005241ac3768f3105aa3a2c00d8e451a0a137c756401b867e1da2007c00705be024c001800f002244ec034400f801e001c16f809300060c8c193830b049607ac1df806d01ee12ec72f400f800e0b7c0498213000630c483586ed0e260c8c193824b002207ac068801b001e3ac200dc06d086200d2007c5230e4e38fc4a5826d001d00566fb8ed709f200a41098769018e18ec26184c50a8e152484485d30cfe0b32009c0a70156026a003c0070026084c00d40138426000c0bc8027043d001e028801f0a460adc00382cf05a20c8c1938015002200cc00980e701b601e40654015803e0084003c01f000e000c12381ff03f600ac16985010046424400a876b17a900ae00f82e1004e001c001824703f607f4015825f01d6002401280731c6e398c5ea863b0d7a3e6c037402b800e000c12381fb0d32044400f4027a2120274170401f80a2001c001825104960b440ff8503003e008e164808d025609844488626803f001c001824b03d6094416882cf064e45f4885806d129a009a006c06d1205001e003800d00370074001803b18ea3d7c02b40139e9e009a006c013000e0c9c19182cf05a20c2c01882b70036148c0068f4f003e0044079856f01da0a1200fc00705a2105c10980268037000c0444013800e0c9c19182cf05a20adc009841708c2006c291800d1291006e00185270241004e00383270646084c00182cf18620b4415b80130a46003401340138006149c63a889d0f5e09fc006858f0035003607880af018a01e449480c0800f000c003821f2212004a003c0070922001c7bd800d019a44240018247003e2dc47f5401f800e3dec00680cd00220b4c8848003093600c48fc8e3700e6008c0848856801b000c12381eb04a2148c0038f7b093600c4170809d002203342b78227014225544b287d90cfa3d743d390d2800f000c006801d000e0144170801f221208347f54013800e0b82006c00304a2091c28b800d0a021dac001800d04a20274123801316e200e2009c213000600341698c3103c21bb47988251048e145c2dc8501011a151404e82b7058200640668077044e13e44aa895303f2158a006c00304a200ac006811d00250036170910900563e6c35e8031057a000c12382510236003471b402b85c203e40018251048e145c0f5802b042215dc20b80ff0426012c0134039819a) (ReplayFast.packedGroup 4 0x6e0068009064601b40f58cd3005d003600a8009061612ec01b4009804e003400d807317aa02fc004401b802a00360138031001a036c06580110066442404e8523017e0024073874f00f1002601680e50012008c0d2801b021e09a2018c01101b22f5401a80cb01b600b41568031007228c466e803e806b009c29180350976215a01acbd501b2004401980411e7a00c42b6803e804f009c01a803b04a20164017800c8077009c01a8bd4804f0044013800d049207ac00880270066036408680a70d7e1c2c1b38962806323740184039916a00c201acc5b006100b613680cc805741bc01840298f3e00c2001c0032391009e13680b8804b000c8f84023a0b600c200fc0bd0061006e05d8030802f07fc018401580063602007c003188500360018d748017000c6e8400983f600c2003c0031b4900166e78003800a000c0059109043a0022002c007003a002c88480048017002c0048011000e0074001823d04562d14297890318ea0e5c72c400b800e00ea004c051000f00240018251048e145c003805305b10026006821310f2105c005800f0126044401280150f9a3ef40048f95090a2c5a00ac111082e000c8848461127e319402291db0fc5003e00191030bf1003600580250006326c68180c90052084c0f086f10d661b8c755400b801e)) (q (ReplayFast.packedGroup 2 0x4a002c003000a001e19380ee800b00440018f9b070619d410b84e3000e001452f806f008200a2003c217000e138a002c2170009001e008801500be0a94012802b002e014a002c005000e18ec005400380060074004800f00060352004c03d00070024006802d0036090412280550056007c0108f030005) (q (ReplayFast.packedGroup 1 0x28c04880c30d0a02c40598a971fee0af400c80ad011e03840f78615029209ec2de87830f0a062c8ce85590db217942f485ff00ba073402180fd0d5a) (ReplayFast.packedGroup 0 0xc00380010d7a000a000c0ef000600440028001005215bc1b283250142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28632 : (runProg 6 (evenMask 217) (s28632,get4 s28632 0) p28632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u86 := (R (R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94) u118 118)
  have good : Claims4 f s28632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3988 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z951,(R (R Z5320 u22 22) u86 86),Z951,Z951⟩,⟨Z2107,(R Z6654 u44 44),Z2107,Z2107⟩,⟨Z3086,(R (R Z7403 u88 88) u101 101),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4292 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1151,Z5491,Z1151,Z1151⟩,⟨(R u110 Z2381 110),(R Z6813 u44 44),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3270 63),(R Z7679 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4780,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1388,(R Z6051 u70 70),Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R (R Z6998 u70 70) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3515⟩,⟨⟨(R u15 Z727 15),(R Z5009 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6286 u118 118),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u127 Z2847 127),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R (R Z5355 u22 22) u86 86),Z977,Z977⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6714 u70 70) u82 82),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3162 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4340,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,Z5734,Z1190,Z1190⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6854 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R (R Z7736 u44 44) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z530 15),(R Z4811 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1421 90),(R Z6090 u70 70),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2636 113),(R Z7052 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R u79 Z749 79),(R (R Z5083 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1771 36),(R (R Z6394 u88 88) u118 118),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7240 u82 82) u94 94) u101 101),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5394 u22 22) u86 86),Z1005,Z1005⟩,⟨Z2217,(R Z6748 u82 82),Z2217,Z2217⟩,⟨(R Z3201 u46 46),(R (R Z7528 u88 88) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨(R u90 Z1262 90),Z5863,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2510 49),(R (R Z6896 u44 44) u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z7789 u44 44) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z591 u44 44),(R Z4917 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1473,Z6159,Z1473,Z1473⟩,⟨(R (R Z2698 u100 100) u124 124),Z7117,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3635⟩,⟨⟨(R u15 Z766 15),Z5183,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R Z6515 u44 44) u94 94),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R (R (R Z7267 u44 44) u82 82) u101 101),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩⟩,⟨⟨⟨Z158,(R (R Z4254 u22 22) u86 86),Z158,Z158⟩,⟨Z1064,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1064,Z1064⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6777 u118 118),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3251 127),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4720,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z6011 u44 44),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2536 113),(R Z6943 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6216 u44 44) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7180 u82 82) u101 101),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5245 u124 124),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6570 u101 101),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u90 Z3011 90),(R (R Z7315 u44 44) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R (R Z5324 u22 22) u86 86),Z964,Z964⟩,⟨Z2112,(R Z6667 u118 118),Z2112,Z2112⟩,⟨(R Z3096 u44 44),Z7425,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4298 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1167,Z5507,Z1167,Z1167⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6826,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3274 63),(R (R Z7688 u94 94) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4787 u22 22) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1393,(R (R Z6062 u70 70) u98 98),Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u15 Z732 15),(R (R Z5040 u76 76) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R Z6318 u101 101),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2859,(R (R Z7222 u44 44) u82 82),Z2859,Z2859⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4116 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R (R (R Z5361 u22 22) u86 86) u124 124),Z982,Z982⟩,⟨Z2166,(R (R Z6726 u44 44) u70 70),Z2166,Z2166⟩,⟨(R u127 Z3166 127),(R (R Z7504 u88 88) u101 101),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4359,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1200,Z5747,Z1200,Z1200⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6869 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R (R (R Z7743 u44 44) u98 98) u101 101),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),Z4852,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6098 u70 70),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u36 Z2661 36),(R Z7089 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R (R Z5087 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1785,(R Z6431 u44 44),Z1785,Z1785⟩,⟨(R u49 Z2926 49),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4189 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5400 u22 22) u86 86),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2229,(R (R Z6754 u82 82) u98 98),Z2229,Z2229⟩,⟨(R u63 Z3233 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z365,Z4551,Z365,Z365⟩,⟨(R u90 Z1268 90),(R Z5879 u70 70),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2524 49),(R (R (R Z6909 u70 70) u82 82) u101 101),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R (R Z7803 u44 44) u101 101),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),(R Z4930 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R (R Z6178 u82 82) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2705 49),(R Z7134 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3642⟩,⟨⟨(R u79 Z787 79),(R (R Z5197 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1891,(R (R Z6527 u94 94) u118 118),Z1891,Z1891⟩,⟨Z2966,(R (R Z7278 u44 44) u82 82),Z2966,Z2966⟩,Z3864⟩⟩,⟨⟨⟨Z162,(R (R Z4264 u22 22) u86 86),Z162,Z162⟩,⟨(R Z1074 u86 86),(R Z5441 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2315,Z6790,Z2315,Z2315⟩,⟨(R u127 Z3256 127),(R Z7568 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4733 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z6023 u118 118),Z1356,Z1356⟩,⟨(R u113 Z2540 113),(R (R Z6953 u70 70) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨Z669,(R Z4959 u76 76),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6225 u82 82) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2808 63),(R Z7187 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5265,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2066 104),Z6590,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3023 63),(R Z7338 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4052 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5341 u22 22) u86 86),Z969,Z969⟩,⟨Z2133,(R (R Z6683 u44 44) u118 118),Z2133,Z2133⟩,⟨(R u63 Z3126 63),(R Z7444 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4302 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5605,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6836 u94 94),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3298 127),(R Z7702 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4793 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1401,(R Z6067 u70 70),Z1401,Z1401⟩,⟨(R u113 Z2621 113),(R (R (R Z7029 u44 44) u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3546⟩,⟨⟨(R u15 Z741 15),(R (R Z5057 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6358 u88 88) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2874,(R Z7229 u82 82),Z2874,Z2874⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4128 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R Z5367 u22 22) u86 86),Z986,Z986⟩,⟨(R u110 Z2174 110),(R Z6731 u82 82),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3184,(R (R Z7510 u88 88) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z320 15),Z4428,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1204 u22 22),Z5819,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6877 u44 44),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3375,(R (R Z7760 u44 44) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z567,Z4878,Z567,Z567⟩,⟨Z1456,(R Z6114 u88 88),Z1456,Z1456⟩,⟨(R u36 Z2667 36),(R Z7094 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3614⟩,⟨⟨Z758,Z5116,Z758,Z758⟩,⟨(R Z1813 u100 100),Z6458,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z7254 u82 82) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5405 u22 22) u86 86),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2238,(R Z6761 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3239 63),(R (R (R Z7541 u44 44) u88 88) u101 101),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z379 u40 40),Z4648,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1318 90),Z5958,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2528 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R (R Z7835 u44 44) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1504,(R (R Z6194 u82 82) u98 98),Z1504,Z1504⟩,⟨(R u113 Z2739 113),(R (R Z7147 u44 44) u101 101),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3660⟩,⟨⟨(R Z810 u76 76),(R (R Z5204 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),(R (R Z6552 u44 44) u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2979,(R (R Z7286 u44 44) u82 82),Z2979,Z2979⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4270 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1132,Z5457,Z1132,Z1132⟩,⟨(R u110 Z2327 110),(R (R Z6795 u88 88) u94 94),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3261 127),(R (R Z7647 u44 44) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4744 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z6034 u70 70) u82 82),Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R (R Z6977 u44 44) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨Z683,(R Z4980 u76 76),Z683,Z683⟩,⟨Z1617,Z6242,Z1617,Z1617⟩,⟨(R u63 Z2821 63),(R (R Z7200 u82 82) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3716⟩,⟨⟨Z935,Z5287,Z935,Z935⟩,⟨(R u104 Z2076 104),(R Z6607 u101 101),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3036 63),(R Z7361 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5349 u22 22) u86 86),Z973,Z973⟩,⟨Z2144,(R Z6702 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7459 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1181,(R Z5648 u124 124),Z1181,Z1181⟩,⟨(R u110 Z2393 110),(R Z6845 u98 98),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3317,(R (R (R Z7725 u44 44) u94 94) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4798 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,(R Z6079 u70 70),Z1411,Z1411⟩,⟨(R u113 Z2632 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3559⟩,⟨⟨(R u79 Z745 79),(R (R Z5077 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1726 36),(R (R Z6370 u88 88) u101 101),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2884 u40 40),(R (R Z7236 u82 82) u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R (R (R Z5371 u22 22) u86 86) u124 124),Z990,Z990⟩,⟨(R Z2186 u98 98),Z6742,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3192,(R (R Z7522 u88 88) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z335 79),Z4456,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1248,Z5843,Z1248,Z1248⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6884 u70 70) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3393,(R Z7767 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u44 44),(R Z4901 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1466,(R Z6139 u101 101),Z1466,Z1466⟩,⟨(R (R Z2694 u100 100) u124 124),Z7112,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3618⟩,⟨⟨(R u15 Z762 15),Z5167,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1821 36),(R (R Z6494 u94 94) u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2947 113),(R Z7262 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩⟩,⟨⟨⟨Z141,Z4240,Z141,Z141⟩,⟨(R Z1045 u22 22),(R (R Z5409 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6767,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3247 63),(R Z7554 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5990 u98 98),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R Z7848 u44 44) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z6203 u82 82) u101 101),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2764,(R Z7166 u44 44),Z2764,Z2764⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5211,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R (R Z6564 u98 98) u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2998 90),(R Z7296 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4284 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1141,Z5463,Z1141,Z1141⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z6801 u44 44) u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3266 63),(R Z7655 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,Z4757,Z459,Z459⟩,⟨Z1376,(R Z6042 u70 70),Z1376,Z1376⟩,⟨(R u49 Z2548 49),(R (R Z6989 u70 70) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3501⟩,⟨⟨(R Z695 u46 46),(R (R Z4989 u76 76) u124 124),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1628,Z6270,Z1628,Z1628⟩,⟨(R u127 Z2837 127),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3722⟩,⟨⟨Z941,(R (R Z5314 u22 22) u86 86),Z941,Z941⟩,⟨Z2095,(R Z6618 u101 101),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R Z7395 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,(R (R Z5321 u22 22) u86 86),Z952,Z952⟩,⟨Z2108,(R Z6655 u44 44),Z2108,Z2108⟩,⟨(R Z3092 u44 44),(R (R Z7406 u44 44) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4294 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,(R Z5492 u124 124),Z1153,Z1153⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6819 u98 98),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3271 63),(R (R Z7680 u44 44) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4781,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1389,(R Z6054 u70 70),Z1389,Z1389⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z6999 u70 70) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3517⟩,⟨⟨(R u15 Z728 15),(R (R Z5010 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6289,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u127 Z2850 127),(R (R Z7212 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4104 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R (R Z5356 u22 22) u86 86),Z978,Z978⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6716 u70 70),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3163 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,Z4348,Z300,Z300⟩,⟨Z1191,Z5735,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R (R Z7739 u98 98) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),Z4812,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),(R Z6091 u70 70),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2647,(R Z7068 u88 88),Z2647,Z2647⟩,Z3579⟩,⟨⟨(R u79 Z750 79),(R (R Z5084 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1772 36),(R Z6398 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2912,(R (R Z7242 u82 82) u94 94),Z2912,Z2912⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1006,Z1006⟩,⟨Z2218,(R (R Z6750 u82 82) u88 88),Z2218,Z2218⟩,⟨(R u110 Z3209 110),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z354,(R Z4508 u124 124),Z354,Z354⟩,⟨(R u90 Z1264 90),(R Z5864 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7790 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R (R Z4921 u22 22) u76 76) u86 86),Z618,Z618⟩,⟨Z1493,(R Z6163 u118 118),Z1493,Z1493⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7129 u98 98) u101 101),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3637⟩,⟨⟨(R u15 Z767 15),(R (R Z5193 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 Z1841 36) u40 40),(R (R Z6516 u44 44) u94 94),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z7269 u82 82) u101 101),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4255 u22 22) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1070 u86 86),(R (R Z5416 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,(R Z6783 u98 98),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4724 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,(R Z6012 u44 44),Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3463⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6221 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7183 u44 44) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3688⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5261,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6571 u101 101),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3012 u124 124),(R Z7317 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R (R (R Z5325 u22 22) u86 86) u124 124),Z965,Z965⟩,⟨Z2121,Z6670,Z2121,Z2121⟩,⟨(R Z3097 u44 44),Z7431,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4299 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1168,(R Z5508 u124 124),Z1168,Z1168⟩,⟨(R u110 Z2386 110),(R (R Z6829 u94 94) u98 98),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3292 127),(R (R (R Z7692 u44 44) u94 94) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4788 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,(R (R Z6063 u70 70) u98 98),Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R Z7008 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R u15 Z734 15),(R Z5047 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,Z6338,Z1659,Z1659⟩,⟨Z2863,(R (R Z7225 u82 82) u118 118),Z2863,Z2863⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R Z5362 u22 22) u86 86),Z983,Z983⟩,⟨(R u110 Z2168 110),(R Z6728 u70 70),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3175,(R Z7506 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z314 15),Z4360,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1201,(R Z5748 u124 124),Z1201,Z1201⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6873,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R (R (R Z7746 u98 98) u101 101) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z556 79),Z4855,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z6099 u70 70),Z1447,Z1447⟩,⟨(R u36 Z2664 36),(R (R Z7090 u44 44) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3596⟩,⟨⟨(R u79 Z754 79),Z5091,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z6432 u44 44),Z1791,Z1791⟩,⟨(R u49 Z2927 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4190 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5401 u22 22) u86 86) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2230,(R Z6755 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R Z7536 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4628,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1274,(R Z5899 u88 88),Z1274,Z1274⟩,⟨(R u113 Z2525 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R (R Z7809 u44 44) u101 101),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4933 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z6189 u82 82) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2706 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3652⟩,⟨⟨(R u79 Z792 79),(R (R Z5200 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z6538 u98 98) u101 101),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2968,(R Z7282 u82 82),Z2968,Z2968⟩,Z3866⟩⟩,⟨⟨⟨Z173,(R (R Z4266 u22 22) u86 86),Z173,Z173⟩,⟨Z1075,Z5442,Z1075,Z1075⟩,⟨(R Z2318 u46 46),(R Z6791 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3257 127),(R (R Z7592 u44 44) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z6026,Z1362,Z1362⟩,⟨Z2541,(R (R (R Z6954 u44 44) u70 70) u88 88),Z2541,Z2541⟩,Z3489⟩,⟨⟨Z671,(R Z4962 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6227 u82 82) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z7188 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩,⟨⟨Z917,(R Z5266 u124 124),Z917,Z917⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6594 u118 118),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7354 u98 98) u101 101),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5345 u22 22) u86 86),Z970,Z970⟩,⟨Z2134,(R (R Z6684 u44 44) u118 118),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R (R Z7448 u44 44) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),(R (R Z4303 u22 22) u86 86),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R Z1177 u88 88),(R Z5606 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2390 110),(R Z6839 u98 98),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3299 127),(R (R (R Z7707 u44 44) u94 94) u101 101),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R (R Z4795 u22 22) u86 86),Z512,Z512⟩,⟨Z1402,(R (R Z6070 u70 70) u101 101),Z1402,Z1402⟩,⟨(R u113 Z2622 113),(R (R Z7030 u44 44) u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3547⟩,⟨⟨(R u79 Z742 79),(R (R Z5073 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6359 u88 88) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2880 u40 40),(R Z7232 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z987,(R (R Z5368 u22 22) u86 86),Z987,Z987⟩,⟨(R u110 Z2175 110),Z6736,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3186,(R Z7511 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z328 79),Z4440,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1205 u22 22),Z5824,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6881 u118 118),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3378,(R (R (R Z7761 u44 44) u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z568,Z4885,Z568,Z568⟩,⟨Z1457,(R Z6115 u88 88),Z1457,Z1457⟩,⟨Z2669,(R Z7108 u98 98),Z2669,Z2669⟩,Z3615⟩,⟨⟨(R u15 Z759 15),Z5144,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),(R Z6474 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2940 113),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1023,Z1023⟩,⟨Z2240,(R (R Z6762 u82 82) u118 118),Z2240,Z2240⟩,⟨(R u63 Z3241 63),(R (R Z7543 u88 88) u101 101),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4680,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1324 90),(R Z5962 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2529 113),(R (R Z6922 u70 70) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R Z7836 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R (R Z6195 u82 82) u98 98),Z1510,Z1510⟩,⟨(R u113 Z2744 113),(R Z7158 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5205 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z6558 u98 98),Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R (R Z7290 u82 82) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4271 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1133,Z5460,Z1133,Z1133⟩,⟨(R u110 Z2328 110),(R (R Z6796 u88 88) u98 98),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3263 127),(R Z7649 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4747 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1367,(R (R Z6035 u70 70) u82 82),Z1367,Z1367⟩,⟨(R u49 Z2545 49),(R Z6979 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨Z688,(R Z4986 u76 76),Z688,Z688⟩,⟨Z1620,(R Z6250 u94 94),Z1620,Z1620⟩,⟨(R u63 Z2824 63),(R Z7201 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3718⟩,⟨⟨Z938,(R Z5296 u124 124),Z938,Z938⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6610 u44 44) u101 101),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3037 63),(R Z7365 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4072 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R (R (R Z5350 u22 22) u86 86) u124 124),Z974,Z974⟩,⟨Z2145,(R Z6703 u118 118),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z7465 u101 101),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4310 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1187,(R Z5650 u124 124),Z1187,Z1187⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6846 u98 98) u118 118),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3318,(R (R Z7730 u94 94) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),Z4802,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,(R (R Z6082 u44 44) u70 70),Z1412,Z1412⟩,⟨(R u113 Z2633 113),(R Z7041 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R u79 Z746 79),(R (R Z5080 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R Z6378 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2885 u40 40),(R Z7237 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4144,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z994,(R (R Z5372 u22 22) u86 86),Z994,Z994⟩,⟨Z2189,(R Z6743 u44 44),Z2189,Z2189⟩,⟨Z3195,(R (R (R Z7523 u88 88) u98 98) u101 101),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),Z5847,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R (R Z6887 u70 70) u88 88),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3394,(R (R Z7768 u98 98) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1468,(R Z6150 u44 44),Z1468,Z1468⟩,⟨(R Z2695 u124 124),(R Z7113 u44 44),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3619⟩,⟨⟨(R u15 Z763 15),Z5168,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1822 36),(R Z6498 u94 94),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2952 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3849⟩⟩,⟨⟨⟨Z146,Z4244,Z146,Z146⟩,⟨(R Z1046 u22 22),(R (R Z5412 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6769 u98 98),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3248 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4696,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5998 u101 101),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2533 113),(R Z6934 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R Z7852 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6211 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2774 u38 38),(R (R Z7174 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5215,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2010 104),(R Z6566 u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3001 90),(R Z7308 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4286 u22 22) u86 86),Z194,Z194⟩,⟨Z1142,Z5481,Z1142,Z1142⟩,⟨(R u110 Z2377 110),(R Z6803 u88 88),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3267 63),(R (R Z7662 u44 44) u101 101),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,(R (R Z4768 u22 22) u86 86),Z460,Z460⟩,⟨Z1381,(R (R Z6046 u70 70) u88 88),Z1381,Z1381⟩,⟨(R u49 Z2549 49),(R (R Z6992 u70 70) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3503⟩,⟨⟨(R u110 Z704 110),(R Z4990 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1629,(R Z6274 u44 44),Z1629,Z1629⟩,⟨(R u127 Z2840 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨Z948,(R (R Z5315 u22 22) u86 86),Z948,Z948⟩,⟨Z2096,(R Z6619 u101 101),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z7397 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z3985 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4000,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z960,(R (R Z5322 u22 22) u86 86),Z960,Z960⟩,⟨Z2109,(R Z6656 u44 44),Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R Z7412 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4296 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,Z5505,Z1154,Z1154⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6823,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3272 63),(R Z7681 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4784 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1390,(R (R Z6058 u70 70) u94 94),Z1390,Z1390⟩,⟨Z2594,(R (R Z7000 u70 70) u98 98),Z2594,Z2594⟩,Z3521⟩,⟨⟨(R u15 Z730 15),(R Z5031 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),(R Z6294 u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2852 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z5359 u22 22) u86 86),Z980,Z980⟩,⟨(R u110 Z2163 110),(R (R Z6717 u70 70) u88 88),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u127 Z3164 127),(R (R Z7502 u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4356,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1192,(R Z5736 u124 124),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6858 u44 44) u101 101),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7740 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),Z4827,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,(R (R Z6094 u70 70) u118 118),Z1425,Z1425⟩,⟨Z2652,(R Z7083 u88 88),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u79 Z751 79),(R (R Z5085 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1773 36),(R Z6410 u98 98),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2920 49),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4184 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R (R Z5396 u22 22) u86 86),Z1016,Z1016⟩,⟨Z2219,(R Z6752 u82 82),Z2219,Z2219⟩,⟨(R u110 Z3215 110),(R (R Z7530 u88 88) u98 98),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z356,(R Z4548 u124 124),Z356,Z356⟩,⟨(R u90 Z1265 90),Z5865,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3415,(R Z7794 u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z619 15),(R Z4924 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R Z6170 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2700,(R Z7131 u98 98),Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u15 Z768 15),(R (R Z5195 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6522 u94 94),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2961,(R (R (R Z7270 u82 82) u101 101) u118 118),Z2961,Z2961⟩,Z3862⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4256 u22 22) u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1071 u86 86),(R (R (R Z5417 u22 22) u86 86) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2312,Z6784,Z2312,Z2312⟩,⟨(R u127 Z3253 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4728,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z6018,Z1343,Z1343⟩,⟨(R u113 Z2538 113),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7185 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R Z887 u22 22),Z5262,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2064 104),Z6578,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,(R Z7321 u94 94),Z3018,Z3018⟩,(R Z3898 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5326 u22 22) u86 86),Z966,Z966⟩,⟨Z2130,(R Z6680 u44 44),Z2130,Z2130⟩,⟨Z3124,(R Z7432 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4300 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,Z5601,Z1171,Z1171⟩,⟨(R u110 Z2387 110),(R Z6830 u94 94),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3293 127),(R (R Z7694 u94 94) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4791 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1399,(R (R Z6064 u70 70) u98 98),Z1399,Z1399⟩,⟨(R u49 Z2606 49),(R (R Z7013 u70 70) u101 101),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3542⟩,⟨⟨(R u15 Z735 15),(R (R Z5052 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6342 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2866,(R (R Z7227 u82 82) u94 94),Z2866,Z2866⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R Z5365 u22 22) u86 86),Z984,Z984⟩,⟨(R u110 Z2169 110),(R (R Z6729 u70 70) u118 118),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3177,(R (R Z7507 u44 44) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z315 15),(R Z4364 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1202,(R Z5750 u124 124),Z1202,Z1202⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6875 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R (R Z7747 u98 98) u101 101),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z557 79),Z4856,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R Z6102 u82 82),Z1452,Z1452⟩,⟨Z2665,(R Z7092 u88 88),Z2665,Z2665⟩,Z3602⟩,⟨⟨(R u79 Z755 79),Z5099,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z6438,Z1808,Z1808⟩,⟨(R u49 Z2929 49),(R (R (R Z7249 u82 82) u98 98) u101 101),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4191 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1020 u82 82),(R (R Z5402 u22 22) u86 86),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2236,(R (R Z6756 u82 82) u101 101),Z2236,Z2236⟩,⟨(R u63 Z3235 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4636,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1287,Z5943,Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R (R (R Z7810 u44 44) u101 101) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4935 u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z6190 u82 82) u94 94),Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z7139,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3654⟩,⟨⟨(R u79 Z793 79),(R (R Z5201 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R (R Z6539 u98 98) u101 101),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2976,(R (R Z7284 u44 44) u82 82),Z2976,Z2976⟩,Z3868⟩⟩,⟨⟨⟨Z179,(R (R Z4268 u22 22) u86 86),Z179,Z179⟩,⟨Z1129,Z5451,Z1129,Z1129⟩,⟨(R Z2319 u46 46),Z6792,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3259 127),(R (R Z7638 u44 44) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4738 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R Z6030 u70 70),Z1363,Z1363⟩,⟨(R u49 Z2542 49),(R (R Z6956 u70 70) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨Z676,(R Z4963 u76 76),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z7191 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩,⟨⟨Z922,Z5285,Z922,Z922⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6595 u118 118),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7357 u44 44) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R (R Z5346 u22 22) u86 86),Z971,Z971⟩,⟨Z2135,(R Z6686 u44 44),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R Z7451 u98 98) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z249,(R (R Z4304 u22 22) u86 86),Z249,Z249⟩,⟨(R Z1179 u88 88),Z5643,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6842 u98 98),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3300 127),(R (R Z7709 u94 94) u101 101),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4796 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1403,(R (R Z6071 u70 70) u101 101),Z1403,Z1403⟩,⟨(R u113 Z2623 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3551⟩,⟨⟨(R u79 Z743 79),(R (R Z5075 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6362 u88 88) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2882 u40 40),(R (R Z7233 u44 44) u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,(R (R Z5369 u22 22) u86 86),Z988,Z988⟩,⟨Z2178,(R Z6738 u98 98),Z2178,Z2178⟩,⟨Z3188,(R (R (R Z7512 u88 88) u94 94) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1208 u22 22),Z5828,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6882,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3380,(R (R Z7762 u44 44) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z573,Z4886,Z573,Z573⟩,⟨Z1464,(R Z6130 u98 98),Z1464,Z1464⟩,⟨Z2680,Z7109,Z2680,Z2680⟩,Z3616⟩,⟨⟨(R u15 Z760 15),(R Z5146 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R Z6476 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2943 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z5407 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2241,(R Z6763 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R (R Z7545 u88 88) u101 101),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4684,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1330 90),(R Z5974 u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2530 113),(R (R Z6927 u44 44) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R (R Z7846 u44 44) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z643,(R (R (R Z4941 u22 22) u76 76) u86 86),Z643,Z643⟩,⟨Z1516,(R (R Z6196 u82 82) u98 98),Z1516,Z1516⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z7164 u44 44),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5206 u22 22) u86 86) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R (R Z6562 u98 98) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u26 26),(R Z7291 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4272 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1135,Z5461,Z1135,Z1135⟩,⟨(R Z2347 u101 101),(R Z6797 u88 88),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3264,(R (R Z7650 u98 98) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4749 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z6038 u70 70),Z1369,Z1369⟩,⟨(R u49 Z2546 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R Z693 u46 46),(R Z4987 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1621,(R Z6254 u98 98),Z1621,Z1621⟩,⟨(R u63 Z2826 63),(R (R Z7203 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨Z939,Z5307,Z939,Z939⟩,⟨Z2083,(R (R Z6611 u44 44) u101 101),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7368 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4076 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z975,(R (R Z5351 u22 22) u86 86),Z975,Z975⟩,⟨Z2146,(R Z6711 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7482 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4312 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1188,Z5689,Z1188,Z1188⟩,⟨(R u110 Z2397 110),(R Z6847 u98 98),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3320,(R (R Z7733 u98 98) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z524 15),Z4806,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,(R (R Z6083 u44 44) u70 70),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R (R Z7045 u82 82) u101 101),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R Z5081 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R Z6384 u44 44) u88 88),Z1765,Z1765⟩,⟨(R u104 Z2891 104),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3810⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨Z995,(R (R Z5390 u22 22) u86 86),Z995,Z995⟩,⟨(R Z2212 u44 44),(R Z6746 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3198 u46 46),(R (R Z7525 u88 88) u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4464 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z5849,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6889 u70 70),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3395,(R (R Z7771 u44 44) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R Z589 u44 44),(R Z4908 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,(R Z6151 u44 44),Z1470,Z1470⟩,⟨(R Z2696 u100 100),Z7115,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3620⟩,⟨⟨(R u15 Z764 15),Z5174,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),(R (R Z6503 u94 94) u101 101),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2953 113),(R Z7264 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4248 u124 124),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1048 u22 22),(R (R (R Z5413 u22 22) u86 86) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6774 u44 44),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3249 127),(R Z7556 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4712,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5999 u101 101),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2534 113),(R Z6937 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,(R (R Z6214 u44 44) u82 82),Z1553,Z1553⟩,⟨(R Z2775 u22 22),(R Z7176 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3683⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5219,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2029 u101 101),(R Z6567 u98 98),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u90 Z3009 90),(R (R Z7309 u88 88) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4288 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5488,Z1145,Z1145⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6804 u88 88) u118 118),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3268 63),(R Z7664 u101 101),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z470,Z4769,Z470,Z470⟩,⟨Z1382,(R (R Z6047 u70 70) u88 88),Z1382,Z1382⟩,⟨(R u49 Z2550 49),(R (R (R Z6993 u70 70) u98 98) u101 101),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3505⟩,⟨⟨(R u110 Z710 110),(R Z4991 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1630,(R Z6276 u44 44),Z1630,Z1630⟩,⟨(R u127 Z2841 127),(R (R (R Z7207 u82 82) u88 88) u101 101),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩,⟨⟨Z949,(R (R Z5316 u22 22) u86 86),Z949,Z949⟩,⟨Z2104,(R (R Z6623 u101 101) u118 118),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R (R Z5323 u22 22) u86 86),Z961,Z961⟩,⟨Z2110,Z6662,Z2110,Z2110⟩,⟨(R Z3095 u44 44),(R Z7423 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4297 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1155,(R Z5506 u124 124),Z1155,Z1155⟩,⟨(R u110 Z2384 110),(R Z6824 u44 44),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3273 63),(R Z7685 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4786 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1392,(R (R Z6059 u70 70) u94 94),Z1392,Z1392⟩,⟨(R u49 Z2595 49),(R (R Z7004 u44 44) u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3524⟩,⟨⟨(R u15 Z731 15),(R Z5032 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6310 u98 98),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2855,(R (R Z7214 u82 82) u88 88),Z2855,Z2855⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R (R Z5360 u22 22) u86 86),Z981,Z981⟩,⟨Z2165,(R (R Z6721 u70 70) u98 98),Z2165,Z2165⟩,⟨(R u127 Z3165 127),(R Z7503 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4357,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1199,(R Z5745 u124 124),Z1199,Z1199⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6862 u101 101),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R (R Z7742 u98 98) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z551 79),(R Z4836 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1431 90),(R (R Z6095 u70 70) u118 118),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2658,(R (R Z7085 u88 88) u98 98),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1774 36),(R Z6430 u44 44),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2921 49),(R (R Z7245 u82 82) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5399 u22 22) u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2224,(R (R Z6753 u82 82) u94 94),Z2224,Z2224⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7531 u88 88) u101 101),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z359,Z4549,Z359,Z359⟩,⟨(R u90 Z1267 90),(R Z5869 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2519 49),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3417,Z7795,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z620 15),(R Z4926 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),(R Z6174 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2701 49),(R (R Z7132 u44 44) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3641⟩,⟨⟨(R u79 Z786 79),(R (R Z5196 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z6526 u94 94) u118 118),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2965,(R (R Z7271 u82 82) u101 101),Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4262 u22 22) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1072 u86 86),Z5436,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2313,(R Z6788 u44 44),Z2313,Z2313⟩,⟨(R u127 Z3254 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4732 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z6022 u118 118),Z1355,Z1355⟩,⟨(R u113 Z2539 113),(R (R Z6950 u70 70) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),(R Z4953 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,(R (R Z7186 u82 82) u118 118),Z2806,Z2806⟩,Z3701⟩,⟨⟨(R Z888 u26 26),Z5264,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2065 104),(R Z6584 u44 44),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3019 63),(R Z7332 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R (R Z5340 u22 22) u86 86),Z967,Z967⟩,⟨Z2131,(R (R Z6682 u44 44) u118 118),Z2131,Z2131⟩,⟨(R u63 Z3125 63),(R (R Z7439 u44 44) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4301 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z5604,Z1174,Z1174⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z6834 u44 44) u94 94),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3294 127),(R (R Z7700 u44 44) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4792 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1400,(R Z6066 u70 70),Z1400,Z1400⟩,⟨(R u49 Z2610 49),(R (R Z7028 u44 44) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3545⟩,⟨⟨(R u15 Z739 15),(R (R Z5054 u76 76) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2872,(R (R Z7228 u82 82) u98 98),Z2872,Z2872⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4126 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R (R Z5366 u22 22) u86 86),Z985,Z985⟩,⟨Z2172,(R Z6730 u70 70),Z2172,Z2172⟩,⟨Z3182,(R Z7509 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z318 15),Z4424,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1203 u22 22),Z5751,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2454,(R (R Z6876 u44 44) u118 118),Z2454,Z2454⟩,⟨Z3373,(R (R Z7754 u44 44) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R Z562 u76 76),(R Z4857 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1454,(R Z6103 u82 82),Z1454,Z1454⟩,⟨(R u36 Z2666 36),(R (R Z7093 u88 88) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3613⟩,⟨⟨(R u79 Z757 79),(R Z5100 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),(R Z6454 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2930 49),(R (R (R Z7252 u44 44) u82 82) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4192 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R (R Z5404 u22 22) u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2237,(R (R Z6759 u44 44) u82 82),Z2237,Z2237⟩,⟨(R u63 Z3237 63),(R (R Z7540 u88 88) u101 101),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4644 u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1317 90),(R Z5954 u70 70),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7815 u101 101) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1503,(R (R Z6191 u82 82) u94 94),Z1503,Z1503⟩,⟨(R u49 Z2719 49),(R Z7143 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3656⟩,⟨⟨(R u79 Z794 79),(R (R Z5202 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R (R Z6540 u98 98) u101 101),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2977,(R (R (R Z7285 u44 44) u82 82) u118 118),Z2977,Z2977⟩,Z3873⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4269 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,(R Z5452 u124 124),Z1130,Z1130⟩,⟨Z2321,(R Z6794 u88 88),Z2321,Z2321⟩,⟨(R u127 Z3260 127),(R Z7646 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4740 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z6031 u70 70),Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R (R Z6958 u70 70) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z677,(R (R Z4964 u76 76) u124 124),Z677,Z677⟩,⟨Z1606,(R Z6238 u88 88),Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R Z7199 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨Z934,Z5286,Z934,Z934⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6598,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3031 63),(R (R Z7360 u98 98) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R Z5348 u22 22) u86 86),Z972,Z972⟩,⟨Z2136,(R Z6688 u44 44),Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R Z7456 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z258,(R (R (R Z4306 u22 22) u86 86) u124 124),Z258,Z258⟩,⟨(R Z1180 u88 88),Z5647,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z6843 u44 44) u98 98),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R Z3316 u124 124),(R (R Z7724 u44 44) u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1404,(R Z6078 u70 70),Z1404,Z1404⟩,⟨(R u113 Z2624 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),(R (R Z5076 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6366 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2883 u40 40),(R Z7235 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R (R Z5370 u22 22) u86 86),Z989,Z989⟩,⟨(R u110 Z2181 110),(R Z6740 u101 101),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3190,(R (R (R Z7517 u44 44) u88 88) u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z334 79),Z4452,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z5839,Z1235,Z1235⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6883 u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3392,(R (R Z7766 u98 98) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z579,Z4894,Z579,Z579⟩,⟨Z1465,Z6134,Z1465,Z1465⟩,⟨Z2686,(R Z7110 u101 101),Z2686,Z2686⟩,Z3617⟩,⟨⟨(R u15 Z761 15),Z5147,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z6482,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R (R Z5408 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2269,(R Z6765 u88 88),Z2269,Z2269⟩,⟨(R u63 Z3245 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4688 u124 124),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5982,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3446,(R Z7847 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6198 u82 82),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2755,(R (R Z7165 u44 44) u118 118),Z2755,Z2755⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5207 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z6563 u98 98) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u26 26),(R (R Z7292 u82 82) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4282 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1136,(R Z5462 u124 124),Z1136,Z1136⟩,⟨(R u110 Z2375 110),(R (R Z6798 u88 88) u101 101),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3265 63),(R Z7651 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4752 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z6039 u70 70),Z1375,Z1375⟩,⟨(R u49 Z2547 49),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨(R Z694 u46 46),(R Z4988 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1627,(R Z6262 u101 101),Z1627,Z1627⟩,⟨(R u127 Z2834 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3721⟩,⟨⟨Z940,(R Z5308 u124 124),Z940,Z940⟩,⟨Z2084,(R (R Z6612 u44 44) u101 101),Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z7389 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4080 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5352 u22 22) u86 86),Z976,Z976⟩,⟨Z2156,(R Z6713 u70 70),Z2156,Z2156⟩,⟨(R u127 Z3154 127),(R Z7486 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4320,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1189,(R Z5730 u124 124),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6851 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R Z7735 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z529 15),Z4810,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1414,(R (R Z6084 u44 44) u70 70),Z1414,Z1414⟩,⟨(R u113 Z2635 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R (R Z5082 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1770 36),(R Z6390 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u104 Z2902 104),(R (R Z7239 u82 82) u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4168,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R (R Z5393 u22 22) u86 86),Z1004,Z1004⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3200 u46 46),(R (R (R Z7526 u44 44) u88 88) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z346 79),Z4468,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z5853,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R (R Z6891 u70 70) u98 98),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3397,(R Z7788 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R Z590 u44 44),(R Z4910 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1471,(R Z6152 u44 44),Z1471,Z1471⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7116 u118 118),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3632⟩,⟨⟨(R u15 Z765 15),Z5179,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1834 36),(R (R Z6514 u44 44) u94 94),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2955 113),(R (R Z7266 u82 82) u101 101),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩⟩,⟨⟨⟨Z152,(R (R Z4253 u22 22) u86 86),Z152,Z152⟩,⟨Z1063,(R (R Z5414 u22 22) u86 86),Z1063,Z1063⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6776,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3250 127),(R (R Z7558 u44 44) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4716 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z6010 u44 44),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6941 u44 44) u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6215 u44 44) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7177 u82 82) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5236,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6568 u98 98),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u90 Z3010 90),(R (R Z7310 u88 88) u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4290 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1148,Z5490,Z1148,Z1148⟩,⟨(R u110 Z2380 110),Z6806,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3269 63),Z7677,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z472,Z4773,Z472,Z472⟩,⟨Z1383,(R Z6050 u70 70),Z1383,Z1383⟩,⟨(R u49 Z2551 49),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3510⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5008 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1631,Z6283,Z1631,Z1631⟩,⟨(R u127 Z2846 127),(R (R Z7209 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩,⟨⟨Z950,(R (R Z5319 u22 22) u86 86),Z950,Z950⟩,⟨Z2105,(R Z6627 u101 101),Z2105,Z2105⟩,⟨Z3075,(R (R Z7401 u88 88) u98 98),Z3075,Z3075⟩,(R (R Z3987 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28632 ok28632)
