import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14631067738) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 105558754000960) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398212635) (lf 882786895388770324) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248788669) (lf 129756868477016) (lf 17248788669) (lf 17248788669))) (node (node (lf 10134659219) (lf 10469212176) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 860280997248581652) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 972875381952888868) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 103914654638221) (lf 963856087936303132) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291179273090748661770) (lf 1826872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639371844329750628) (lf 846774590507515954) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162443)) (node (node (lf 1400875) (lf 13690896460) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 120959097700444) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 882808888037507132) (lf 136905641320629) (lf 136905641320629)) (lf 3309941))) (node (node (node (lf 2483134469) (lf 918841538447507508) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 117653516222536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 8707664924895688933396) (lf 51133398294605) (lf 51133398294605)) (lf 974959)) (node (node (lf 10537312403) (lf 864790088797028368) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705568800) (lf 1098983322371915796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 972885277557686308) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 221199) (lf 136351119769646) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 14966882372) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 9002902918560800620594) (lf 7584211023) (lf 7584211023)) (lf 3359063)) (node (node (lf 61026049810471) (lf 131955757547606) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672078421) (lf 1098955282677268492) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 108864805060676) (lf 16577880279) (lf 16577880279)) (lf 117660831105059))) (node (node (node (lf 13624270987) (lf 117660831105096) (lf 13624270987) (lf 13624270987)) (node (lf 67624059232307) (lf 8855419053356566134862) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890863261) (lf 8117450179329202356244) (lf 123709890863261) (lf 123709890863261)) (lf 1958079)) (node (node (lf 1777813) (lf 1008926169741606928) (lf 1777813) (lf 1777813)) (node (lf 46734412128261) (lf 860285396771553322) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 972892974139195428) (lf 7986798631) (lf 7986798631)) (lf 3424567)) (node (node (lf 1564815) (lf 112162400469046) (lf 1564815) (lf 1564815)) (node (lf 130306960629957) (lf 1004421477716131914) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200723048) (lf 891820483057057848) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375457)) (node (node (lf 92487031301390908245950482) (lf 7084369478396991160372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 76972793724940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 8117540277710028996676) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 13087506460))) (node (node (node (lf 1171471) (lf 117660831105108) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 122604942196748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 945837292588253204) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17248952545)) (node (node (lf 8043618171440365453450) (lf 810733700471226396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117661570228418) (lf 14966734898) (lf 117661570228418) (lf 117661570228418)) (node (lf 7315742795) (lf 14093533222) (lf 7315742795) (lf 7315742795)) (lf 3522881)) (node (node (lf 303139) (lf 113262583201856) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 15838576703) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 14496235576) (lf 16443662547) (lf 16443662547)) (lf 3195245)) (node (node (lf 64325255864371) (lf 1080962874132299828) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 7969903243938975268876) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 118760812511306) (lf 16846315739) (lf 16846315739)) (lf 12080144436)))) (node (node (node (node (lf 90119) (lf 16107462768) (lf 90119) (lf 90119)) (node (lf 134702859460757) (lf 927847081992372288) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510733439179) (lf 972858889278357524) (lf 121510733439179) (lf 121510733439179)) (node (lf 15906611389) (lf 134155183489116) (lf 15906611389) (lf 15906611389))) (node (node (lf 12013723795) (lf 12080021520) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 1004406080929234964) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 103358120001572) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 121508719730837) (lf 1116978477548601372) (lf 121508719730837) (lf 121508719730837)) (node (lf 129206509478091) (lf 120959097602104) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639371844329701452) (lf 972875381952938034) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3359055)) (node (node (lf 10994736881380117200906) (lf 131955086458956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 666609713080860684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 891816087292264508) (lf 136905641205941) (lf 136905641205941)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 927848737836482614) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161174) (lf 1008923970718318664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555767837) (lf 945837291111645204) (lf 53332555767837) (lf 53332555767837)) (lf 2105591)) (node (node (lf 1237015) (lf 100061195714576) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 122608163455012) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 13288128548) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 1319067) (lf 12080185396) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 1004421477313478724) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 120958225186866) (lf 16175194343) (lf 16175194343)) (lf 3277145)) (node (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610133) (lf 7969759128750899150860) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 8707773037675025088580) (lf 16577650871) (lf 16577650871)) (lf 107214061027344))) (node (node (node (lf 7453250302387237781643) (lf 112155823800355) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 67623924883483) (lf 1117010363385823316) (lf 67623924883483) (lf 67623924883483)) (node (lf 1826911) (lf 7969885233938512265236) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 12819185706) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135255904018630) (lf 1098997064119549988) (lf 135255904018630) (lf 135255904018630)) (lf 3359035)) (node (node (lf 2214830097) (lf 123157516910646) (lf 2214830097) (lf 2214830097)) (node (lf 1062970472097464516) (lf 1099000918181838922) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663541484) (lf 972885277557686328) (lf 140753663541484) (lf 140753663541484)) (lf 3490145)) (node (node (lf 102816485367955) (lf 837768492375031860) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 7969840193544191967244) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284696) (lf 9003002007648207601732) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 918841536836894748))) (node (node (node (lf 11745222795) (lf 123158389325908) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 909832137485139980) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 9002983966861419020308) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3187075)) (node (node (lf 51129237020685) (lf 8264979100320919928860) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 1062954527366152242) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846266603) (lf 15838576678) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 1400995) (lf 123158187999296) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 16376127604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 16375513144) (lf 16846315731) (lf 16846315731)) (lf 3342701)) (node (node (lf 29140480991253) (lf 100061195862070) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 115458116829196) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 134153975529546) (lf 16846119099) (lf 16846119099)) (lf 13087752250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152566751380) (lf 1116998268757901376) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675210) (lf 9932423188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058959399813308) (lf 8117540285406610391122) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 14161436819) (lf 589840) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 12819005460) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 129749620293668) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 102266258800686) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410416439435) (lf 12819333180) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177957) (lf 1098976173398360114) (lf 16175177957) (lf 16175177957)) (lf 3490127)) (node (node (lf 129205167022219) (lf 136353267253326) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972369429) (lf 666609717644263436) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 120958896275516) (lf 8121147495) (lf 8121147495)) (lf 3416479))) (node (node (node (lf 2885787659) (lf 1116992774085738550) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 927853679062138956) (lf 66524816023607) (lf 66524816023607)) (node (lf 105180088500219139439820828) (lf 1062930883168108564) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2056439)) (node (node (lf 1761431) (lf 1008911876090232848) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 1826852) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 13556596772) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 1826977) (lf 117659824472116) (lf 1826977) (lf 1826977)) (node (lf 59929625468941) (lf 1099000917779185732) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 972875383026942002) (lf 16040911055) (lf 16040911055)) (lf 3490139)) (node (node (lf 1974447) (lf 6715425586424339398702) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 97865930522636) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393785) (lf 120959433146436) (lf 66528440393785) (lf 66528440393785)) (lf 112163272884240))) (node (node (node (lf 9887797105876965343236) (lf 1008918479804039244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916399648939) (lf 1080987063388209236) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 115458653700116) (lf 778319) (lf 778319)) (lf 8657838145)) (node (node (lf 10537361547) (lf 113260167282716) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 105014769811498) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1099008059235991588) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244349)) (node (node (lf 6509830161) (lf 12482838586) (lf 6509830161) (lf 6509830161)) (node (lf 8707854107422429315212) (lf 14497079384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1098986069003108408) (lf 7852679219) (lf 7852679219)) (lf 3195235)) (node (node (lf 8929061901273753084066) (lf 8265006135112823734324) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 107761535320076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200477912) (lf 115462009143366) (lf 140754200477912) (lf 140754200477912)) (lf 963877533110681628))) (node (node (node (lf 149534722342924) (lf 1080981571400237142) (lf 149534722342924) (lf 149534722342924)) (node (lf 35738221977629) (lf 945860934504169484) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564909216) (lf 311332) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 8265006121918684200988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477229061188665412) (lf 107764957872184) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16040943787) (lf 11408965674) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 1315106069256880132) (lf 13825065032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026200147) (lf 1004421478253002834) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528305913909) (lf 1098997064119550008) (lf 66528305913909) (lf 66528305913909)) (lf 3457393)) (node (node (lf 33538930286613) (lf 1008906378532257846) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438565960) (lf 129751768203276) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846266589) (lf 9003074068540780544074) (lf 16846266589) (lf 16846266589)) (lf 1597512)))) (node (node (node (node (lf 1335443) (lf 963877534318641198) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 112155823800392) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 97866467393556) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 990910672257384536) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931262867980292) (lf 15033171984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581121) (lf 972882532805312532) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 891820483057057828) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 270359) (lf 113261375242286) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 1004413780731969604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 107764085456946) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3227987)) (node (node (lf 1053944578863022218) (lf 16107044948) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 882782497342259212) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 9002956967253887303740) (lf 16712130803) (lf 16712130803)) (lf 3441023))) (node (node (node (lf 10403029131) (lf 105564055601216) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058732695604) (lf 8265105227498765598796) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14832853197) (lf 7305793440084505690132) (lf 14832853197) (lf 14832853197)) (lf 2023663)) (node (node (lf 14563860629) (lf 981897974504865808) (lf 14563860629) (lf 14563860629)) (node (lf 1728707) (lf 122608700391462) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 14764703780) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 1826971) (lf 136351522422836) (lf 1826971) (lf 1826971)) (node (lf 112713566560397) (lf 1004423676470984774) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 972880879511109688) (lf 62129856946281) (lf 62129856946281)) (lf 3277149)) (node (node (lf 32439284441139) (lf 9150404811357684154414) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106488855) (lf 909804095509299212) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 7969939303522319876164) (lf 66528306077753) (lf 66528306077753)) (lf 119859854393360))) (node (node (node (lf 112160656171146) (lf 981897979403911246) (lf 112160656171146) (lf 112160656171146)) (node (lf 138001394393259) (lf 122604942032908) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 129752305074196) (lf 1827023) (lf 1827023)) (lf 2105537)) (node (node (lf 14698111123) (lf 123155772080156) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 882810542271004722) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 458790) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408193)) (node (node (lf 15100813469) (lf 131953878499386) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339946054) (lf 14967079004) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 13556596792) (lf 7718199347) (lf 7718199347)) (lf 3178857)) (node (node (lf 1482805) (lf 1008905279020531764) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9002893890470824935436) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 129755660517446) (lf 2056435) (lf 2056435)) (lf 1080971123422527516))) (node (node (node (lf 1204243) (lf 1080983770423492698) (lf 1204243) (lf 1204243)) (node (lf 12953559227) (lf 1062972117002059788) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 846774590507466788) (lf 876647) (lf 876647)) (lf 3375377)) (node (node (lf 103914386186381) (lf 918820091528314908) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081294923) (lf 122609103093816) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 118758665027626) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293511)) (node (node (lf 56628540137479) (lf 15033172040) (lf 56628540137479) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 1099000918718709842) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 1099008059235991608) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3424627)) (node (node (lf 64325255864341) (lf 8265006138411358617658) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354476007638) (lf 972854492306014220) (lf 136354476007638) (lf 136354476007638)) (node (lf 17248985309) (lf 129756465823826) (lf 17248985309) (lf 17248985309)) (lf 13826023502))))) (node (node (node (node (node (lf 90117) (lf 14631329882) (lf 90117) (lf 90117)) (node (lf 103915996995733) (lf 1008911876090298432) (lf 103915996995733) (lf 103915996995733)) (node (lf 104575551798932480008470554) (lf 891794094777729044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16443613405) (lf 134154915053656) (lf 16443613405) (lf 16443613405))) (node (node (lf 10403094675) (lf 864776894657298448) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 860285395295158292) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 97863514603556) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 121506840682637) (lf 981870486714220572) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233316286277107722) (lf 122609640030264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749317144652) (lf 891810587452309554) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3244363)) (node (node (lf 32438747488267) (lf 117661435084876) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 1062970471157170268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662517) (lf 9002893916859104002108) (lf 16443662517) (lf 16443662517)) (lf 3342709))) (node (node (node (lf 4630618117) (lf 864791194952532022) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418967) (lf 119852807913544) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 846758097833099284) (lf 51133398294557) (lf 51133398294557)) (lf 909407)) (node (node (lf 12147925139) (lf 98960878764048) (lf 12147925139) (lf 12147925139)) (node (lf 12953559201) (lf 1099000914557960212) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 107759119400996) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 188431) (lf 100067638165556) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 945863686705791044) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 111062620389426) (lf 7584210991) (lf 7584210991)) (lf 3408215)) (node (node (lf 11142328850567594852366) (lf 136353804124246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076821) (lf 846753699786440716) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 111063828348996) (lf 16577880247) (lf 16577880247)) (lf 107212852920336))) (node (node (node (lf 11476885643) (lf 123158389325896) (lf 11476885643) (lf 11476885643)) (node (lf 67624059232299) (lf 8855446074954330406990) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101304989) (lf 882786897804951572) (lf 15101304989) (lf 15101304989)) (lf 9445859000902036996286)) (node (node (lf 1777825) (lf 95667980976156) (lf 1777825) (lf 1777825)) (node (lf 97926681115943860034904130) (lf 105014769418282) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1098993765584617508) (lf 6912794663) (lf 6912794663)) (lf 3178809)) (node (node (lf 1826959) (lf 113261912113206) (lf 1826959) (lf 1826959)) (node (lf 121509793800333) (lf 1004423676739420234) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200706664) (lf 909834881834975288) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408225)) (node (node (lf 92487031319405306755432466) (lf 819754093060210740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 1062926485121597452) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 8707836088069808390212) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 878297595318222876))) (node (node (node (lf 3154255887) (lf 119857706909780) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 882810539720867852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 9002956945263654748180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248952513)) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 126457663250626) (lf 1004421476105519154) (lf 126457663250626) (lf 126457663250626)) (node (lf 7315742763) (lf 14496235558) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 319523) (lf 12885590080) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 15839256684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 14764703800) (lf 16443662515) (lf 16443662515)) (lf 3244397)) (node (node (lf 33538661834789) (lf 864791188845625398) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769431) (lf 8117477196528920117260) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 120959835799626) (lf 16846315707) (lf 16846315707)) (lf 13087703092)))) (node (node (node (node (lf 155655) (lf 16107724912) (lf 155655) (lf 155655)) (node (lf 103366241173652) (lf 963875879145603136) (lf 103366241173652) (lf 103366241173652)) (node (lf 138003542139091) (lf 81370840072212) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058959936815324) (lf 15838576744) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14161207443) (lf 12214255632) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 458788) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 121508719730829) (lf 8265123215508996046876) (lf 121508719730829) (lf 121508719730829)) (node (lf 113813212455051) (lf 12818645048) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177963) (lf 990889780730855474) (lf 16175177963) (lf 16175177963)) (lf 3408207)) (node (node (lf 102816082649227) (lf 136353133035596) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076883) (lf 666609714423037964) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443547829) (lf 111063291478076) (lf 16443547829) (lf 16443547829)) (lf 3539321))) (node (node (node (lf 2617368583) (lf 107214598209590) (lf 2617368583) (lf 2617368583)) (node (lf 135252682399894) (lf 1117010363385823304) (lf 135252682399894) (lf 135252682399894)) (node (lf 53332555702301) (lf 972858889278521364) (lf 53332555702301) (lf 53332555702301)) (lf 2105583)) (node (node (lf 5838921751) (lf 1116992771199516688) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 107764957872164) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 972886377069330468) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 1319063) (lf 112162266251316) (lf 1319063) (lf 1319063)) (node (lf 59929625468997) (lf 1004423676336767044) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 11946229810) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 16040452239) (lf 131956428636256) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045637) (lf 801717703244398604) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 9002920942854914785348) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107214463729680))) (node (node (node (lf 1155085) (lf 112163272949836) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 1008926169741606996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 891794097059708948) (lf 794719) (lf 794719)) (lf 8658034753)) (node (node (lf 6107144219) (lf 105563585773596) (lf 6107144219) (lf 6107144219)) (node (lf 13691822274) (lf 11409285162) (lf 13691822274) (lf 13691822274)) (node (lf 66528037642343) (lf 1062970465587003428) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 4362346525) (lf 131953610063926) (lf 4362346525) (lf 4362346525)) (node (lf 990904631520952460) (lf 14094426194) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 990899676335603768) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 102816619585683) (lf 8264979113515059462196) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 846753702739410956) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477940) (lf 1062957271447568452) (lf 140754200477940) (lf 140754200477940)) (lf 927831143905607708))) (node (node (node (lf 13892706443) (lf 131954482479188) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 12818939916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714764448) (lf 9003001981259928535060) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3219847)) (node (node (lf 51131384569877) (lf 864776895194464284) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 1098983324385181746) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 16375513126) (lf 15906726091) (lf 15906726091)) (lf 3260741)) (node (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 16375513183) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 972892974139195448) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 64324987412517) (lf 1008906378532159542) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426865737) (lf 118756651761676) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846332141) (lf 8117540281008563880010) (lf 16846332141) (lf 16846332141)) (lf 12886237248)))) (node (node (node (node (lf 1204363) (lf 918841538044854318) (lf 1204363) (lf 1204363)) (node (lf 134153036538004) (lf 8265123235300205346880) (lf 134153036538004) (lf 134153036538004)) (node (lf 9224371956933029675162) (lf 6567806583544469602324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1126034063100707004) (lf 9002984000946279481426) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 7748434236364146507923) (lf 13690830864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 9932890132) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 134148203675684) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 105564793733166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478226456770) (lf 12617244732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057823949) (lf 103366038880306) (lf 132507057823949) (lf 132507057823949)) (lf 3539279)) (node (node (lf 837765199679471754) (lf 14362001492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 9002677717688710758412) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 12617318460) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 5033271307) (lf 864793393975787578) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023605) (lf 963882476215369804) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977997) (lf 1098959680723943444) (lf 123709890977997) (lf 123709890977997)) (lf 2056431)) (node (node (lf 12282159251) (lf 1116998268757737488) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 122610042732580) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1062960569982205988) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 1269911) (lf 119858847760436) (lf 1269911) (lf 1269911)) (node (lf 12249124504285601153092) (lf 13288333382) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 9002983983354093436978) (lf 16040911023) (lf 16040911023)) (lf 3539291)) (node (node (lf 1974465) (lf 7084360467899201519662) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632852) (lf 7969795157547918180364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295481) (lf 13154189380) (lf 66528440295481) (lf 66528440295481)) (lf 113262784528400))) (node (node (node (lf 9887797112474035109892) (lf 1080976073842098252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916399648923) (lf 1117015860944044116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 118757188632596) (lf 1843423) (lf 1843423)) (lf 2105593)) (node (node (lf 12550643867) (lf 10469670940) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1098983323848310826) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 11408850982) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277117)) (node (node (lf 6510092321) (lf 112162668904506) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097415308) (lf 14496292952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986896979) (lf 13288128568) (lf 7986896979) (lf 7986896979)) (lf 3228003)) (node (node (lf 8929043885775664726162) (lf 918833285130944564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 7969876222341210996748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200461528) (lf 118760544075846) (lf 140754200461528) (lf 140754200461528)) (lf 981874339434151964))) (node (node (node (lf 1224996691971784716) (lf 1117010368419266646) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1423171021246464028) (lf 1004418175020449804) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 843877) (lf 909820588183601188) (lf 843877) (lf 843877)) (lf 3383707)) (node (node (lf 86322065875085) (lf 85767544700956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477237858288345158) (lf 122608700391480) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 16846250187) (lf 103365502009386) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 10773348927598900822020) (lf 688200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026216531) (lf 1004423677276291154) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316500) (lf 1098999263142838328) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3482023)) (node (node (lf 64325524332597) (lf 1116992771199762486) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101272279) (lf 134149814779916) (lf 15101272279) (lf 15101272279)) (node (lf 16846266557) (lf 118761349382226) (lf 16846266557) (lf 16846266557)) (lf 13691543628)))) (node (node (node (node (lf 1597587) (lf 981891932828155950) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 963882476215304264) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 7748434233061047418900) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 8707854113463434182744) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046450943836164) (lf 16107044880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806208975238779568160) (lf 990896931314827284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 909834881834975268) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 270351) (lf 11677630510) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 13153894463) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 8707746006181656166450) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 8633913991695749628042) (lf 16643981396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 909804095509135372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 972880880585080892) (lf 16712130791) (lf 16712130791)) (lf 3473791))) (node (node (node (lf 11476770955) (lf 1116998271643877440) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 8265123241897275113548) (lf 1531963) (lf 1531963)) (node (lf 121510733389981) (lf 107762072190996) (lf 121510733389981) (lf 121510733389981)) (lf 2023647)) (node (node (lf 1777815) (lf 1008919572671741968) (lf 1777815) (lf 1777815)) (node (lf 1613893) (lf 1564710) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 852004) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 1237135) (lf 102266795671606) (lf 1237135) (lf 1237135)) (node (lf 130306960629963) (lf 13556768842) (lf 130306960629963) (lf 130306960629963)) (node (lf 70926084186217) (lf 990895278289027128) (lf 70926084186217) (lf 70926084186217)) (lf 3293533)) (node (node (lf 63225878470707) (lf 8265006131814288850990) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151174) (lf 9395699724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528305946681) (lf 8117513256112264724548) (lf 66528305946681) (lf 66528305946681)) (lf 123158389325840))) (node (node (node (lf 13691363466) (lf 981897981551394894) (lf 13691363466) (lf 13691363466)) (node (lf 102816351084699) (lf 860280996711710732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 134150351650836) (lf 1843297) (lf 1843297)) (lf 17249018097)) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 1004410480989077554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1062952873400696870) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 1581217) (lf 136351925076026) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339945998) (lf 1564776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 1062960569982206008) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3211625)) (node (node (lf 33538930286643) (lf 927840484922605620) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348821) (lf 108861046964236) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 134153707094086) (lf 2056427) (lf 2056427)) (lf 11678277678))) (node (node (node (lf 3422724115) (lf 1080987068958376032) (lf 3422724115) (lf 3422724115)) (node (lf 103916399665309) (lf 1098983321835044876) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 882803388063301668) (lf 942183) (lf 942183)) (lf 3408145)) (node (node (lf 121506572230797) (lf 8043699236229295472668) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979639883) (lf 516152) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 11409358890) (lf 1941613) (lf 1941613)) (lf 3375433)) (node (node (lf 10847144912193109418018) (lf 16107044936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020455122562727954) (lf 118760074444888) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724904574675183108148) (lf 7305793462074738245692) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 3178869)) (node (node (lf 33538661720085) (lf 981886979388637242) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 8707836057283482812428) (lf 1794139) (lf 1794139)) (node (lf 17248985277) (lf 134154512400466) (lf 17248985277) (lf 17248985277)) (lf 1335380))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (node (lf 134702859460787) (lf 1080969471201968192) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 9932406804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443613373) (lf 14764802140) (lf 16443613373) (lf 16443613373))) (node (node (lf 12013707411) (lf 1008892084880637968) (lf 12013707411) (lf 12013707411)) (node (lf 12685058205) (lf 105013293023252) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1062947375842476068) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 103914386137229) (lf 1008892084881096732) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233317385788735498) (lf 118760074313784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750604) (lf 11945836594) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3342667)) (node (node (lf 58827831894059) (lf 119860458373196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 134153237332072) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114405) (lf 108864268189756) (lf 16712114405) (lf 16712114405)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 100066497462326) (lf 2483200005) (lf 2483200005)) (node (lf 104465887019158) (lf 123151745450056) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398229021) (lf 882786895388934164) (lf 51133398229021) (lf 51133398229021)) (lf 115457138689183988937637950)) (node (node (lf 12147990677) (lf 98961684070416) (lf 12147990677) (lf 12147990677)) (node (lf 17248559293) (lf 122607492284452) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1062957271447273508) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 778255) (lf 102266661453876) (lf 778255) (lf 778255)) (node (lf 59929625469003) (lf 1004418178778546244) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 115460666966066) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 11142328850567594819598) (lf 123159932829786) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 9395552268) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 7969903274725300846660) (lf 16577781975) (lf 16577781975)) (lf 1335312))) (node (node (node (lf 13624369291) (lf 136352529055816) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 981902372551442516) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 9002893894868871446548) (lf 14832738461) (lf 14832738461)) (lf 2105473)) (node (node (lf 118757994446996) (lf 98966515908636) (lf 118757994446996) (lf 118757994446996)) (node (lf 97926681079912863791333380) (lf 882810541734133802) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 990910671452045348) (lf 16040911047) (lf 16040911047)) (lf 3211577)) (node (node (lf 8191210140627507527822) (lf 12214501430) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130305886822541) (lf 1062972121162809418) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 13153894456) (lf 16175194349) (lf 16175194349)) (lf 3440993)) (node (node (lf 102816619602099) (lf 819754093865517108) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 1098955282677432332) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 9002983993249698086980) (lf 136905775554777) (lf 136905775554777)) (lf 878301993364799516))) (node (node (node (lf 5301739535) (lf 119859854393428) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 1004410478438940684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450662432) (lf 8117540251321749930004) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17248821441)) (node (node (lf 51129505521677) (lf 819740899725983772) (lf 51129505521677) (lf 51129505521677)) (node (lf 126458200121538) (lf 990896933328093234) (lf 126458200121538) (lf 126458200121538)) (node (lf 7181262891) (lf 14764703782) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 352291) (lf 117660629778496) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 15838576735) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 852024) (lf 16577880275) (lf 16577880275)) (lf 3260781)) (node (node (lf 33538661834773) (lf 864791189650931766) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882121) (lf 8707773006888699510796) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 13556842570) (lf 16846250203) (lf 16846250203)) (lf 12215148598)))) (node (node (node (node (lf 155659) (lf 16644333688) (lf 155659) (lf 155659)) (node (lf 134153036538034) (lf 981890277923520576) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510733373595) (lf 1062930883167944724) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058959936815292) (lf 16375513192) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013756563) (lf 12482723856) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 1004410478975811604) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 120952453529636) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 6936696433977169445004) (lf 98967723868206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314784459) (lf 129755190755384) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057873101) (lf 97863514652722) (lf 132507057873101) (lf 132507057873101)) (lf 3440975)) (node (node (lf 129205167055019) (lf 123159127523406) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369477) (lf 7231790286609372577804) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004498612) (lf 115461338054716) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 963870386754863158) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 1080987063388209224) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995575837) (lf 990873288056438804) (lf 51132995575837) (lf 51132995575837)) (lf 2105567)) (node (node (lf 1237139) (lf 105557948629008) (lf 1237139) (lf 1237139)) (node (lf 581699) (lf 1564708) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 108858631045156) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 1319055) (lf 113261777895476) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 107764958167108) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 129754318340146) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 6936777489418304241676) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929)) (lf 107214597963792))) (node (node (node (lf 15944059559941) (lf 963882483530252364) (lf 15944059559941) (lf 15944059559941)) (node (lf 94905178124558541550600218) (lf 1080983764853276756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 9002902902068126203924) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 6107389979) (lf 10469572636) (lf 6107389979) (lf 6107389979)) (node (lf 15302435010) (lf 14966669354) (lf 15302435010) (lf 15302435010)) (node (lf 66528037642341) (lf 129749620686884) (lf 66528037642341) (lf 66528037642341)) (lf 3506491)) (node (node (lf 6509830173) (lf 136351656640566) (lf 6509830173) (lf 6509830173)) (node (lf 1062962225558880396) (lf 14093639762) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8255348851) (lf 107759119401016) (lf 8255348851) (lf 8255348851)) (lf 3539297)) (node (node (lf 133602945163411) (lf 864790089333997620) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116066455) (lf 9002857861673805905932) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 1098986069003403332) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 927848736091652124))) (node (node (node (lf 13892968591) (lf 136352529055828) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 9396019212) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 1098959680724336660) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3285391)) (node (node (lf 51131384569869) (lf 864776895999770652) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745223) (lf 1099000916571226162) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 7231925411090868355114) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 1315079680977813508) (lf 136352327729216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1728595) (lf 16376389748) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1098993765584617528) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 64324987412501) (lf 1116992771199664182) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 120955675049996) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846332125) (lf 8707836091368343273546) (lf 16846332125) (lf 16846332125)) (lf 13087801408)))) (node (node (node (node (lf 1335435) (lf 927848737299611694) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 9150566950839874437184) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 7231925398996240449556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153055660864929980) (lf 9003002015344788996178) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1220629) (lf 13825064976) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 14966489108) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 12616957988) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 11677532206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8043708269824413548682) (lf 105015977771068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 8707709977384637136946) (lf 16175177933) (lf 16175177933)) (lf 3162451)) (node (node (lf 1053944579064422562) (lf 14630469716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045651) (lf 801717702841630732) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 129754989428796) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 5033517067) (lf 918841538850160698) (lf 5033517067) (lf 5033517067)) (node (lf 1405158271937331252) (lf 981896874993287244) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101305051) (lf 103364025614356) (lf 15101305051) (lf 15101305051)) (lf 2056415)) (node (node (lf 14429905047) (lf 112155286896656) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 12818645028) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 14093533220) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 1269903) (lf 123157382692916) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 14966898758) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 1098976173398753330) (lf 16040714415) (lf 16040714415)) (lf 3178845)) (node (node (lf 16107700398) (lf 810743596075876398) (lf 16107700398) (lf 16107700398)) (node (lf 48934106587207) (lf 846753699786588172) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122617) (lf 129755526299716) (lf 70926621122617) (lf 70926621122617)) (lf 13086916624))) (node (node (node (lf 112710479093899) (lf 113262784577614) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001394393267) (lf 8855446081551400173658) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 120956211920916) (lf 1827035) (lf 1827035)) (lf 2105585)) (node (node (lf 14698127515) (lf 117658213859356) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 122607492333618) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004680) (lf 846774590507466790) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935)) (node (node (lf 1319069) (lf 12482936890) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 14967046232) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 972886377069330488) (lf 7986896947) (lf 7986896947)) (lf 3260771)) (node (node (lf 8929061900174174208146) (lf 98961684234292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 8117450174931155845132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 120959567364166) (lf 2056315) (lf 2056315)) (lf 1008895937198424092))) (node (node (node (lf 149535729000462) (lf 1008926174237950042) (lf 149535729000462) (lf 149535729000462)) (node (lf 106115557187765) (lf 972882532268441612) (lf 106115557187765) (lf 106115557187765)) (node (lf 876645) (lf 11408850980) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 103914386186389) (lf 1008892084880998428) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477237858288345156) (lf 122608834625592) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 16846250155) (lf 107763548586026) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 10773348927598900822020) (lf 14362001480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033618214931) (lf 115461539561554) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316468) (lf 129749620686904) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506545)) (node (node (lf 31339638464533) (lf 9150593966940080570422) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885015) (lf 7969939272735994298380) (lf 16711885015) (lf 16711885015)) (node (lf 16846135485) (lf 120960372670546) (lf 16846135485) (lf 16846135485)) (lf 13691805772)))) (node (node (node (node (lf 106663500726410) (lf 1008913530592428078) (lf 106663500726410) (lf 106663500726410)) (node (lf 65424633258023) (lf 1008918473160097864) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 7969795161945964691476) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 9003002018643323879512) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645083369476) (lf 16643981328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 96718788228421268288241696) (lf 105013293416468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 13153894436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 778273) (lf 117659421818926) (lf 778273) (lf 778273)) (node (lf 1679437) (lf 13154902084) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 9002893911361545863218) (lf 7584211051) (lf 7584211051)) (lf 3293523)) (node (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 9395535884) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 9002983988851651575868) (lf 16712130775) (lf 16712130775)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 112163272884296) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 981897974504915022) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 7748515297854340235284) (lf 14832853149) (lf 14832853149)) (lf 2023615)) (node (node (lf 1319061) (lf 119852807913488) (lf 1319061) (lf 1319061)) (node (lf 46734412161093) (lf 778278) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 15838576676) (lf 7047274567) (lf 7047274567)) (lf 3227955)) (node (node (lf 1564823) (lf 105565330604086) (lf 1564823) (lf 1564823)) (node (lf 121509793849485) (lf 14966931530) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 103361072824376) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342685)) (node (node (lf 92484965266054652776169490) (lf 9150449847353957941294) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103366625961301253300994070) (lf 945832893065134092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66527500640313) (lf 945863680867319876) (lf 66527500640313) (lf 66527500640313)) (lf 131954482479120))) (node (node (node (lf 112160656171146) (lf 1008919579315667022) (lf 112160656171146) (lf 112160656171146)) (node (lf 138001260109995) (lf 860285394758287372) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695256) (lf 7969939277134040809492) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17249018081)) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 12819251250) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 13153894438) (lf 7449976939) (lf 7449976939)) (lf 3473729)) (node (node (lf 1843361) (lf 12885491776) (lf 1843361) (lf 1843361)) (node (lf 12322920488879339913230) (lf 852063) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 1098989367538040888) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 31339638579237) (lf 981883680853753908) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 7969885229540465754124) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 8117540278809540624454) (lf 2056411) (lf 2056411)) (lf 13087653934))) (node (node (node (lf 5570207763) (lf 1117015865977405536) (lf 5570207763) (lf 5570207763)) (node (lf 12685107381) (lf 1099000914021089292) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 891810587452260388) (lf 942187) (lf 942187)) (lf 3440913)) (node (node (lf 88521223348365) (lf 8265060165114212745244) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385855918146) (lf 1564728) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 129753781469226) (lf 62129722712141) (lf 62129722712141)) (lf 3424585)) (node (node (lf 10847144907794593103878) (lf 16643981384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 1098997069152944216) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087123332661300) (lf 107764756545596) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 3195253)) (node (node (lf 64325524299813) (lf 1008908577555513402) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 8707854071681992327180) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248919773) (lf 120960775323736) (lf 17248919773) (lf 17248919773)) (lf 1597524))))) (node (node (node (node (node (lf 286725) (lf 15033983072) (lf 286725) (lf 286725)) (node (lf 134702322573461) (lf 1116998268757803072) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 945837291111481364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443482301) (lf 129757136912476) (lf 16443482301) (lf 16443482301))) (node (node (lf 14161191059) (lf 11677319184) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787683484) (lf 122605479067668) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876163) (lf 1098976173398310948) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 121506572181645) (lf 1080949679992766492) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 122610042732600) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639370194860933196) (lf 945853783786061874) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3391821)) (node (node (lf 10994736874783047434250) (lf 123158993305676) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 1099008064269221996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114357) (lf 7969885255928744820796) (lf 16712114357) (lf 16712114357)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 918841538581725238) (lf 4630683653) (lf 4630683653)) (node (lf 135252682399922) (lf 136347495596104) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332555767885) (lf 9932570644) (lf 53332555767885) (lf 53332555767885)) (lf 2105595)) (node (node (lf 98966516703378) (lf 864791188308672528) (lf 98966516703378) (lf 98966516703378)) (node (lf 1153027620231151776) (lf 14965735460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 1098986069003108388) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 86441664369572614215221262) (lf 105565196386356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688525) (lf 972885284470063172) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 118759201898546) (lf 16175194347) (lf 16175194347)) (lf 3211609)) (node (node (lf 11745452175) (lf 131956025983066) (lf 11745452175) (lf 11745452175)) (node (lf 48933972254741) (lf 93467883945996) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8117477227315245695044) (lf 16577781943) (lf 16577781943)) (lf 1597456))) (node (node (node (lf 13624500363) (lf 927853686511222860) (lf 13624500363) (lf 13624500363)) (node (lf 67623924949035) (lf 1008923970718318676) (lf 67623924949035) (lf 67623924949035)) (node (lf 1008927827197264028) (lf 108861583835156) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 8658034801)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 11409023018) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 118754235842596) (lf 16577781959) (lf 16577781959)) (lf 3277113)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 130306960629901) (lf 1098989372571549770) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952557) (lf 945863679390810168) (lf 17248952557) (lf 17248952557)) (lf 3473761)) (node (node (lf 100617462112403) (lf 8264961099116549947444) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 103363488743436) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 8707854102468317904964) (lf 141303956283609) (lf 141303956283609)) (lf 864780749122306076))) (node (node (node (lf 5301985295) (lf 123156241842260) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 891817738975625228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 972858890352525332) (lf 141302345474265) (lf 141302345474265)) (lf 3162371)) (node (node (lf 33537050976269) (lf 837755298235498524) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 105015306682418) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 852006) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 417827) (lf 119859653066816) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 15839518828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 15838576696) (lf 16577880243) (lf 16577880243)) (lf 3309933)) (node (node (lf 64325524299827) (lf 8265006136212335362102) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287332425) (lf 9002920912068589207564) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 129755928952906) (lf 16846250171) (lf 16846250171)) (lf 12483584058)))) (node (node (node (node (lf 548883) (lf 16644595832) (lf 548883) (lf 548883)) (node (lf 1098981675319574676) (lf 1008911876090396736) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855819) (lf 1098959680723779604) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058959936684220) (lf 134156257230956) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14161240211) (lf 12885426192) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 891817739512496148) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 6979780644) (lf 1892547) (lf 1892547)) (lf 3473693)) (node (node (lf 8117288054694580748428) (lf 100067235512366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410282221707) (lf 134153237332024) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726093) (lf 1062947375842525234) (lf 15906726093) (lf 15906726093)) (lf 3457359)) (node (node (lf 129204361715851) (lf 131955220676686) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 81373255860236) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 118759872987196) (lf 2023543) (lf 2023543)) (lf 3219847))) (node (node (node (lf 1138699) (lf 1008913531129298998) (lf 1138699) (lf 1138699)) (node (lf 66524279136309) (lf 1117015860944044104) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839366271999406669900) (lf 81370840236052) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 2105535)) (node (node (lf 1499287) (lf 105558753935376) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 778276) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1098987168514752548) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 1564833) (lf 12080283700) (lf 1564833) (lf 1564833)) (node (lf 59928551661581) (lf 1062972120760156228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 134152364916786) (lf 16040943791) (lf 16040943791)) (lf 3473755)) (node (node (lf 1581231) (lf 136355548954736) (lf 1581231) (lf 1581231)) (node (lf 64327672045589) (lf 7231925394598193938444) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393833) (lf 118760409858116) (lf 66528440393833) (lf 66528440393833)) (lf 13086818320))) (node (node (node (lf 42333143965709) (lf 981896882039767116) (lf 42333143965709) (lf 42333143965709)) (node (lf 94905178124557991190806554) (lf 1117012562409111636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778327) (lf 111060607123476) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 10537361555) (lf 112160655638556) (lf 10537361555) (lf 10537361555)) (node (lf 125358017388738) (lf 990896932791222314) (lf 125358017388738) (lf 125358017388738)) (node (lf 66528037642313) (lf 134148204068900) (lf 66528037642313) (lf 66528037642313)) (lf 3178813)) (node (node (lf 4362346513) (lf 105565599039546) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097464460) (lf 14966997074) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679251) (lf 1062957271447273528) (lf 7852679251) (lf 7852679251)) (lf 3162467)) (node (node (lf 6863008549520194945170) (lf 864790090139303988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 7453367388276404027404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905708437720) (lf 9003074065242245660740) (lf 136905708437720) (lf 136905708437720)) (lf 89620667334684))) (node (node (node (lf 113261375774858) (lf 1008923977362178134) (lf 113261375774858) (lf 113261375774858)) (node (lf 33539064504349) (lf 14966423564) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 103358119854116) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 8043645193033766928412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745221) (lf 122608163455032) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 1315106070263537698) (lf 13690830920) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 50033618231379) (lf 972892981051457618) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 118754235842616) (lf 2007157) (lf 2007157)) (lf 3441009)) (node (node (lf 33538930286629) (lf 981884780365381686) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584173128) (lf 9396092940) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846332093) (lf 8707854105766852788298) (lf 16846332093) (lf 16846332093)) (lf 1335368)))) (node (node (node (node (lf 1597579) (lf 107214061338670) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 9150593972437638709312) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 7305712375291212873748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1098993765584797778) (lf 1056891) (lf 1056891))) (node (node (lf 46732801187861) (lf 688144) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 945860935041040404) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1098981670956531748) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 8117414157133615890572) (lf 112161863598126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634004080183119200394) (lf 891820491177246788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 9002857882564526833714) (lf 15906676941) (lf 15906676941)) (lf 3195219)) (node (node (lf 1053937981793255562) (lf 15033172052) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 76969572335628) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 134153036005436) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 927843788759089210) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058262908980) (lf 1008918473160163404) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 123709890977949) (lf 9002857866071852417044) (lf 123709890977949) (lf 123709890977949)) (lf 2056383)) (node (node (lf 1237141) (lf 136347495497744) (lf 1237141) (lf 1237141)) (node (lf 1663171) (lf 134155384815652) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 14496235556) (lf 15906676933) (lf 15906676933)) (lf 3506479)) (node (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 130305886871749) (lf 1004421477447696454) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 12616958008) (lf 1974385) (lf 1974385)) (lf 3244381)) (node (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 882782497342423052) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 134153572876356) (lf 66528306077785) (lf 66528306077785)) (lf 117660831105040))) (node (node (node (lf 10470137994) (lf 963883583041880142) (lf 10470137994) (lf 10470137994)) (node (lf 103916399583387) (lf 860268902083624972) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 9932963860) (lf 1827031) (lf 1827031)) (lf 2105569)) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 1004406082942500914) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044872) (lf 11945787430) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425)) (node (node (lf 12953329821) (lf 123157785346106) (lf 12953329821) (lf 12953329821)) (node (lf 43435743043599) (lf 14764728412) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 108858631045176) (lf 8255332435) (lf 8255332435)) (lf 3342691)) (node (node (lf 8929061901273685835922) (lf 963869282075738164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 8707745985290935238668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 13288407110) (lf 8255135803) (lf 8255135803)) (lf 1008913529384468508))) (node (node (node (lf 149535729000460) (lf 1008926176385433690) (lf 149535729000460) (lf 149535729000460)) (node (lf 106115557187741) (lf 990896930777956364) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 97860293378084) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 121506572230805) (lf 1116978477548503068) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 111063492804664) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 108863060230186) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 56628540203047) (lf 14630469704) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 1098993770618060882) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272185396) (lf 134148204068920) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3539313)) (node (node (lf 64325255864357) (lf 864793388674187322) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711950553) (lf 8117540246923703418892) (lf 16711950553) (lf 16711950553)) (node (lf 17248985325) (lf 14093713490) (lf 17248985325) (lf 17248985325)) (lf 13825761358)))) (node (node (node (node (lf 1409392645) (lf 1080971124630487086) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 1117004865827602504) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555816989) (lf 801722104512135188) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1099008059235991656) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840616371454885892) (lf 819754091852234768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11806492703664705601568) (lf 1062954525352886292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 945863679390810148) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 221207) (lf 123156980039726) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 13154115652) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 108863597101106) (lf 7584211047) (lf 7584211047)) (lf 3424597)) (node (node (lf 25841409253391) (lf 123159664394326) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 1062926485121433612) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 1098981670956892220) (lf 16712130743) (lf 16712130743)) (lf 1335363))) (node (node (node (lf 11476787339) (lf 13086916680) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487963) (lf 1008919572671791182) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305037) (lf 7969876226739257507860) (lf 15101305037) (lf 15101305037)) (lf 1958111)) (node (node (lf 14563942549) (lf 123151745450000) (lf 14563942549) (lf 14563942549)) (node (lf 55531042086981) (lf 1826854) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 16375513124) (lf 7047274535) (lf 7047274535)) (lf 3277107)) (node (node (lf 1826967) (lf 12214403126) (lf 1826967) (lf 1826967)) (node (lf 130305886871693) (lf 1004418179181199434) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200723052) (lf 1098981670956531768) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3318163)) (node (node (lf 92487031319406406334308386) (lf 6863008549512073887796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215151126) (lf 990868890009927692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 9002956971651933814852) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 10940022812))) (node (node (node (lf 13691486349) (lf 1080977173353726030) (lf 13691486349) (lf 13691486349)) (node (lf 7010609527555859234970) (lf 105012756152332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517664) (lf 8117513229723985657876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249018049)) (node (node (lf 14698373275) (lf 6715425576528734748700) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442498) (lf 11946156082) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255283307) (lf 13288128550) (lf 8255283307) (lf 8255283307)) (lf 3506497)) (node (node (lf 15101075617) (lf 112163071557696) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 1826920) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 14093533240) (lf 16846332147) (lf 16846332147)) (lf 3178861)) (node (node (lf 31339638579221) (lf 1008905279020630068) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 111060070252556) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 115462277578826) (lf 2056379) (lf 2056379)) (lf 12080930868))) (node (node (node (lf 5570453523) (lf 1117024662070427760) (lf 5570453523) (lf 5570453523)) (node (lf 12685107357) (lf 122605478903828) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 11945787428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 121506840682645) (lf 927827290783072284) (lf 121506840682645) (lf 121506840682645)) (node (lf 99739700883462732043010058) (lf 778296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 134151828045866) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3457353)) (node (node (lf 10847144912192639614982) (lf 113263388508236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361344659) (lf 1099000919121363032) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114419) (lf 7969876248729490063420) (lf 16712114419) (lf 16712114419)) (lf 3277173)) (node (node (lf 64325524299797) (lf 918839882200711232) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 9003074034455920082956) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248919741) (lf 14496366680) (lf 17248919741) (lf 17248919741)) (lf 14362632278))))))
set_option maxRecDepth 524288 in
private def p24704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb921ebc45707ad0f5622b83d487a7115c1e94225852a0892114c2950451075e0b581d683a305ac0e841d582d607520cdc16903350b8e15a82e285bf0ad416f42e1856a0b8218bc2b7062d0c6615b8318870f0ae41c343cf88ae0f3a1e8c45707a10a9e14882a688db114c23646738a5619ca20bc455082d104e22a8412882b115420a446b88a611aa234c45308d111be229846e9dbf0ae476f4bfd82d22ff2727c4571c9d045e0b581169cb30a5472c4f17804e0b1a360c7890d813c5603d8d989e27069c01f81969e231a1c3c046f3896e1bca787c50b0a221272786c0dd1c953c2e034801c858f0aac1634f09852a167c05782289e0f112c328846098bb31741c783a9074a30f2782c26d1e01317662e839d073230fa62ecc5d076236e2781c5dd087a183a1c2c2b907093c062148ee89dff052c13680c901dd3ade1ce8dba9b7b0ec41ce8dbc823319242278efb06de1cac39687950f221d043918eb702320efa77ec64907d210a47768693829a1d3407786e30d253ba60a98ee89df703342eb836f08093be62ef826088cb112c2324ef788ae114c1fc4ef58a52149c24e4ef3852a02bc1124ef18896192475b85bf1ddf1d143c3c7890f0d3bb6225814d085211825f3c321065e2f9a775cc451b8a0e446df4ee798d637241cd8e149d7718a4318860a9b330aac013809d1d760b1a1c2c56d0709360e77388dc986f30dc6cc839b1b050e1604883849dd3112c32884611cfe0a7a201c0cb06de100a773c96d04da256a131c29304c53b960aa813302213b8e04383869dc3075c00e818b01b6099276fc45508ae0e020e0c16703813b764d1836f13513b6e15c808707093b662ef82629daf138c0b28e6a9cf3195473c4ed58cb20a9a769c2b9070938f6148815b05020a9a35ace3d0d693b4603181a484cb0a4c1324ecf8526177c1324ecd81a6044a5fec4f7008e06625f2c4a509a92f8e299852f09392f5e0b28031031111c63308470979f2f3c5eb8bd506422ff25ebcbcf17c60c7c5eb4be3864a2f3e5f28be306562f3a765c6310c4e1742764c0b107a53b1e149855f0ac6099a6e3c3270646371a762c0231d813b0e0b2803503113b0625582c88ddb1cfc3764ebf80fa0094100839d1ca23af6726809c8d0f1cfc3434ebb8dde1a2636a86889d73025c0774eb787d2118275ac2910cca057c1534eb38cca11ba758c6590c213abe0a88ead80c619fe3a387730cfe01d2755c523051e018c0d14ea9889619342314ea78952141a0c3c4ad09c605940188e67030e3a96357869c9d471764329864285cf0ad422c845705cd3a763328e9c9d4306b4020806d062d3a7e01a81868d731e3435c4e9d88a6057c2384e9b8afe12721c4c0910711088614682209cfb0a2473e41cd803a389c0e682289d3300f418a4e978f2a1ad274ac7430d1b1e443464e938c9a112c290835d0a8238f438445d98bb6176424e4e91883e2612747ce8d1b6a3a246d14e8d9d1a0c8c1908bf09d1b379c1978bde9d17177421e86109d130ca41908bd086cf116403683669d0f00f418c4e859d0a36d41968bf09d0b0cac1988bd09d072fb4703832f1b613a0622581531cfa118c73fc6df0e931d2c3a44e7d82a60a8273dc5d7019a092a2f3c2930bce39e62938642822f15b404881d2822b045409481169cd711fc73585069cef07b41d8807b013d05ce25381729ceb130c01682da8ba7177c32145cf8ba618a42e74e738caa182a738c7630d4139be19885069cdb19a43724e6b8ebe1e343a74e69875e15ea733c161004205d2732c4e10a05398e27185029cc305540624e5f8dd21d8e3c287629cbb040402b466f8dda19bc72dc6a518ed19b6336877f0af539662d480b504511c06380878d0dc905c60118165096605c272bc0bd016e051272ac4af004e0ec41644e53873a01f404f4e51896208040ba4e4f8b5202d41e94e4d8d461a163b586849c9717742094e498076015a721c45308e1142615b8e428a0b142423a85049c8f138419285069c8713dc0238316800f001c0028e428103020c04081449c8b1ae43c6877a86cf14d41b3461588b214d41b542cb85660b2a309c6130c4e185264bc16b040e325a721c5510381390622c83668df31cfc37c4e3f8c4a15043c98e3d8f2a1db2378c78d0e010b3e15982ce8cd319a43784e3b868a32f2718c2b31c6131ce27184e118e51abe3c686ae9c73004c0534e3789c638da3adc0b102891b0e36182368e3719b438d46f386820b3a335c66b0eb51afe33686be8d7719ac37942cd85660b32355c6ab0f1e1aea71bc75f0a0d38d628387010f1a1d7a719c78f0d5538c625c82ce8d7b021405346a98f1a1aa2359c6bd0f0a1aca717c4bf09a938b604380a69c571d1c714c7730cfd389e059801c9ab702b400e4d4f8bba03542094d4380c601d2339c455060e0d9a14fc289053d19c6291864d089a018c0a884630e821d1c33986710e5619fc3b8840700e60ca429f4d17807e069c0cd4c97810a158c0e94c899912356c1978d4299130ca41918d4e990f04b409a811298ef05840b841e783ce31dc6448c9703ba345a0f3c1e703e6076c0f78c869c4b213c649c36f109932260f081f718f131de64481e79926079c0fe8c769927324c0f18d109913322468081eb1a7d388e1c6839f18bd386e7118bfb065a386a711c32f06562fda710c1530539) (q (ReplayFast.packedGroup 6 0x3f7614980d302893f6e06982649f3f065c2968f9e9fb314d47ebc06d06d10c2e035830a9fab07647da81e69fa706d47e8c15705063b52365c29f0d961b627e7c03b1f993e8e7d182c49f9b13b40cb4f7d84fe3df2795c1531e55035621c80d49f97034c76c48ab845a22aa7e4c5630b193f1e06584231d713dfe3a98f7e9f8b38ac0394f878c9a05447c346978d2e01ca7e1cfc301b2073a7e1c11703a215ac2094fc1816608927dfc35b1f7b1c3c3a34fbb837239ea7dcc1b904953ede3ba853e9f6b02140e74fb38d9239ea7d8c0b507a93ebe05883d49f07034c088430f861e037420a470d8a4219e434087090eea3e0a221c4430e193eb634a87129f573b1403a4fa9836e08a27d3c0cb08091d3e335874e9f4b19dc3774fa389aa3e8633586e69f3f13dc7204f9d898e0b927adc6551eb53e6e28a85489f3302bc0624f978906124c2c64f958e4a1d127c9c6330a913e4632b8f5e9f1f10fc23744418e5a1d0a0acc15908823da27c6c29f01e21a4436f4f8b80ca01ca7c4cf55058d3e1e29080651d35159e2b385aa9f0b033c068801c9f070d7417685409f03158476d46979c521a5a385c72d0e153dfe3b6853e9efb034c7674671819a175c3384f7b8c5218c43084f798b42190a7bbc2f91eeb14941ad4f738ace190a0d1c52503453dc626a8f6f8cd61a7a7b6c6df0e9211927b5c02300a53da6330846e9ecf13b40ca4f6589720b323adc4570eb51bfe37f874688871c941e043078cae110a06ac5dd01aa0c1a7b1c1531e513bc6778853e9ec3195c21f8f5f82ba11ba7aec66b0ec13d6e28a8e809eb30bdc1ad4f318c9e3cc27abc1751eab1a9c3774f539c5611927a8ceab1e9f3a5c33c4f4d8bae0be42034f4b80ce0d727a4c5e9082d3d1e2cb80ab07813c962908f249e5b0a7c79680729e633cc43bb853e9e8b03342034f43814200727a0c1cb04493cfe057822a9e7b12dc167444382b2110c2374f3b81aa1052183c30708293ce62568f379e323cd6738850686170c2c0244f3381be17a420a45438c720f5229ec5430c3214f2798c14b1e5f193c14f4f2d8d021b7a795c651053d3a5674a80f09e53194414f8f279cfe118a792c06506b53c8e01e805c9e4303c474a84629e3f177420a4efb8a420b4c1ae47778dc21dda778cee108c93bae2318ee18e921dd2768ce8300e93b1638486789d8301d474185409d7f1c6c3754eb38cfe3c6a750c03f008e390274fc1270ead3a6e039853f1d071a0c3bb4e818a56152273cc06500e939de048856d03a939be0b58ee0839b0a540e64e69896a3a6a338c41d0ce104662c981189ca30fa47784e21856e3a826e3cc5d1dd5100e22684028f3b12a4734479b895239ba3ccc2891d011e5e7428e828f2b113477d47938652371a3c8c32f1d891e3e2ed8e788f1b0a3c768478988a63aca3c2c1611d7d1dfe1558ec08ee7139474f474b804a39420b9c16102e51cfe0138e76837b059c0de416d82c205b2150c2890541068e14781a2831305940c44305855e0c12398c14f1a85118e225846285af0ab416b42db855a0b6a0bfc16302fd05ee0b1817a82fb058c0be41a5851e0692180c2af060105be0b0816e82eb05840ba41c382ce070a0dfc167037d1b8e1448e20853b0a2414e429b85120a6a162c2ab05890b0e15582c285930aac16442d9855a0b621bbc2b106ed0df6158837c86f30ac41bc4407889a101a1adc45106b51a5637186948dc31b8c37046838dc61a0a093c74b024d1a463a586908e231d2c38846d58e961cc2340c74b0d011a9e36a86a68cef1b5433b473b8e7e1cea33ac73f0ce91c7639f871c8ee31dcc3b8470f8ee61c3a37fc7730dfd156e3c4855a8e3f1e2438f47258f121c9237ec7890df91cb63c8872c8e0f1e4438346cb8f221b2a3a9c7950ea5199e3ca86668e571e5439547218f2a1c82384c7950e111b263ca86c88ed71dac3bf47398ed61ce2394c76b0e511b4e3b586d28d8f1dac36347378f0a1cda381c7850e051b463c286d08e4f1e3c39346c58f1e1b1234dc78d0d3500463c680108e2b1e3438a46258f3618923bcc7970c491d5e3ce86248eab1e6431247538f2618922adc7790ab511fe3aa847e8ea31d4c23f474f8ea211fa34dc74f08fd1a663ab847e824f1a6409346978d2e049a34ac69b024d199e34a81268023199c0084f1d86a60c62127c28b049d092e145824a849b0a2c1264405889a10121ddc44f07750efe22783be877b113c1de43c1889e0f021acc45106b10d76228835c85ff0abc17f4303855e0c0a17ec2af05f90dee158837a88c3112c230445d8896117222fc44b08bd388e1d38e229e2705a478946f385661bca786c4551e193c1e0a98f069df30a4c77c4e4b88aa392a238c45308e13b561488ed49d93115c7644ed985263b62771c2b91dc53c6e0a88ea89cfb194473e4ec389ca3b0a74cc2b71d310e262b683889d0f0adc7434e558556395278cc4ad1ccd39ee1458e7a9ceb0ab473a4d4f887a353a0d6c29703590dae22c836a832705a40c9419782d2065a0cac1690329104622a841086370adc18d4315856e0c52189c2b706250d9622c836486c711641b1436988b20da2113c295044d08ae14a822a87030ae41c042678526099a130c29304c1097e149825e833305a40cc4d1782d2345a0e7c16b039d074e0b581d287070ae41c142e5856a) (ReplayFast.packedGroup 6 0x85c578418387b204f409780c482ef06ec5568b0f157604f40978029096605dc52e8a5703d201ec0c18a5b14be085c0ba869d0d521ae40e0847b0a9615640bf8a71005a299c0628293052e0f0c1728ed30916004c0cd418383d23af403d81e9096600a41cd83ad074e0ec45388a7714ea29ec2b08a5f1576085c0ba869d0d521ae437881c1037a11f423d817b02fe060c0168a6707860b841c0835507f610241828a6882ef05dc5408a83075a0ec4572860715d52a060bb8a81150a2a3c1d68a9c951f05dc5408a85153a2e041d8860717092a165678a8f1536042c5428abb097e12cc014821703ba05d434e86a90d7205fc00581c10aa22b02547cabb097e12cc0148141052a0a5c14883ab07260e7c5508a9715321584542821703ba05d434e86a902fe00b454783c305c206d449f83810ce60af44a04acf896600a40f4807b075a0ec40ba86a50d0e2b04071809895832aec259802902ea1a843b1826905260a541488b690c0e18145848b83042e138c280893b127a231c29d8245153f052c7c64a81a0222a041d683b1159e181c5694177a02205dc540901120162b020bbcadd02ee2a4454f8ebd896600a475e4ae980523d5a54fc1eb03d22a820bbc1770c0a2a7c574900b896600a40f48ebd82ea01ec75e4ac3a016027a0bbc4b3005205dc46f86a50dda0b2419586071535237e259802918ed05de25980290556237c3038ac303d205d40bb869c958712cc0148ae5065626d633782c891bf12cc01481d902ea1a9437682c90656181c55d829515ca2c2410b89448377237c58841779576058c1498295052e27144e489b5037605da46fcaad161e04bc09b8ac314ba04340f1820b1576237c10b8a5e961b00bc0cd4ac580f60262561caad161e2b0c1058b0f15b2078c149901120962b1257bc217046d2b0e105829315862bdc54181e3139208f484a4af783f624ba561cadd15760a540f19093212a0ec41d68ac3042e248a561caf7096600a45618b0d09c20c8479a817495ef417c5698603159d2b0e561905915ed42568088a80a127078c149904b847a24923c5c6e10f15411e3b58764a0730cf481c4b4b8812412c1c349c18dde1a2404d49bf86561dfa46fc293052a0a444df89c104da237a5a3c3fd06f52c3e5878aac965b1dec2ba4b0f95562cb45a58b4720522a745ba8b0f0052411a587d02916ea0e6c03e8029161e3ffa848c01300b52c3e149829503b207d40e88563161d423e164908d9cbe140a823c201208d2cb65a38b2ca08f05d41ce807d1d792df62a7857a96972d1c5a58b2c82ef05dc0c2869a96970a541498fb503b200a45a58b6fa08e1e0a5a5c29505263ed48378c9720522d2c5c2854b03b215ea5a5cb4b16ee0e340608b7c96970e941cc80c116dd2d1e8148293052a2c740148b47192e41bc7da854b03b205cc351876b16962da457e908b87322e1e2dc8578968f2a4458e802920522e1c0b986a50d0e2d1c1d88b4b211301f404e4b4794d62d1c8088ac8968f00a40b9902916961a943768687157612fc149829500fa0e6c04f82c901c60c745a3908783ae412e0098058968f152c2b18b46970f0a4c14a81d9040207442b18b68968f0aac55d81630d3a1a9438a869b0dda0dec27184e505920fec5c38b47063a412a842c33f2095417e149829709da417a841c4e30f3542067388502a0ff416c3b4507d8b7a1352803c6410c5e401a83dc4bd09a541e62b08ed2a0ef07dc0ba4aaba0ee129c2528aaaa0ef2cb42598ab4a0eb161c2e550738cd61342838c48109161462837c293052a02140eb506d9fea1ad43c6506b88120e0278ac3b11e29418e014906302e941a62dc8938a0cf16e40b790659ede1342831c69f0cd64022830cf8902e936661cd8d98a0bf00ec0cd40518062014282ec66b09a5416e3538c76a0b30a4c14b84f7008e066a82bcffb0f391d3e3a784d4a0ab3dbc269505389c61a6a828c4a71ee205ca827c4b103d605d2826c45100ce049a807c07b03d2403a5bdd04d209e2df42dc8b7aa09f16f42dd8b84a09b2c1458585b7161d412e2758e86a09312b40ba8e711c8d411e3538174a08b041c79150438a061da4820c6a702dd40fe019903d8d4a19d4029503b897a0b5a81cc4091d0d40de1e182e4a06b00d42728302a06700cc02950318b6e0ea42bc502f8d461dac2ba502d850a232a815c025013940a61498295204f02442b681d6a04b1d8c2805023868a0b3a810c003000a062435981c2a0230a4c14b9010a03f0a4c14b8f669e2302747888578a03b0414143501b8ac6074280cc03100a5405e11e901589c62f5a809c107014d404601d8192a01f02747268172a01b00947ff500b9c9a05d2804c2eb097a2f92803c549200b0a5c14881b4a0070f0c76d50018c5e18f42e84fff9d7a05d27fec1750af23fee3b586a29ff315442bc4ff78ac23b8a7fac5230a7d3cb6327814f1e593dce2b58f729fe7309c6b4820119153fc629185409eeb019c7ba4fbf82a201947df84649fdf0bbc5f24fed81be17a42094f8f8cae3e3a3c4c15f0f113fae3288fe89f1705447c54fe982a2119234cc6a70d313f9e25982c69c4f389c00e81c704513a5674a84609fcb02d41eb4def8b2617026d3cbcf0f26369c1978dee9fc7023c04581449bdb37b45fd83231b853f860898ecd01a2066270dce1b1b813f7e069827b0219))) (q (ReplayFast.packedGroup 6 0x7325c3c4a3170d417e20d905e8ae712a42b94b45894a2d121aac1eb06a92bae1908aeaa01f0094807506d8a4641b2831c4a520c504661f181189c430a5c710509382a2424a574c4b315d13e960128fa49fcb008c7f24b47872e2d1a829c4a520a5174e14985d2a15712fc5674e5b8046396a816c28120594136147904c9eef019c7bb4f4d819a3d32794c1511e51100e21184028f2312cc855477385561e420b2c1650ee51d2e0b0874a8dc719443714e3d8cb238f26a7c4551a9d42ae01482c4a15312f425f8cdea14f102418c50a58102029a0c1c4a503053ec62d48fb095ef077457b50a3826604ac08750a1898a0b8a69ac2eb195134866ed82eb1c1905f625f817c94eb29d40f482011a5d29d653a8c5a989b34840f581e91899348660b82011a412c2e5858d350402307a585c1eb03d231b20decabb16162b44573823d042e06f284fcf7303a9427639b8718a1370dbc2118c5e91c709ac13688e2a13313dc0238445087a0c6284bc0650dbe425634080748a5b14b424e509380c63f1478d47998ca21e62847c0650a420d72206c045081a0c62574c02915d1422e01d8198a0ff194c2e4506182ae0a9a7ffc39107520e9c7ff8b30a0bf0f6c3ca844108bd416e0a680eea0b3121416750558aa20702829c2eb1e2d2d1e03e8b469fff2e045924ac3804a2b0a7f7c1051c913eb633782c69f4b07d40ba4aef83ea07ec5774edf9dbe12141664f8d876a28827a9c001058d3bde19b8ea49d7b0ebc5b64b7fa0aa05d25b9c10500ad027603e839101392dc61ce85789693009403e8ffe968b00a41779060968700ec0cb4ad787262c8256acad503ba07bc56b4ad595de078c56a4b4182ca12848294b3f842e05ea57cc1d304cd0b5616a8ab0959b0bbc7f78fa105892ae62a7857885ab2ae45b38acd05aa2d7c57c8331065e2d6475e8b2095f3138c25385070042129c83f4acd85aa3e345664ab985aa2c8c19b831d00422d7c2538ab90dde2be255cc02115722d7a16ac2d516ce2d7c2508b3d09c20ca479a8ab116be2d9c59f84a118ed2cfe0108ab0967307dc49c4b2b8b2a1d4a484c4bf09a50b5616a8a9512122ac258cc4ed03312be657c8b2092132e0c301890895f30b1456dc2eb20222cd255cc4a720b524260108b5f094e1bcc55c890916612ae60108b5f094e1bcc55c89098cde242255ccb5f15f21bcc5928adb00fe15640f58b390d3a1ae40e08ab9042e2bca484cb1912122cfc1cc8b4892132d7c316863b0b96242258ccfe516792be655886030de62d7c253802118ee1a8c3b586a50dda0e24316863b0b962cac4848b3f15f22d242a781f72115242658c8ef712112cae253845708aa2cc45928af30a9e07dc2dc8edd0af12c6619182ef0589293e0a98651054239fc783490996522d045bf8b7107323f921b9cfa505890b5616a8a9485f70bec529841f12110b565c18b4f05aa2d641b98a33872a2db21b9c2d516b22cf41fe837305aa2d7c5b685b9160128c67d6835a909301940a883759ea601d21b9c62d0c76172c17d436d97062c9217dc455149d0b9e04281d485ab012c82c8b1906da2cac1a5832300462d7c2528b8116e600cc157845708aa11645a18a33146a28c442482c906e60dd417d86e500221a6c16a82e696870c8c5c08b7308ae11544c2836f13050db658c8b810c6a2d0c5a28b4f07260db25a2c3271702115459283fd13092d0e025834a96332e040258b3f16862c641968393211e2d141a58453026204e422a8a35146e107c82f88f8a11f2e0459f8b4316320e4c196804b09f60d444c0505f8c0a044a82cc04b1c620d3c59e8b59170241641fe8b4ea0b3012c098813908aa4164302811311ad416622a899508a6115421489a49ccf008463b4b39894e399a173c4bb05ce2ce2825c23d1d8540c62b18085040e0752811c4b720453bbe77785c2a0430c8427087190e361c0c375830300061dfa808c45708b20b82805c66d0dd53f9619182c895d32ba41644f8d88aa11647abc04709ee0c6a770c56303a93af619a8ea588aa11641898483059d0e2622b8455071126d601489b49cb70cb416441a380ce068a1f8c3f10e4f1c9c3734e358c9a3c6c5ebcee10a812e0e22b8455164d2e062b08ede964f021c1c1438985720e22591c45508b22c5e275831295e317a406f826495d71384572c4ab211d2b7613e8ed895b3196c2e845d38caa174a569cfa109a52b3e17784a520f92b062519030954300b40be4a9b8cea396a547c6390a910db61b68419151d2a660fe8174952f17742084a8f88220ff41938a3495171a1c3c0857a950b13b428c4a83894e31da540c4eb062d29ee27b831894ef3cd463b4a7583d63062180c03309c20ca41804a7189c631dc7528bd694d302c41e84a67865e0b12531c6310c52162c3064a5f808a011c1324a5d8b523f9252dc03309c20ca471a83008da305d413986d10d411afe03f81e3038606ec0ba41bd8d7e11dc0b7869d0d5e1ae40de46bf837e408435f86a302d9295e1038fc88ce7102477141bd837e06f423e800d0311066e2598183805205d20bbcaad161e05dc56c8a63151600940f4807b03062c9c0cd86730d3a2aac0ba46739576050414b82910d521ae40e0847b0a9615640bf8b23005a2c5c1e181b507023b4c170867321210d56258855102ea07040ddc6b90d39066e5878ad91576) (q (ReplayFast.packedGroup 6 0x40928b3c65d07ee11b2068c0a1052e3c2c0a280d11e8545961b38bfd0359458e0a7829ea2c3053c3279097053d1ad6291853f0d6a0692894c64722510d764be89a306ba25328aec5251eea45740d250258a42191c26785410ede1dd439290249c9b09fc0884c47988e315a04cc02502ea393404c50258e2240928afc48122570b941b14dcd8ac20e026d3c4cf0b8531b66368dcc8fdf1fbc3f8801c8d83148487042218db61b5c36086c91b4e08827b6c647225539f632581531cfa0fb47b641a383463dd48aec7110d6d456e0ae83f70cba390a5a4c4b307362d22623cc3b05d6311a8aac2b522a923be214841b11dd453e6a282ef1ac9046620d8118a27f12cc89f50bf8bba42fa7a5c5251e9543562568e669f97177486a40b58b5202d2518c27f1f9528ae2288a309453453c5148a2f07b628aa8acc20b0c0a08428abc6090c06084a8aac4c50939454e6b38bbb065e35126f5c4ff1cbe0b0a5fbcdc117ee0c8c6f55151865a2eea514d14f07d228a28a7ca25144e0f8c5104dc79b8e36841768db281c3010c12d808d01c145366d7832d17d5371e17482ef1bad31766e38c5d074e0e34631514b941e23b420f8a0ca2932ff41a5514782de3fec2be4e17885e1ba639b86e899870c7c5ef4425884a10ac5254c6d9c2e0e6c6364c0fa28e330c607514787320ec46035145804e00a46024eeb8c9a3bac29f47779e5e1ddc89250f1a1e225aa8a1c23d0d7d3c367868a809f13066c25980291f1145066128c33073230a26ccc07d1b313d560cd8f550f2144fe25584a51999372e25384ad0966372a89eccbd064232c26b6d13d07620e6c6b6513d9aa20e746a34cc38736330a89dc5510af544e664f8c01073a329a514c3df145144de2c585831de944d62a78574936315b44d85133895a05d2898c20b0c0e0842897c2310f3125464a8895c927708c449d4951919a09b44a8512d84da254a878d0f111b544ae62684cf17ad44a6267854098bf317c1cc8c40a0b7032c20f905aa24f193c150466f896619ba892c64f0a7d448e7b68e7c9de319347785121888a43fa88fc1530ca2119473f8f2aa23b18ac31c9074a23712fc82850f184da2562790cef921e23b625a2c3a5168936a60ae862b07e6390a6d3c11f04952f3e0a88f208f272f3c6d3879306620cb46d44f21809e10ac7904f3b805a05fa21bc4371e7537be21087788f171e2c6f7511983f6316a88bcd650b6e35a288acd612227380c2dc8dfe9f8b054c23249b99f8a118a4d8c091070d22ce21a860a915708cc11889b0914308b44dc489f913e2284459489f915608cc118889e915722ac49c5111825211ba83dcdaf1c020c846f04f6f9ede05ba6aac2eb20f52f066aa8d6f05d6352237fcd7517820cbc6a642f38dfe0bca887c56303a5443620f84291445284e2118a12a217131416f5109846627b2883c4ef062d441601c8037028940962c982d3204a0f02278c4f1032d440e0218144a20314a4295863921cd43fe0aa80a50222033c068801d02d6082a56ec1c515ba04cc11450fd815208a287dc4f1032943e6319862b0c1a0d1c3074fc784e23f1a87bc2d308ca3ef47a55013810a404a87ac06312311de62288f4d0bae1de2879d0f3118a09b449250f384e209ac46450f181b6065a877c5150c1543b6064826f1d711de63968778a1d7139c28c452d8a6214b2874c01700b9438e871897512fa0f7c4b94b938ae2025c0278b92a1cf0b8c85e45818c5618e42c085ca901f2034407849c900f2014403849c993708c464d4c8183da3202872d0e5135a0f844d150e587da0f944cf50e3a1c60f941ee899aa1c7264c1f589a2a1c301941ae50df80de0512441c14d1105105621c8414a1bb09fc30650db86622f4a86cc03f032d374e6ff8daf05d6374a385cf4d0e163dda1aec0ab05a6165c1ae50d79aca354c1758d44a1ab10f479d50d38c921192868c04f1199433e009806ea19b071472c415f82be3e3a1dfc0ab077d302e3048788961718ac31c85ca8d271a4c23144439616302c2218cce94eb29d465f8c0503da31fa13ac27503ae0842641cbef0b722fca221c1ed0402320a1aec44306b9432e8648cba98cf08c44d74bd5857a10b45ea4c49987e31241758c6699ef33dc1758cf49a4334846db50c99a6a3272863c1c515b93c9e20a841101b23b4a371c6511e4e1b8a862cee31d913136326846498172c2c6054c03989a300a85fc43508294096091835c991312f48284bc380520b225dccc8917862edc1908bb8816b02d4115466f805219ba77ed0250d412a862618aa09967023485f466f8cde1e4254dc02115360142657c0c9114f025c77e48a1914e08bc4504c7d86860b2a601ccaf180607b463e46f980721be25cfcca5173e0c8c6594df18c9237c2861c4390c15430606f8266a17f094c0ea50b7997e078463f4e75a16e2534116896c8df303e402b46ad8d5a1be473a50b182a642c285ec3f31f5d1c861e087210df542ee31586390b12172a37fc6ff08c942e612b8198a16f08bc119893ca16b02140e950b38216017a858c6511eda1b8a777c01300ad37c61f68eef08c9326e2ca85c297372e6c64d832917312e6e19783211735373e01d805a97ff373c6f8832317fd42be04481d295a72b4c162409f813e003402950ad80f64152566c4a51599410e25690428d7f156435f41cd8932) (ReplayFast.packedGroup 6 0xd24928834ca4af06cc3f65255883a1c2a929c439152d49462228056882f0adc15c841698bb0f6462e524f8cb6172a926c1511371492e0a88eeaa48302c49205249856a0adc9185247886a2a5a922c283202d490e28c8e8ea4830ad415c83f307a120be4178a5d10dd21fe52e88268f5b1eb452e87b68f5f192422e83ed0f5d21f6920887d0c9a21fa920c6470c9221ea91fc3211bc548f60d787ec8f8b1f1452e87d0952f0adc15c8a96a47714847785239802e0acc15b805706953db61f68f6ca2cf05748b352378a6a0ad415b806d06d548d615a82b70a560daa708ce111b820e6470e523385720f9c1f583dd10fa434c43752318a560d8a30ac2b5056e018c0328614a45f05540528110a45b20ac52e88608c2b215430a8816a45706c40cb4fdd9dc239dc0468e4a973f05547ee4b9b97362e7a914cd69197e07bc6cb5227896a1462207c643081e47d2912c5fd0be2190a2c4c5890b9d488e05792218456487e26385a905c90bce32684cf07da0bca90ecdaf1c060ec4629521b98b60e6c6fd5219883a10ac2138902a42f131c2ce82e4a42b0af41784ca78a5642825fccbf9194d13a627384e90c85437e88290de9f5b12cc7d64c6998d230240f58c1ca427194c2e8521186423562660cca119820e6c604520f83ea0e9c7c4520d807e010427c4dcb8c7218ac2e84ca59b9644fc65284a11945482e2bf858509393eb60148faca0bb1a7c23c905ca413055406880c4a40f31141d08c40a40b04240535203898e167416f52018b3a0f4a6b7cd6f074a35da8ffc551038547f625284bf15a5434e058859d07ea0f4a77dc06507c23bec7de8fe888c7053420f84629a3b05448694ca79a3a329a8fdc409136141f625f907ca3f30cbc8e58d18a1a3434444851f78b8a0fe227bc04709ee065a8fad183070d472e18e82caa2f3167c79f501d88521e626d3c59307ca369a80bc65f2395014e01980ed064e014a7bcc3ab1cb53d661498291203905e680b81e30d5e1a7478c407b8d72058c2a8807b0d3600440bc90548dbb1b7c388852100ca3d6403286df0dba1a043b8807322fa012c27d834e9e23115c7bc472f9ee6075a0f3c1e712711c3e21690ec82370be42eb80cd1e9a101c397811b0e1e0d6a54cc54f00fa3c4236dc25303ad01de2588a9880e301c408d80768b87191c36d86dd0f0e1dc48bc85c2a3e704cc13151f180ca3cb28f7c41d05f2101a220c0651f56423a203c4630882101a8f6c30d1e4d440e0c9803f22052f5e291864d17ae3fa28a0c40b070135b66b69140a2bb01fc8ae41bb80fe06ec8ae51eb894e05ba8f4cdb3065e382a8f3c4eb063147961a5916f06a535ae4d88ff7041934765fc8d1d03d231126a4c32f197930ae6a48d6b073630aa8f1c169035947860e38224a3bf3e1408651dd895a420486a49419282257c118898aa3b7429407b8e56a0ff161c83f4b7d89c6141a0e0c4bf042e13543ac86a90d7205fc00581c095b72b6c5af4b6f89622dbc5be51d980fa0e741bdc54f06f53e9e0ae80c49cff3fa473f91268e5b108c7d347238e5a1c8a8ebc2970a66190a74ac14d1d29475629981b4861f10e418751c381ba470a8e9c6550a911ba63748430a3a310d47af51cf859e3a3a8e6c0df0bd2098a8e5c15b054d4726370829ea38f12d42a451c58ac23b228d9c2b7096a46ca8e1c0d9003947060ae8470a37f195c8df4a9f809e2a7a8dfc15d1c850d961b183650c7204ec1eb44178bba105a888c6310c4e172a7a4c0df1e9142fe32b8435222242fa2f2c5e10bca12728dec4b1072a07f45be50ef8caa43ba8ddc3f31495429e1e18409214e124c1c051b980f240328dbc08708720e0a8dac7390861197632e8468a36713ac24e471d80460bfc38082c489cb151432143058e3a1e0201ac451089a00d42728304a36307e45c351afa32e1cd48d051ad8cb615228d5c59d0b9146a61b082e2a34f138c79a51a5867e468e01e805a85ff114422682fea3431134225842ea33f1134227854f06ed4276226844f0a9e0e548cf909d06ed467e226844b072a10ba8cec03d00393afe226844f0732153c3bf8ebf06ed466e33482d88def1ca437b5199806e00f4720519788a2113427082fca0771144227903a85ff00cc17f519581d210c28c9c44d089e01f41bc47358de21cd28c8c34500bd463e3308e80a2bb15640e04f9589c20c0a545c3f515150f066268f9507813a862958ea11f991406254850080cf019c8ae46e382a61b8a8c6c57f0b0a14b28c5c2950b3e190a53dc04714f511ae0ae846aa31316742e54c7b802a016a5fccc7b040207ac60a4bdd97a62f741758bf8a30f16941ea4c7b980207b463d51859ee607427fec4b11ff9460e2b485650c851e2e2d086430ad20f5a2afc55f0aba190a150c14f0c961e2c1504b078bbe099a582cb07160a051236cc68d0db20a6a891c15322453fc62cd859909393a0e32787311d063fc28c0c4ed211545fe32d8f0f0b3215fc2e5517d8a4214fa760c14f00ca193c2908ec0a2cb06d4036853522c93fa63268fe886230c441b5517b8ca6182a2dfc6471fd21d143a387870ee216fc8bcc6210a8145de5bd8938a2eb15fc83f517387960b92545c59d07a90dfe1bf84168e7f12bc39f8551151545c613d8fdaa2df13ac18d510b85be442c8b6c4c70c8545ae1a7834b22d312dc166502587ca)))) (q (q (ReplayFast.packedGroup 6 0x378c52b82091a4632c435f8d8a86e30acc15b82b91b460e646ef42f985f2046415c82b71e921fa217cc37124920be43fc401b81a6126400d827f146248bc0e942f985f2200a1b8c371063a101e243849505660adc9214371863a005c02d43658c62183a14fcbff17ce36ac1948bd88233046415c8d4f0f8204649298a970832491c93a83dd053e0d944288649029a3bb43a1868d21da208471e8dee86cb0464923927506ca192c92b887c86cb0d943f6826d0232105c06392470f4e12642438495091e2f3c4034365853e005c08c92530572353c02c8417018e491c93a84990036121c71e858d014e0d943dd87ab04de229a1b2ce3d17261f8a14fc119152e106420b813524a6491c93a886910961ed430a8649029a013c4dc41198232195c7af811902361fd41b287fd0832046408d83071006005c15982b700b23a3c30486030f8249d491e864b029609b41b886df053d0d963ee8365083204641838803080e1f64924870b0f99101e3fe8365083204644019275080e1fb40a5826d083a492492085910e16215a2c8c64b0f2a4724399441d8fda09b432580cd0fda2a7c3de440782360c1c15982b721d23a3c3048eb486cb106408c811b060e200c93a82b5056e191c1b28407083a146c290836310a9101e93a82b50572101a20ec84b0bae1134145801705661d5c3a987790daa1db442a8f45246e205c02c8e891fe90d9693a86470832046408d83071006175c226828b056a0adc15c841d0f921f142c887570ef21b543e6879506ca1f422c8c2b5056e146c29083630f99107629b811902360c1c4019275090e125415982b721d2490c20e44cd97a249bc5f4441d8236175c226828b083a191c15a82b924be1d5c2c9859510fe21321b8c26d0bae0acc15c8370883b1b546f6872c86e31a4436a8eff0e5a02541ce8c3682370acc15b843f24d9046640183710236189492b841d07ba3c1c3a0872b02323d3492485908233107493a83dd056a0ae44258119109a29742668826883b106c20e884a8b2349d41ee885502321642312c11b05530adc1598515069211141a6801700ad046e405811b10060aa41b843bf86de0efa1b8c499090e12542478806855321f415483708b2320a4266c231149d101e2c9859524590dc62eb844d051649d43da811908361eb42ca83710ea61d043d743718a42148c3d992370f510aa606685d7089a0a2c93a83dd02a23fa43a082a90b26417c1b842a987ba3fa43a0844d24ea0ad415c82a910c22974415859506e31d4c290852324c22152154c3dd1fd21d043958151089a0c7420d8407080a0dc431287a1055216543a985210a46215c91b881885530f747f487470ee21d0415487b10ea614fc71a859109c21334735462587ba3fa43a6874102a20ad415c86250f621d4c2c783d701521a5403180650ce11ec629085230ce320a491b88108c4b0f747f4874102a216543a985210a46189491e82311cfd189615a82b705720d9440a411b90fa0a2c93a82b50572046c425885110a6497c42787b10232112c20d85d71e362cac426411ba4ea0ad415b82b90236216c312886b10f621e408c836510e1189608d885b246e21f414592750f7211342eb8671105e207431287712252210a338c5d7089a48dc43e828b24ea0f7415a82b7083a11743a48671107e1d5a338c5930b2a204433887ac8f730f74432887710361ee42138eaf08b9046e43e83dd0566217c91e881f0a42046c432887710361ee421381511f7e424c775804b1d11217e43e83dd10be046c432887710f21ee4213845d02a63efc3a38eeb1c5249da6f7cf050fd9207e43d887924aa207a595ca5d0e822cac413411b9bde107408d4def851649d44178def10d1217e30f852110f621e40a980cd23dd216e43e828b24ea0f7442a885d10be216c22581190836175c414845d0b2a1d243ab8523102a44bc91e527786523e2a93ac499090e1254247880ea4e70b4c6e85271809e2f42937c39917e549b61a5801724d70c1c02b526984f23b523e1c06500c61f3491b87c2a4cf148c7b650f78a4a43da417c2b50572164c2ca882e9f0709ec7c14829856a0ae44148a5d10ad1eb615a82b90f59204615a82b91022297440c47c5856a0ae42c985950f8949961ee8e18a4670e446dd4f4b871630f20e1c559038521b60aa810d108304cc062483f8a360d8a1eec3dd107e21b4421483f90820f841ed883e90e70b4c7a5486da46621a240ec5210a46217491b881c902701940318812908b09e480b43dd908221141ee83e510d9211641f83df22b62112420c3d90d664994437886110820fac8ad8872a4cb21841f38840a4c348dc40b486da2b621b2820c04f212529a602786968d670ad415c8a688413082493041c380fe08f40e186b31d853896069825e9b0f361c1758d9a9c33496c15982b51ba537b69239241087e38921bec44f089a0df26eed0410f051a660b084ad09c21a640ba49b5896626d26d2cdc11bba0bac70c4bd39bda49946d2832917a52fde5fb92671b4a0c9c5e94d719a1207ac6b8526586424992933c31f065a2f82932c32f17c1498e27083210a0547ce0e28227044a18c48f952618036481292fc5230a42204e4099237108d497673682c69e7718c431385cc8987130c79d52598c62183291ac14f24b201d40309234a4b7006c00b87eea4b31cc473c8814a4a3) (q (ReplayFast.packedGroup 6 0x1b24114878d1cf6086c3f245559eb60682153c1850342195428a8e8b002a125c1538e8106350a9e0d08515030a11141a74219884e1fea0cfc247043209ac0cf87de851319540c285151d16200210cc2190fd505660c281591009091e0b581691df21f9a10cc1b3034306147e8879e833f1a540c2c7bf0f4a061475a816b02d23be43f3879f04321fac0cf81850196113411f814900c60a3c10e8667024e068436b86b70d9a1f948b1829b1cf6186410b878c843b05ac05486b101561ffc0ae83f308e108660c2865723a220020d0c23f00c60a3c0b586670dae458c3258f091019067e0cf81a104da1faa0d0c16b02d23be40cf87331065067e75a8185830a05ac0b48ef905121ccc71e87ea830b201422587bf029a05ac0b48ef90fce0324385823f051e06146378c790342067c12388090c9a08743f282a70431091e0b581691df21f9c63c8247047e31bc0cf81a10d6a1f943d3844b047e0a3c0b586511e561b7c36b81270aaa1d4a35ac23f033e0684225828f0f5113060a68ea8843305ac225823f051e1fac79586df024e02a41124185900a1efc0a6816b02d23be43f380c90e1608fc0c280150f4a015c10c85370d6a13045d6804f0fe614548ee8d14898308fc0d087a500c6112c147824709821f943d4c21d0ca21e9e0d987ea8983112c11f828f02d639643ff81b30fd6194479586c50dae130440646b58a6e005402b87a50f7e2e8c02787f30a2a477466d4219847e1e940318805089605340b581691df21f9c0648185033a20240da864d054e2f3c3f287a704321ad466a84ad03723cda10cc2a70fca1964326823f0a46018c225816b02d23be43f3828f043a1ea410c8d008f5319342258667024e1d043b686cd1e3614fc125841909f6175430847a7847e018c147816b17462eb410d86968e171c2c11f81b30f4a1efc40288091d56148c32686b71d2e1d243b68f1b08c614fc20c880109f61774758470b82d605a477c870b0fd51e7e11f8757833a06d2385c73319e51a560b586948d8b05ac78445558b1e43f2260c5930ea50a9e0b58227044a18a409582a686b7056c76a42898fbe1f9c13787be84c305ac779425f81622a2a120cc0d03be321211fc7a5047e1f6c0d787ea847f09843ed823f02a21c2c79590970fed08fe3ed824100ca08fa120c70b0fed08fe3ed826104be1e9c290826b0ca20a240a8844b02d605a43cf835b19a633bc63a823f04821d5c09386971d3e28ac3ba80210982155434c86c48eaf05ac054821b0d6308943f2435b84be09ac3ed82610f4e1f7c14c87570a4209a4385816b002a125c0b4823d19ae31fc35881651a460d6c18d87130d061ea4710843b1f1606b40258c868f53005c89086248d631ac43578e330d3a2a840b784a71d251e9e0d8880884bf1f6c13081510e1605ac12f8f631e56425c41b82b710b2107c51887ca84bf09a412f87e684c30984402421d848e086c10e8e9e8f472c1c14347a18caa3e6a3c9cc7f1916077c60247798f2621d43bc87d48f271e4c3e9841b0f9d1e4e20f842910c51de621188668eaf09a412f87eb0e671efc13687e68e47053c89342619ec21c8a12fc16b02d2097c13081350c66478a391c7db0fe606c438587228e5b122421a82cf0f251c8e24b84890a3231ec00a8317239d1c2e036853523c51b5639187948d971134065814914d11b1629091248d7f054c3bb46b38bba183a34ac0a504150ade06f82b68cff05ac0b4827d1df119c629781ac841308247f546258a6a441a30ac26304be13d45a145c78b8a171c321459588f24232247c027091d12662cd84c8892b009c03e848f93820b1a243cdfb0ab234ba203c3a5071e36ea1eec3a1073e0e2c6df43bf978e36440748c34857305340a5814911610ade0b581690bd2099a15ac4af058d0ace213879885531944891401b8b2e0efa00bc615002e0acc00d85950fe20f7415c87bd0f76434c92481530ca21edc3d990f703621ea200bc2b310160aa430a82b5002e16541ee8499090e125424781b1246a38a43a38feb100d005e00b805b080d0ad62ca814f07ba2144409867f1fd50ace3d386150b2a193c1ee82b51fd61d1c3b88625056613ec7fa917d0fba48dc3fc42b3802e0acc15b92508c4b14dc2438017092a0acc15b805b0a323a3c3fa42b58a6e121c00b849505660adc15a885100b6490a15ac53724a621dc00d82b921a621bc2ca82990fe20ad4434836f036a48dc939885c8b2b16543d34615a2b6006a2cac01b24ae48f41ee8499090e12542478e190fba202c1fb8063100e16460a8867f1fd11076329907486eb01941ba44178d9639ea1b8c7311e9e1e32199c6c50d3d0b06319860e8543197c32d81b4841338ac398411b8ae208cc150411982b649a200dc11b04120f7415a82b9058238641fc8a5d0fea0464222801b0fd10b0616087a302361f5c93a83dd1a3a1d1c71481510f8601d2160c2c104121fd2160c11b05820fe493242f984f206d2160d2390d6649d400b82b3056a0adc02b834d0c06182492d8d210182435c6238c830b72039c6c9411ba482082415a82b90236213416082f9108e49cc41e42f982360824160924910a620f493a82b9099e37da160c2091096324c1048119056e0ae441a8f49109d0afe27d833284130be43fe8119090e0acc15b82b91b46377c1b882bf05820e6c1c98de9189e) (ReplayFast.packedGroup 6 0x4e422c810f009622644c6828312d247c43d089aa845306e41108095020a2e0c14e82d514e506e60dc822108aa106c1428933082e08a41418966882f115c22a899c845306e41ed841b044209a485884550c7608b479f8946837311544ca822104d20a0c4b1845713260a144978453132e194413f89550bae054c0dc8945027e18ec11481b7082d0a76229845708aa267c4d2836f132d088620c8131027204445c183b70226012c31a862d0c2213ec19f8515068a088422a8459167a2c845a783fd072628f45268f87117908861db8139083204c408986350c5a18441a2833f02222e0c2298455167a2c845a783fd0726292a0dcc597045a06e4110829c876f0edc24d8453130d126e22a89850836260224bce9111f6106c47c44438926121428c43b7876e2cf418f8b2108860edc59e8327204629ba1dbcb23076d110e1db8b67064a2cf21dbc45508b23a6475283b7165e0cc453243b786560cb453c42b787d23bb2159c29308a6195c2ef84c48537151c272421d8a1a144c24e41a58a1e145c3da40f182023922054c4af07560cac805877e80e7045c7a440198f4a00643ef80cd050a1efc00c80cd050219fc14280a9043a08fc03182690936122424b84910fce032403986b70d9a1b7c8b1829b0c2e1864325824b034a203c10b86c50fc901ce33f87e7019203341408285043a08fc039819d036a0334134849b0912125c248852b01e2201c3288bcf0f421fca078c65501e2013c7b087f281e31a44066826901e210647af421d829e05243e340a9819a1f7c14087ea8033006410e816b015206cc15982b70d6a08cc7798830856f085411783b6856705ac24486c5249e173c90b80c11806110c1668bf905d620e411688248153006432a8019036600640398e810152006418385150fd620143f982b30ff502a60ec80cd003206cc1438655092e005403982b702d205ac58381351d0214ac28a80a887c72e5c5e281eb17550a3e2ee90c280330a3c00c849b0912125c248880e8033033411f819d036a0a9410e816b0032122400a83e30b9e172c0609217059a2fe460182eb0fdd0f8e10e816b0b9e030422143b7906208b441d428f851e08bc0b58ef30fc90a3e14785710ff50dd68fc91a721a90a3e10e823f033a05ac68881b502d63bcc06687e5037209e43f3421d83b2126c244858d043a0a3a17cc4cf07da16fa147c0cd0c0a08fc0ce8489051e0b340da80cd0c0e0054141805706a50b6e6328e2318810a3e24482cf019a18143038c7b0f2e1fca10fc0630fa1087603980cd0cb6181474040a986323902039c23f00e61e94054815f82a2018c7d540a9843a1e943fb807302a208fc326844b0a463c94847815f1eee02a47758ef107fe100426c40a9847e018c3e8823f0d02054420f83ff080202a47c582f91c521d1c62640a982a208fc031864d06ea0b44326844b047e148c147816b07b20b6c2a08e3f0eea1db42c783b7209a3a5c054821f03490b6e25084bd05da391c3af87670ec219a433a866b2032135400083e305b51a060a880631d56425435b44d987b20b4411f8523051e05ac836853f1efe1dd42c783b7209a02a410fc21f04520f5441642f982a208fc031864d0896148c1478f8b0d2e19e438683b91d2e1d4c0d2821f09b1057e3d2821d0fee3c94039823f0c9a148c17c86b70eea3aac7fa85410942057c192832921250c5e215904085f308fc0a880632129057e81a86f11c6d01ce03980cd02be0a0c3df415f847e087429b875680e71e9410e82f9062e052411f80630d0201cc33d868d0fd6033414087df02be1f9c38787fa82bf057c4024681809e20143f5815f82be1fca18bc149047e018c06682690c9e3cb48b1804f0fee20143f9843f0db90be610e8537019a08fc0ce82f8843b08740d98808843b08743d287eb100a08fc06682691e561b7c3408730843b20241838f61002a087424b83170d95087600a84970a2a0c5c85f823f051e1e943df87f31002018c10e46cb802a015c11f828f0f4a1efc3f980630e5a200410ec21d0d951f5e4eb89d907b627523eac7b9021d1f4e3138f928fa3054475947cf896207dc6ee8b868f9b00f419c805a8f97177430647c983de05ba3e2c3db223d1ab6768912889b31ab426144d789b211cc26b44c5898a45b20bec6a902fa00440ce8b0c8dab1b5400d4017802e48223e1c01724151f0600b919c8bcb005c2f247bd802e470a3ddc01723bd1ee600b8f848f6f005c8bf47b5802e3fc2068c01701a11ece00b918c8f63005c89b47af802e389a3d6c01721fd14b600b852c8f57005c7a147a9802e2f8a3d3c0171e1d1e7e00b8ef48f1b005c7374733802e3a8a38ec0171cd1176600b85d88e17005c6ad401d802e007224ec01709391b6e84190470ae51ad60b58ef31045101e1d084068d63191c6d3469586461c72349c1531cfd15a625390768343126c0d045558ca23f12292c5692281109604686da882b177420a4077804201da1bfc4af1ef10a9e2538fa4851302cc8f040d981b20dfa123c59922e9086600b819d047e3c2a0e6c14d0d2506862d181cc833f10b4212418582963f1a0acc64b193503360d0819f030a033418388050fe606cc3f582191ec503360d08247033e061411f828f02d6111428a828902b23dec22680cd0f4a018c0a882a7009615543fb85251f161a5c33c80a91d2e))) (q (q (ReplayFast.packedGroup 6 0x207e31a8092903b095c143481b84ae051240cc5f30bfe0ee240bc9e3045e281a40ac03f00dd200640088151b3e16ec6cd48158b7216f46ce481382aa0432408c8111b020bb46bd481185d20bbc6c4480f9afa364c1758d84901b33dc67d480b87860b82404ca25221a23ca403c7b50b95201605c80bf0289200e6418bba900334fc69e85b71a711ff63fe86310839185601d861503251ffe0228a808fd71fac5e547fd8b0e1fee329860c8ff304d4096811081f7040c07d81448fef11ec26947f58f8e30123f9c4bd0fdd1dde3bb8d968fe317dc26c47ef894a2b4a3f6c0bb018605123f5c5b917991876286805a880b2b642e784b50f690ef63dc81448777021400e411f8e8a1d04392872b07760ef430e811f08091fa62ec860a8fcf1c2c73047e5845e279a3f1ce751246249c11889388fbf223c44582311139027e04f86a48fbb1ef420947db9f5e1cba208c5e508211f660fa81f91991027e00f86870cea027a3e3c1f503f232fa3d2d03d02d91e3e501823113d51bde37b83ee8f1713848ee4779808a010422b4777840230d23b6cdf31a4e33e46c781c31bc111fe2a78b46844312a427082af07fa153c3a8847f0e061c6c110476781b600723abcc69040207a4699473f8e7e07d40ee8c188e7f309c0f48d048e6707a40fa8d088e5f4394514472d81b6035c00e470f8b9a16640e943cd879a3e72386c0b70d7f02f435f46df9b8e374a36ec295015e051236ccaf113611b2e05182188d8b094473b46bf803214343d580588d6f195c21f846c8d6b12cc5e14697843206b217dc1e105f51a4600f80e91ca51a062518e2e8cff02d41c2464388b218fe07981448c7718ec31f8c63075630f231fc393072a311231dcc5f18d509de021814482af055c069827702191316256816e80230044262429b80220a6a2e3c0110b8d18d600891848c5b004486f44e9802213a2207c011081d186600891f48c2f00445cf45e78022489200bc011002d175e00891028ba7004439745c98022475a2afc01123b514fe008878a8a27004484f40d180220342286c01122091396008918289b300442af44958022442a232c0112315116600890a488af004472b44558022174a229c0111ee511260088fe2882f00443c7440180221cca1ffc0110bcd02060088080877300443214145802205120c2c14b04e21b640c2438982aa428c062436d8caa161c20e86310b361edc30643578f6a1732125c3671f3d00460088adb071100460088b5507122d7c25280c106ad00465af838905de092c55880110711092e1c482bb06da0e34125438996420e245aa83b91dbe2d3a1c4c3890c5a114c22b863b082d0ee61c48b6d20222cd41da838f16be0f641c48b6d0c5a115c31d85b70b9229221dbc10b00ad0e267b28b20802300447c44357952a00446cc8b4f17020e245b6835715c10db67ff836d16622a8c1c68b8316f10db67ff83a5071e0db45464357895e0eda16ac551042e42b472291b0853b12342c641db865e19ba008c011160104fe0429204802304fc1ab801116b2181c0ed8ab703f229fa0edc1f503ee2a8a09fc63b027e08ac0ed829d00222d6404a81d905aa0ee40fb8a7d20262bb21dcc09505aa00445ac8a5920262a920edc01116b2325c3038ad5154a076c55443b783da3c521abc35715de2a1c0f78a8886af2a9c53f81f115510bee10b915c853b07840ee8ab6845300847fe42219f2a00341bd41df896207ac89d41b983fa05bc35186a10ed61d8c2bd847d1d4d050e0f6873e8263129401382c8802304c406082210c7604fc1158143002204c414e845308aa06e43bc83b7083218fc31a862d08ae2a5480884c907f21f0c2c3857f0a1e136430881f503be08b48a5827903a22a920a1c29d0372114c22a813991ca27bc20f89f080232d7c1ab8af3094a0aac1108b81160604c455f8163053a06e480880c115ea2a541759053005a009c03e84950dca0044074802f00ae2982098c29d07720bec114822106ae18ec09f822b16be0a740a18457026204e422c8b29160a031464b82e115c62acc59b81dd05d63e221dcc62d0c76174217dc29d0372114c17d43579eca088214ec2211eca2b5c110824b97022d3a110c4190c6a18b422b845508b2182c125916f1dee004c1c1829d04422de41c98b3084430e54110429d88aa26540dc88d308a6107c4cb424b849628cc5a78b830539092e27d81b9076e106431a862d08a6115422c860f0a2a09a459e8357120a23fc481890707fe100429086bf229609e4473828b08b223fc2908453120a193422b8901027e112431d853f1efe1db42cb86c911ca3ea412543578c6a18b420c81b90c1e09a41db851509f6114c22b844908aa1164272841f029a291451e8a4d0c9a14843bb914b04f227ec14580c90a1a0d5c7db8749024e0ee4232450d88aa116451e850d0eea1c4484788bc8a1b115422c8a3d0a42193429f44e588a6115452583ff08b2114c51f83b70372145452885210c6a18b420c860f04d213ec22a8f31229609e4272828b13f91396286845908a628fc29084fb0c5a112431d8f7f0c8e1392286c45708a6291c316863b0b2613962e58a5289b306e4229845513be277420f88e08937129c04c44178b960fe214ecebd152908a6229845714520fb41f28a4684430eac59241b9845206e41108269076e106431f84530262) (ReplayFast.packedGroup 6 0x2732282c5051ce213125cbc4e11e71206e86c881a972701543854b8d81722e2628680568a2702142894b87a1a225ba5c1cbe907362e3a207c3c5081d20e62f785c68a4f0064293852910712e061728af896ff39e487a807496bf35f46c583211b292b962718b5e90670cbc5724831906630944188c3295cb008c5724b7989c62b925b6c04106310b1672f82c494e71fc42f5801114e52bc688f8a2b9196013c44747ef9d9e2bc45154595858a16543f74b679a8a3d546454a37946e084a5afc4ad210205d25acc4e507012d566ac8d67064a358a5a7cefd18ed29a65348d44866716ec59c423984720ccc0ba4b3d820e017a59bc34700bd14fe058883d0a7e18e48e29154961b2c3468243cd879a0daa42dc4e323b90a96152885b07712cd640c8ed4831f063c0d64b31905208aa597c0b505c12cae29a806d03592ca6166834c8b570ee400885aa964b12942558d748afb19fc81345778afa11dc2bb4b2383fa34da590c03b09e306a42784b0d9ad207ac6454b058b3a2b62581c83b03a923e647c8d4495f314b41b143a395f2289216dce2305b60e8c7a542db9c4648cc16d486790ce20b2580cd1f1a320bac6954af9949e280257ac2ef19752bce68981e918692bbe65a839b18092bb60fe91188eef1ddc64a4a53981e44e2482c4a7097e2dfa1efca53064f0f7c193419f833e241243cc87918fd2b8e2588e1e95c336dc0f58d1895b701fc010835493f317dc2f5884e90c329ec1b343df865a330a080c13307bd03e608080f90289210e31c8860907f0c74337483b811227e2264c529099118ee41f863b075e210a410c83b10412b5e5548bc095ab30bc64781e91a192b4e2538f7118ed23ce8878563011a022447981d089e713cc18c4abf993a35245ce45438a8632da55bc6530b951c7638e85ce9453196451444f389de13ca559c3351c610e0e2048382864f2f441938da2956336dc3378cbe848f091c3d48a308a8719bc6d7453f8a8614fa554caa91a9a0ba46ab4aa985da0bbc6a04a9f80522a7a553c653100d2a96329860e909f0a544274aa39b222fb40738c548337066c54f816c91f7008c47d4a9f804200945c64a9998a62fac0738d8e952f0e4c7094a318ca628c254acdaf1eaa32da547c52d06d12a3625a85f709d21462545c96d1ec626b21efc12b02190b560fc82d482370f7c08d47bb819a1eea068c15501a120be1d4882e951312b45be41438762050a12ac56b04a92a1e0598f40856f192415b4a7f80523f9a10ec0190439178619e904481b3178406c4a7d88120cd42418319002629e6242838694e714442858019093929be1ce8a9894d348446b34867873e219a416ca69105a481a534cdc11b8a0ebc61f4a6594ca30941c88d4689f3006427c4867874a219a532c38d074e30a2530c7f51fe529766a28c27076235a252cc211084a084a529cde317da0c8c6d84843872e210c6df4817902e08b48844a519ace35141958d62949b1f0c2e649f9811a05124e5c01301b62be2474c0b11f5e18f429f48e391d2238c4e8826f13f1238e4718271139523a647888e311d129268a68dfc89f31e7c27c483f9dce20fc75b863a947f25744be8233125124fe4be895d046224fa51ec59d24251e9e28886550f4e1764788483d907a0ee251dc9790552257251bc21104fa075a519cbf71316257c467912d100128c63da83570bd60ee212ac25503a128ae022831493832704515897907d626b2515c3e707d225f2514c5dd0771285e15489ac940f18cc3084a039b2a2f1c1978d7c93f7028c00e49efa23e249a4f5c987223e257a3edc3d90fb5279e41484c893c73bf40ba49d792ba447c4bc47c58dbe25744bc89750f8a25ca42fcfed070a217a4e0c97313360fb44cb49b9926a0aa4493499d9dba266a4c9c01105c91a66157869892ab03344a3c7b90225241e477914a91fb004c5404423892e28ec51b842311f9125e90c849691ff0bbc5ad453f8a7e461c24e48fb804e2e222d2c5a5099123e68a88d6291e70a4c0a248e5819a1f0c30648bd8c5e19042a448b18c522a3a453cf650b9521fe6ec8db505d6382a43ec4ab075637aa43dc70b003a020406244f589ea065243cc551197d21de4ec8ee9139921d605885aa90e3065424582e290df142c28885d9109d1fd63fa87c78f8e07dc62d486b808642e21e4c3c9077113e627c849c90d3010c0cc4867905a31aa432c03d09f11ebe31c862b0b99178e2d487ae87ff0ffc2f148618c62218240dc81b0bad218e6a285b91b6d216e27a885a90c313e4414485f8bd2430202ec50d00b9217628b850f1051168600882e50b421e9a42dc259032921662728ed290af0a1428a805e90ab17cc415485389b2163424085aa906b17d441a48518a16195428885f3109f20a41dc484d891a3b4a412cc91104a30c2425c59f0839211e329846490870eb431d483f8c760ec477345e38bc6127241ecf110b4a12723f2c7e5142d1d5e63487571902332241dc83b19320bb4651483b85de0ba465648398f862c2a41bce0f0b72382a41ac601077120ce41983ad075e3542419cd4b076235ca418c3ab185920be1d883af1b8120b61d383a907463722415c01105c520a62d385a30939095e0ce823f052e062c12b870b0289209e0cc849303ad13ce27983b8904b07a4687482397b62f441758bee9043331c65082eb1955)) (q (ReplayFast.packedGroup 6 0x5660ac88db0a56234444088cd0a3618e432488d90e2223548708f3f118d1c460ac910111b519260ac88db0a56234444085cb11ba192442441598b962374466851b0c7244a43ba87490e2222040ac9025211e23541688faf217a0f647f488d88b97172c358d15b11b1172e44088cd0c5618e43df852711b6372c2e583f511aa3bec3d988d082b3234429588db0a36056466488d882b314ac46d851b0c7236a446688d507ca44a4267876f0f0e1ac479f88c702b208bc4658e3d118933260a88f6d1199331e0d988ca945b06bc4614a05945a293c50247a389d6489a0cbc1970f450dce01183731ed523ee54f88fa949b194c0d2850f149930ce2588c3299871a8c3b585791ff2153c6924c5f97fe1d2a3dcc7b91c352fee6da8da3064a36c25e5c32b247d281e3158a068f731ee486d8dc28f730cb41958bfa8f4f3b4c76d808b01891d9e10186bc8db31cbc1ec91c08c2f02840b4801d0f722f2a01fc0b9014205540b48617007e03443b346178332065c10c86168cff19fc36c45a58b4a1e9a2b5c657087e145c2b54a139332133c4cd46218c4237c21a2c3450686184a477c8ef142531166228c5e8393004c0e48b18995b236488f88ca942f285c4b6496592c240944b2494fa1e6253c635417f897e05fa615c7ab01890e2e1c583a11bf529965328c2a995712b479a90d4994744f464e4ca1895a31ea64dc0331f2932666138d450736357a649c271125d323e2f685f90b55321e2f585f70b55289e50089e90462289a13ac2750425321688887fa990731ac4978935118a3c044934767817205a404088050ece175a640c0b522f20fe214ec48105392f4e2ee8f26977308c44b048f5932e447c4b148eb91ea447c47541cd88520732413c9ab099e26b2021c0431076096c4134a13942623c25cdcaed07ad2576466827112b91e4e1a68e8f12551cfe39f8792866707e4834429f97a62ee414f83331735253e4a7826f119531ee5718ccd0952333a571c4a70946128466845c3899e170a0f2c17522662b8a0f1c1e318fe079464a40938276024c50c4c23834e095a603cbf118b2039c6ca410380be040c30e49e78a22142c4f3886e91fb23f45bb4967894a0b0a49ec965127a259c36a894e97eb2e745f98201171d2f8601b806e8b93169c2e44bc98f861ed42e44acd8b7a2b325d9c38d180d070e0e18bc89753318c578c1f312712b0e096813b0d960312547c041151d070e5d98ba917ea070c5f0439780fa0e5c56144d5894e3dbc26a486f852a21ba110c3250441220e441911294673f540ff486787b2219a3f7c29715e1142628487ee85b70f6416d45a58a621692514c2911451063e034818e877705ac1dd45a18b9e28ca0bec16302f907b631485a080f707b403d48538c52214a1bac4ad06e921be32a886e84430e5411041b9895206e2472c65311c921f6195887c86db03341b6451f86b606d228ec51d0a3e1a6a181c03306052e2e5da80ed01d62e2a3d2c0210f492a8e115813b03590efe1df8aa2976b308c69d80e91769108e46c827112d1073e04290b50846073a349c8cb11b2236c349888098f3013c44b4c6f89da3c847b34c6da122017c7be81d690c3218459549db9f0e276a046c1d303a202347674c6ba1e6249a359c657086a1aca591c1ab036910864928931125624bc499842112451a062dc868095db18a457641f3964648a40f981f7192931a649c8c63a22a220c88b4b23a4522c8c64548838b7616f4706486382a2220a320c8631b6505060a086411c81311662283af072a314260ccc1918c3007c0128b9c983330140108b8e877f30641df4c5f988a37d41ce8c54988b316c6fd83971c1131066fe8e03072a37ca408c8111b0e35fa61fce55188d28be2678a2e987b28641b44ae195c232722b3c4c70acd30de2a881eb186740bc0b74c318abe0432039c07303a1306607580ed171d2bce58e8fad1559078e57981fb03c630622e0c6490b8130be22c8497a19e029a1e4c4e5079110b62db8574833f125c216819e9853273c4fb826f11d930961e18384981f04d4096810c83cb07946024c03899e16fa5ffcffb0aed2fde1b4806b23cd0b0631582c097cf20ec2e943658c520d925bbcf0d162d169616e85a491fb0e0476988fd1e4d102e292899281b303640e743c99dc6102c1e48406952f12c43bbd02f02e917661d2838d16ed0aae15582b11b5915ae2ec860e884715ac7ed442188421b52203c4e51db50f7620383dd08460eac3bb442387ba2a5c6e2419f892e067c211490b8c522f9a203ce11080e37241c68e14885b108c210842d12152f9e318863910792bd657a8c9c97c7008c5ce4aed8c6218e431e883c91ff2c7447f8b508eef0e546dc46d98db2409a0ffc77715da32fc0ff8c0497b32a041ef42c5858a140a5e6c9d9223e2732517cc6d1b7a31841cc8c429423042475d460d8caa1f4c30649c594222714119822d13e51e3e3c78a2e942327144f2822f14212bc605080f7043220124e8caf1138f226402788d88fcb1f9449c89d10462271a4e2c939139e08c44e24bcb807e20125e1c969135a08c44a44bc18bb218325d6c14505c62866035801c8fcb1f94116823313e927fe15e9270916b20a479f411b93fe286445a8a1f1436046c4e94bab928a266c1188962974710a45274b9f902e2e7a13bc03f04ed2e7e49c89c30462) (ReplayFast.packedGroup 6 0x24c2988e4100d604ec096836305ba131c0a08491091a122c24082f308de102c2408b2888df14c41b183670282390409684c708de2cd40da446f8902122c24684910a620d9c1b18141098e0b74720812d00d6024c28a82f28817015c3d5846e85e70b44167805b05e614640d985e71032102c22a83f90e5e25542d042f39d1e0bcc0d9872f0ccb224c4af89170412261a179c893131625bc4c3898902a20bca238cc8b136a3512237c3f90189102e4fc8c8684ab27ec1094093890214c41b182cd1c8201ac09682dd098e05041b3848b24d6024c12a870b0a323a3c24082cd092227ec2638f3f0e16123420586650369102e385846f0816323c4b78989131628bc4c042558a6239040968f8e812714c47208367025a024c2388e9d0369024e060870f0916120429883631c8204ec2488b31026a0b74263814106ce06d475a87890cca102c1dc825501251c3e29883631c8204b426381410e1719842a485e708dd172e2ef85ca81b307746974073822e01cc7a480d88d830ca46f245a580321692316ca9101ce2c4230bcb2b05c1093e7bd8a0708010646802804b117a06448118b0e832322f40c888d905260a541278f59018228cc8bb424f8322215c10641cf820e2cda0c8c19101822d420c8c3d91eca2c740c881cf063a2bcc1cf82950522400449f8b3d1611073e556866f163906461ec88fe82af24a44968889124624dc36089308173093c660403f82aa073c01f80c51f32173c765813b0172372c0ab865b00321c2c0c884050a9110ee3eb8bcc84af093c0fa81dd182a0e3460d4157839e055401f80c51f32173c765813b017210ec436815704ae06d221dc0191726373a05cc0d322e202e215fc8bf1ec622ba0e7c03f00320afc0e7859f054217420e7c0d3007e028413381cf014a173c7658ec71395073e0aa80a104ce073c01d819104fe3f82133c0190039073e05280a1007e034c084901722f2073c0da81070212029405080d30526055410c8c30839f196c7658263192e1c3a01fc293007e185c7be403f81a60a4c3f6827f027600fc069829302aa0444081810c817323cc133403f82aa00fc06984451c9900fe0698293003202844028219143218b421d8107007e0fd40698293100a028410c80191432217c0528e2522f2073a01fc0b902aa3d5c01f82771f9a120c594462d87ea034c14988050142086400c8a1910be02e40aa862d1d99217e082810922d6010427b885f0636479424182cc91b706dc78448d98c7a493c80248d79a6e364c2dc8d9691ab1ef41c3405180420142469cdcb1461234677081fe919f1cb4767482994c620a2466c49d0f52063a08fc3db06de106c08f8f069197153c5b847118e221a840ba461d82761872464c2e30dbd231e5fb8b16866f0cdc79e43cf92160f3a462c12d02760312461d1c10e5d062e009818b0d2d02fe05f80b900b9220614e82e2908f07d45a4481f81ce048a3f4c02103ee0f3423e8f388f9708045b747bf81321dde0718056844f487c1134775817e2e323b7c59f156d1cc60508eee8e4343548ee869f08f241ca388c76316f91c1e25084d31eba398a37ec0450fd91bee41e89928d6331ec349cae3095a382a33ec62924b119ee2568b4e8c93006484887d48c3f122c2418f970fd1172e5ac881e8b274444305453d804240fc73343e5a48a06d21e6c4b103ee1dda1c8c13b07990bd663c898085e33b4c1ee42bf816e0342127c24f074e2eca127cc9f07223002124c1171fda3f0a0accb03219e0752091c8d3049223641f288d3049223640ae81231f1e233a091c8d30492236412788db119a0af418e812311a247041f988d505a60b2c1708da082471a4c46788d30492236412788db02ba11c41f988d50b2623341f58cc702b2234c12788db0492236433088cd1ebe106415f82bd02ba11c41f988d51102053c39880751186048c7ec82d10e420bc215fc2bd0cfa19ec37e8707242a0b441b1854905ee0afa127c8d3049223640ae888102b21a4c46785cb1196192446e88cd057a0fac267853d05ea3b04741823304621bec37e88d11186231446386c90ede01b436e81ad2252031c77981810c3e06dc0e2824f1191172e2e588d3049223641f287110c8e234c34988cf0a821dbc37e88cd057a0fac17a469391a609247b088d88c93234c12486b08a7b170c39143e5a2b62372124c24907ce23321b6c59d07ea1742124c24911b6116c0d988cb0aaa1d043958cad055209a41f288dd06da1924462822d118d0f9612488db0366232c154865502b21efc11888c7015e152428585111661092612488dd1102054462687470ee214dc22d87bf07ca232c3498cad046608c413488c5118e02bc38885bf0a7a15bc27d822b14c618a42d38bc08e23133c46643e59102054462687471c5206bc1f2424991020544626874d0dc2193412488cb22c609a43a0872b0e8e1924463853708b61a4c11688c511a61dc43a2872502b2194c2c3918911aa3d1c00d82d111ae1f2c27d8ff52476230c7eb88d0849322040a88c4d0e821b243958649118e0a3474b864d0896056480b82691c7a09e446288c91f76235c514858f0b3a235405581af1186148c75580630ea6092433346499e12056442385df0bba234c46488d71362106c3ca90d311a9172e2918a2c87cb350c46141598b962374466815907da0f9446c871111a9))))) (q (q (q (ReplayFast.packedGroup 6 0x49617582b5023b39b481d4035886e092c02584fb16d6113422591a5024a047402f8b37063a2b2c5ab8b3b075600d439a842e824b012c27d811d23222c7a08ec623089a0474092861b08960c1c7e58a551d3623022f4c2eb207510de8118aaf163e14dc57f802916d62d742518733097e2af2125cfcf036213ec02584370bd200ec2768f13234a092a2f4c62308a20474092861b089622ec74d8a42886f3f3c02584fb0c461144226811d024a186c53385e9067e0d9c21b88b91d362902533c1b11f9d17a6183805e886f46042f48f33086e2cda43ac4ab14cd1bf619091968523010437e410d821a33720cac1950522175c2458493015e21d253bc3a103bd29ce82c838094d71b047054a658fa639ca531c7f9146128ce4a090d68e6716e4832856884af30e41768c428173299405c825703ba1ccc60e413b803202dc1de406b82aa006409d806b185528c600c83bc945f02c41de4a2d895a29da0f2c17303c928a60da85330359284e55181b48297048c0a58149111d27e604982e52461272e17082e50916024c206899386c21fb2086cba5065e33a2081c10d020510160868404872304341c848d3821a234a127c10d049d169608685a48ef304343bc40bf821a02fa37ec10d0df909de08682768c3b043430e46fb821a1bea1e7c10d079d05660868158808704340214851821a2142089c10d0225101e0868406879304341e44977821a30ba4bac10d17cd103e086840e92ab04345ac47d5821a1f5207dc10d01f5251e0868bac8a7f043429f45ab821a16aa42cc10d10b121ee0868b0289e70434279483b821a20ea07cc10d01f121b60868a8c9033043440c483d821a20f242ac10d132520d6086883480bb043402e4839821a2152402c10d10091fb608687ec905704344154011821a004214dc10d0535171e08685c68c6b043431a44e9821a13a230cc10d0c31179e08685e68baf04342eb45d3821a174a2afc10d0abd1436086850c89cb043427244d9821a136224ac10d0929116608684588eb704343ad4457821a115a229c10d08a511260868448882f043420b4401821a1002040c10d01010ee608683b8828b04340a247bb840e1af2149c3ad05251b460ee81f5183e30541758c168d9f07740fa8c1e8c6f24e44948937125a4094498462f942625ca24cc97312ea426c4bb415782ae2ada046c08d1df1055e08685850ca6006490983f502ae0ee420088390bbe176c24c9017036a185c4348d170fd918b680b81b482af484c00c87b30b0a15fc3d4858707ea0f648bc81b50182405c13c846f02ad1886177920e8c17029443643ff8c620ffa2eccf6d099e1882289c5830b161272283c10d04ee21ea1dec10d02aa0ef223ac289043111be530901b0e7d0bd61d283a718b50b3e0aa87ba84cb043431486310c720994289416d8d9e1b4c35786a302de05b423a800303110a5e0fd80250da10a565e58de7063e381a149c3ab18b508a64ae8928837f0e74844417785ea048a086c10d02ee1bcc80341bd854e1a8c3b581f50b720ebc2bb41918b72316a0bbc10d0c6e18bc7b291690c1505c6351876b119504f61668485200504be19a82ce821b2d6c57e8abb097e2c74252810d027a04bc14b8177200e11bc8028537155a2b240b8869f0cd613442dc860516d104de2528fa2821b064480f8afd15562c740868b15156a00a463b869d0d7204dc5878b15156a07bc58e902916ea06f45a48a9c837b40a414a80c116a2325c83785d9170a2dec2a58228826f07bc5688abb15ce06f410b823d08fa06fa086cb1d02ee2aec25f8023021a03045a885bd05de2b4c556410d825e04dc025810d0c5a048a0c8c17716c60a4c14b819109b6138c0ca8ac883232c740118b5b03221da43538a831559064658e8b5b094a0cbc283417794d606440bb4405896a10143cf85c6921706b459590a091ff0f0c83c48fb878623ea373c2c70dce19ac375876b0af211ec5f248fb8706004c85348dd97a2039c6be482f905a20bc43383ad1c3913d653d91cd17f90a4687d8290872313dc2eb84f521f60e441dc48d9859a120481b48cf868642ca167ca7d059d1b063608de5064236cc63e8de5064a3812466c43d136122fe1748f8c917b0804254854f073a476438a877b0af51b063608bee903718e440d46438322190a20ec605083922ce06688ce802b0054466477583221dd2431c4ab24c5217e2528d5484c3098445a46bf83221afa386c1910e19172e32b85ca872318e41c84857857623ea188c06b062114be2768f12831f14bc0c7463f80ae03f40c8863e90a7054c43141139862044a31ec2bb187d16562508594848f0a5c12341ed8c7a07b2207c40f10b10b1625582c4854b0cbc5c1429185220a9240dc63d10a51fc62588c36885b128c21647d783222e223eac65514e51c3e25a89f88e171f0c8bd45cb8bba22ca2d0c0cd02aa251a2c4c319151e0c4a298d181229112465c58bb5177e039c616446f89da407c40d441da03e1fc42b181a918dd102e6058eb487a7194c5e48aa686c70f4c1e884c705c50bce2c482cc85bb05543ea4141828232ec2528c9c8283129c2598db2812714c41b182dd012612040a084c71c8204b4245813b09222cc4035813508160bcc00e80c5083a2a9c3298f1f0b96171a179c2f30817030490942f38922122c24080c5154e17b42e3409386ce) (q (ReplayFast.packedGroup 6 0xa4c632412b8a8a144400c84eb0be620f442a88190c1213ac095856516ee0da409a8e4b16d904ae00c84eb0a2217cc3048851103204ac0d881b3107a18142c488fd06220da409a812d1c96101c42c86490422065a095c7b5107a114c2b38385084a104c2c440398072196c00c857f0b0a1e7c2a44039803200e42bf850b00ef17ac2024039a2220a6c2cc859b043a04742e7403595fe00e45a98b5d062601dc01a8b33155e030454982a70d3a1c541968b4d206e0f0c47f82e1011e264c049411d858e016a01ccb5d00720c4c1d38027089e112c17783f1028500e618982d71526047401a8019010e3fdc16c8039025204ac00e86bf023a00f420a42d9823a00640438037003900e608e82d9026600e431f42d9806a15843ad8eda85af2d7455782ef089e112c5a6838d14fe1bac39483ef0b7a2bfa03bcb5d062601dc25e85e90cd21d645678afe80ef01dc5a942c7806e00e43f6407786460b1c08e8035163e2d3403b8483096a2d945ae8aaf05d617a437a86690e061b9437e879116760cac81c8b5680ef0c8c58f83c9060219a437286f50e060b641638b4d06462c7c168844f08960b5c03b8a21144a0f1485e4077806a158408e807716ca180c3028b57019a0c7c1d68b3b152600f454080870a5a30f203bc0350ac2047437e807685b30c0433486e506462c7c1e482d886030c8c1b98b1e85b30c741918b1f05af1e44557407796760cac01e8b57081201dc83542c786462c7c228844d089e0b1c1c682e905ae0de41bb8005066d0b5e228844f0e2e1c6c35d86eb05ae0b642398f52858f0c041c9839b07060df416343839526047401a8adf16ae081c809430186fa464c180437d8e2e1aec1b9c5e916b90cde005847724ba0b62196c39b23250bfe25a85f70a1e004424e424b938e261a08ec31305fe2a4c08e824b16b9047608e8b6514da0c4c197866f155d092e17780c116a504761c18035023a2d9412586051625092e19b8b5706260aec1258a6d089a112c076832d08610cde08e8b65006a18145898b5714da03b41898393169a0e7c5a982ff152600d42b0900316660aec12583c9155e0c4c5368451089e12cc3c883730dca00248cd411d96ae0c4c17f8a93006a0cdc1cf839316a62d342b09003166604745ae433786260aec5ab824b14da11342258e170ee50bfe53683130046113422583ab16ca0cbc17f8b57075a0cdc4df42ff86260eac5b284ab06fa2d34536844d16ba10dc5a983a705de0bfc59d8409144510de1d58b6516ba0474599803506fa2d345368313065e158415d844f08960f0c8358525069a28e42338854823b29b4189802305d604721d5cb5d06260aec536844d089612941c1824b16ae0eb407486e91cb50e0e301803486fb29b418980350736464c38d86eb0ee62d9430183130736464c38c8737057629b4226844b049646545ab43239eca00d2189c0351eca2c7a163c55900fe0df20a1c2ef094a0b1a03bc3c50bf213ca01acb6b006a01dc58f83a507620c0203bc07714da31f41894035862601dc536803518fa2c7a01ac31316d600d45b284a900ee29b42268aaf00520c8c5a6814305921b9437886fd16760cf4339414386462d340a18321167640e4249831d16950c8e014844d233e3afc810831d117a2cec8228a928287038c0838a930286233456f4313806a2d945ab831306462c7c19591a1065b1ce437586b5155d0c8e5ab8313006a2d9403b8a6d05960c7419c91af16750c4e5b583a1075e0c065a980c1152504962708a2c813f04143ba407796d600d45b2830116ae2abc198807715260ebc074874b0402027a03bc07716a60cb458f83ab169a0c4c09e8b3280ef0eac5a683a1024a1cf439c873b0d4e1d943c08f1900ee420c53b81d916262b2c3628ade862703045a983a106462d72180cb6b006a2d941d58b4d0c362d4c5578301163e0cbc1898a93010e10dc59d91fb07062b7c1e181eb16660f247aa430187562d34097830116750c4e1d58b4d0c362d4c025844d089e112c15d83b1062610248dd8a448c37188c58f832f074a186c5ae462387562d34097843716750c0622883010e0a1a9c33b832907562d34010874b1e3240cc3118a9287570eac58f843716761acc34a8b568d670cc484e4695866a0b2a21bc451086d0eae01183aa8ce7102451a462383b2038c71644378952296a1d5c32f1d7d0dfe2dc87e88647113c22582ed0b6e1bdc81d41258662468208ec11d10e900d68b48b1f024a2dac257803505fe0eac5ab837f1526049401a8b6b095e0bfc1cc8695086e2d341918623078646da1e4c2eb16b90c8e5b584af024a00d417f8399169a1a54191844b0792110c3048ee30d66261a1e4c5470a8a0f24311cb5d05d62cca01ac03514d910de0929169006a10dc5b5461b889e112c2db82ef07de1c9c4b3443794da2c7c5a984af074a0bfa092c12516750dfe8b48125006a0c4c5b543378dd603a48da431394da2cec58f84af07620bfa092c03516d629b40928337163d04962758b5d065a2d5c19d85fd0c122c4c0928399086e2d34221840909ca14ac18941258676008c0928b3306fe1a8c03b8aae886f0ec41cc8a930ce62d321bfc44f08961c6c394919f169a23ec5a985b705de0fba196c44d08960dfc19683ab1c2d0bfe19182ff0e023f92217c4af0dcd0ad61748a24849729b45ab832d163d) (ReplayFast.packedGroup 6 0x35842398609019a0c1c3978fd30162005a1d1c47308a2180c20c83d908f60c1c7e883a288f711dc2288b871fa20c1c1ec847308a2180c20c83a3836a1bcc1d187ef14b911ce28585110c1203342f8829b15da01dc23988c31ac111de59b8bba88e7142c2888609019a17c414d8aed0a8a180c03b851508a217f4379847308f62cdc5c3847688f70c1c1fc4477978a2edc5de839912e511ce272895520d642fc1fc446990a60ae4478445188a21bcc2fe85f121ae114c00883f305c9114622886f308a7453c6b0445188a218242fe85f10de6435c00882e505c60f1c2f385350a3d11462288609019a17c4288850b08a60a6c57683f888a714546b08d6505de3cf46a244518c062adc379921721ad0e4632c82790721049e53a821112710396072879b09be049a227c90d126a22245eb8936889b0c1c091444ba0ae1d2a21bc02503f64122218c5eb0bee136417f40d983ee0362212c4b10952332a209c38b1bea0e3c704424d9dde392434b41278192049c366824c8823018c03a8ec51ee910161fa8ed287e32e3c61d832f18b10fbe256853c87db17dc1dc40fb8032120424588b481e30944845803b092603ec078887a86cb124409140ff9ef603fc1b243c98bda17e41dc43c58caa17747818e8b01fe0ee203bc7b70a1614442468077154d0eae25f8732873f1ed42f3439387ea28f21c4c129108100de5b986f9006e115a1c1c385016a045a047c08f0fd90d460ad8f98869316dc01282010e964144351847b0ed62b0218dc39515710c364d5911f12d50b7641a830085b712b4840874a852b02f4283427f865632e213dc6a308fa19b2127c21104f6174a124c0250f95088e79f87de83773d7c1fc41ab852a2fea0c9c30d082104460ee81bb098903e64448935121a05441f68ead1a39033e6498962802b033c8bc80cf0b0a181c2f786050ac60814166901b0bf6044408b90af2402215413c8249192e00e41348469002a03e416d8123128a26544978963132e08b420f86e281f3048c3dc831b05b9033e08882050c0e17ec302856302d6033c80d81d3049209fc13c80130326163430f84b9002a1ee412780f88327181c08885fb08d22702067c1110ac6081465986070bf618140c981ab063e088c06784b9070a392c059801524421af41a484690e5d0d261c2831b024625cc494809709310c6e5ee8da5189203a409142dd92e625e4115c4291b8219bc66241ab8c723cfa0c9c5a9063e04447d882051c9e39dc303856301220e1c799835f0bde17ec41541858d2e06d2088c6051eca181c00a879706a602cc1028563022207547ee82870f12056c41d80610366224c4c3819f0fa22622088c6051eca181c00a85fb04f20d4c3cb83d904d23d7c4f540f98fc6048c4af8985125606144c040d3878e16aa067c563040a163200ac2050bf617bc0598563019e09e477781d301f206d42e480d30972005402b40d381663bbc02f860702d6034a07cc56301663bbc02f860702d622c418f879f0972034e3e08348819f158c10280b31dde0752059c56302d600e40678283050a17ec303827f1fba07540e880130166044406980f903260c7c45891650c3e0c6a0c9c1ab06a22c8a088c563019e0a1413f81d103aa02cc11580cf04fe158c14281d50026074405980d301f203ec848860702d6210c25c834881f7069c0c940d3819e09fc818860702d60b72067c56301f6162c06981d5019e40c40aa88130222111484843518a5601ba127cf1d06a1034e0698f7d01f6162c24181551e261b7447940fb8ac605ac07d879f23a503ee12785f901f50df68658099188d093e3d680391f9103ee0898e8b049e17b41dc8fd1036a03ec0aa837c81f7158c01c858d0bda111408990910f1a11140b588290446063c07d81a700da0c54421437d80723f440da85630b1a093c2f683b914ae303c7ef8975035a42642d485a70ac600e42c681d9088a05ac089830723ee38c45c08b2f0e5e41ec36f8a94849f158c31580f5020241840da41138bd617dc07f83b9053612d48758605019a180c0aa87ad1fa6044c0d58b930c860dda089c6050c06168207fc0ff0c0618143d640ff8aba12d42c680398b0a00e42f58605019a03fc28587b5053503fe32980390bd603fc30280cd0772069430185a10e1a0dda07fc57f0b0a04041f240f580321e7a01cc0390c7203fc90940398072044c07a831f11620a0c0508267036a01a422b41138072044c07f86070711044e07f80390afe16140828393033a040411f831f0b3600543f34101833a08fc3d440ff807217bc2e385c50a4e055a07bc1a921f500e601f803901ee04046078a3081ef00e4066857f0b0a194c07b85a10bda0ee43d4879f07c903de01c80cd0b0a161c31886390f6a3dec07f80f70142099c90681128073093c0838f7b0072055a127c37d0afe16141278383088a281c3fc81ad072700e41f24383819a1f0c7e8805b006e00e4514424f819a122c2ed824f088a016c8d1818f09f20f921bec0cd0b0a422c01d848b049e111402d437980fa02621bbcee514c500d601a8f7e86e700d471f4337806a1d52093c035024d0cb601a8666864700d43a9431f8bf617bc1dc41018202181c85143138b06162c2964311850a084a087c155021e428c09a8a308603194c2c942d98bbe437216bca110cf908766e7844318d9065e433882d105e))) (q (q (ReplayFast.packedGroup 6 0x208a186c927127224d473e8928856f067411f8507035907066b48c63038233aa154c1450892235208ac11506c908be32985f300224624172413b9ff6435208fc4a72019037e0428041014d006e4cc889b023e268400c80df02460c1c0208155135605441ed813b12d60c342aa82690e8a1d1c3928e2906ee10f44d3905f003625644a580af082504ee06f8fd10245037e06f811f045e038c44d83d500be262409d89991342269c1b7897b17d229cc4ff413b81c6017c44d83d51312266421a897b02762f52117cf6101bf226c0a48999023e26844d5842907b6117c3a1868d01be056c71e893721da49a44ac40df823e26844d583db01c625ac18680df2039047e08f89ab03970fcc8df411f9332047c0918429039608bc4b58799055226bc1f4912f04663c144a5893715ba2562154d17907ea41fc4a5822d126d08be0e5822f02ae26ba117ce3d126e10a444d8151056e1d0c34690ed023225620e5c4290b1e16a42ce894b135e0adc1f487450f0e44bc4b58e3d126e08bc2b885c0823f266408f84191fa225ac0e587990b521674633894a823f266408f8fd1039725ac79f8157129626bc11883e90551047e22d859d01fe26bc134828307d20c3206fc96b0b4224dc87882690246037c4bd85df12d60064863894b0462226c4d787fd0ca6161c58583b90c1e069459b86f307aa072a06fc96b0ca225ec09a80df134e107c23187990e8a1d04392872b08ea26844cc83e7023e100c00d82d105ee252c56e863905a60dac4c74475a19a252c11889af0ca6161c8c444138e5a01d4030814487ab06144c443d18a7a24aa16bcb0d08ea42da151c2a30369056618e805f07bd04ee7188f3d0b95043e01c8a6481a300fc020917908dd0296020810e8143104c62040419fa2010406080390b9d010605080a5060e055400c80c1016e1eac09d80d104ee01040308a191efa3f2c0ac82d707a21cbc6b0889f138a1f94249820902a201d471487471a3a117c20d8a1487a33b241ea8ee3091a0b8a16bc0b70c5218c431c882b0c320f44397881b1ac20b5c5cf91690dbd056679f8ef30b4605622d5c04b09f607cc45289e113b6277a2d3cfd10032145c2878515021e0ddc25b8b93077a17cc2ff8b23107a2a9c1fc45a184e2048a054c87d08fa02a223dc5b9197d0fbe329847a861703646b8426f84de0c2a005c1e100150e5619483ee84930e541244599895a398a1ffc62707fd0f2e2cd85d08117022c1e5401f90ae007a059c1130165010e09a80428b270ca45cb456b8b9e2ea20f6c63103d9159e096861c844b03342b540438252010a0e2c1c504491596275801900ee0a4454083190a5616941fc80c3086a3da21e5c3cb109a45ca2afc4d9236512464e688a31e5227621f1c3e301b212445d0455d8da220822acc185113914f60c288888a4b2274117888a877f0efc08a812289e700e418044e99f5a139e6b083a7184d13960fa81ef186907e60fc81f7181912de02a87e70e62099a252cfef0101050e2528142895733742618da0893327a4500822d13a9124e24988ab114224e2249c9b7136608bc4de449183c22e5223dc585179111de3c28d5e88eb0364586447388e600a40108bd088e72f8c64e41a58ca606941dc4045943200740228e408107115c09d8083014d11461b0809305c90fb63bc89fa803f2a7c5cc801f18010f5e25e813686af2dcc00c87e700ad0116022814486a303b4091434f87f640d219dc64b0c8e25aa185c0c91f7103f6256872081e707d464a4081819a392401d80f301fa0eec00e8615034e02020f3c4bd15a5036e1848af8818f3d940639111059a120c240916911c9031e0638f65042607fc46b8938818f0b2c166849f22d23d9419d8351018220042e781e7014e08340db835b016e02f404a80cd13f61de41a784190296048c44e896d0616031c06d80dd01de256c4d48fb30d150c2e13b831d061626448b08bc71b2632543908d9483cf028c04281e686a30cec1a0c0bd016e1f5a19dcf650182029440085cf15e105c60b8874a80171ae4354821720aa002c0bf40f981f224e2132c1f70b72322212ac5eb07d9050e177907d1f42050a0eac15b06a2231447941cb97a22fbc175921717b50616027812282071824066860301f60cec3b781030c120d6c0998a85030a098427381c7836a11d40d641858266040c304835b0bfa180c5428519036a13a433880b516563bcc09a826503fe18da081c133015e18241ad83a3019a180c24284b70a2206d479f8ef30c72487c0818185038e07fc167893903aa00740e58c6b0fd6203c5c341d58026062c0ea41c785ce062c1dd41859e7e18e477980af019a095410981c7017a09dc0c2433b8a8a21ba099c6090266033442e8f3e826704cc304835b067610fc28a85170a1e0e8c06685fd0be2180c55383f9107a06d41b385330fc610fc30480cd0a1e145c3018aa707f22bb4058843906820b8c1eb43419362030410741338c120d6c2228341067610fc21c85150a2e143c1d185fd0c0603341ab81b506ce220c2288129026604d41c4855f0e5a35ac1b182e11b061f12228c0cd06ae2ea41098ac308ad0e8e30185fd0746143c30480cd0a2e201c21f847308a217c420c84fb06b611dc1ec83f9140a20f428d8979149e492c4564477819a201c4e08d60874711441d18b8708ed0e8e30183a30b9e) (ReplayFast.packedGroup 6 0x3372028cc9d03d605e46be80311876008425681750d421d8c8418db10212048c3528675048a012c27d8d4500f603bc0a3814900a20c747478409088e18040608e4280f700840f581870aa2138c3478771095a05d4351876b062e15d42dc82b48063327425684e3004200c4237874b0d421d8c8418db10d3a1bc402584fb00f634641a7d1fb1362368c747834e80f732743a5869d040202542b781b700f608443f0407b80f63372237cc9d0f0a36b2231cc3b059e207a22fc55100162cb222dd0311a3110f61018c3a83cf36846d980f903cd10867928fbd1e350e761638056861f285c51d85d912d2449c2e18a1685fb29e416642b783ae4562120c24119210aa60fa81dd1841094e1fd82fc838738346fb839d18ad06961ea8c56833307dc8334049816e02f402080c10b9e06d48df8c63009215ac07d8287010a094c10c81448093030405e80b700821f5c00c83ed13f61b2c13b8049056e242c3de86391f5e2c9c3978420826b00640368507165503ee2e78c6305ae24e206ec653034901160208045010e0374053404580821eec060835b016e02f400c804501f6141c13b813513f63b647cb8198808b010405b80bd018200647648363008a18a431886391f2e116441e806d238e06d207dc0410f763be42b780bd016e1f5c060835b012a00643978d610296048c154829d01f607641f689fb17562f0c3ef81c30852013c22f89410e8a1d0c187871f0d1a24f41d98eff12763b72154c041018235847b2835b00320b9415481d907da1db2154c94f102228fa022c0bd016e006405180c11d920d8c31c804481bb02f405b801913f609dc1f680c106b615847718edb05520374034843d0b16177478f853f0c06122c27c81b4887b0d6c32a81b488773e041c2820c884326746f942d9a43a0b646db83a918750bd65fc82f50ead0f3e2c68f970ac20f3a187c5dd061d104e534803d22a510063d9840081cf2eec0738d3687bb35645dd8d670b26322a0a9c14f02a6226218bc4ad13c50bc63c486071d690ad629186470a81065e17883dd010e065a0cfca031d0e2d7a0c9c1b71e1227c206dd2450246405c0ad865f22b606bc71e884501b624bc060917902ae18e42e2863514e9036e1c9891b01c6064c497819f00320e4c8bc85cf0afe161430386050796127417280db056a2f8422c846e856b0b341a9419f80be05dc223819f17d9064e071801900360f2c17281931302017c0bb82cb17d62f6c5e882b5062e225a0c9c5dd079610e452681a50e1615fc2c287a7032506963d785cd1e76069475d43e5a176040219fc33f00bd0f5665d8e0d1bee0924702439f80821d9a1c3c0411c590df6089805e86df05840b38c7e85b30bd490e4137897e04da117c2e31021083e3048f90821f177c4a740d1a48a043c01c801922222a9416c8285045e09a4329830716160ee40d2859d1e7a03e4068843a821f0b6408783070072194c222843d0c121bcc0818041007e462416781ff210a42441f2844306ce075c1c3820f0b56317421042cf80820b3a16cc0410072173c92284f3087a11141ec80390ca60b641b787f506220fd48bc842086df0f641838039062229844dc410f8032043c293836e821f006403b810e86df474c288850b073d0d963818f94864f030c13b801c85d701841b441c7816a3cfc314859f037505967078bf3197e1e2c6f440f98dbe010c7ec816524620c9c07c8565231d03e61b280431fb2059436f852b003230f40e3832721ae432c17580790182311c07c836b19020dbc6528a330fbe27fc04c436f80861b7c193856524610d960218fd902ca1b7c2958327246215948d643279eb6010a0e3c6df21ae432c17580431fb205942958019187a030462381412371010e02181b10dbe071c00c80bb0186175c39688150fd9071e0e386df01f20f640cd8123064e0d944e880e706dd0d96193804301f20dac239880d0dbe435c86582eb0a6e0f643328ae50a2a21fa193c043038e03e40a5836b08e6203436f90d721960bac29b832706ca2b945bf887f0cf2151438487a112fe245c43983f313050c9e86586df21ae0bac0a0816f0d3a1aa40cd80f9064e0fdc2ac432794560c7411884ab057a05da0e3c30701c61b7c86b90cb05d603e41b583d90336203401887a5038e0df406082ce838f106474283270522071a1bec0e306fa0a1449a437d84d23ba48168926838f0c745ec40438086059607c81b48087432c0b2819d06d61b7c0d390d705d6050423981750d3a1aa40e38dd719be42a40bd8215042e2c0402187ec85d70df436f41c79542339c1758cdc83370dac41141658dbe030462390d7219607d41b5819d01f2066c406869d0d461abc35486c702ca071c2d6825f07aa1b7c0608c4721ae07d457b8aa1160236841c28b491ba1071e00d83d9038e1f7c2018f250e121d047f48bc307e60194290835d0d5a053c4b2440392862ee44c841c79e7e02d431c81c70c6d03e686b829906d61b7c07c85ad0182311c865814108e607d411c43d599ce33748318cde81f31b7c06081af080638f43c48c4707aa03e2201d0d702820a641b58473188e0f5486582391f4a1a943768fd11c7a0d6c3038d210c82200c29e863c87ab435c0fa90ca86fb07d41b7c0c1188d0dae86b86df01820b1c02b80e30032007403c90cb0282311c0fa837c86cb432c0a0880d1536)) (q (ReplayFast.packedGroup 6 0x351400680511a32014c02ccda31d1e0492029c02f1b6a327401f8bd121aa1a743548db3000633d427b819d19ba12fc59f405180a200bc01f800319ea40c412d82070f2613dc0d38456801b01440178db5193a00fc5e890d50d461dac23981411b6e190400681e7226a1fc42e78dad184a3462028cc9d00a230ec0fa8d4480a332746a281f703ba014c22d8db6807f000c67a8c9d007e07640288d7d01e234640ee8d4480a332740f78d44807f000c67a803b1b6605a464e8e49094a038c61d801d00f2126a018cbfd04760a5a017cdb3000633d40b48c9d09da3514017803f00f6014432085bd096a36bc66e80310a6e15142a3829b0362213c26c80d31ece03e402989048063014432084b5000633d43028a851afa044c3018e490a622f4411d803080a301646a2805100a6026434f866b005e24e46d9800319ea050466e91f3097e253426882170a6e34640e4851f02d206a40c5801c80f7000c67a8c9d004a01ea04ccc9d1a8a000c67a81411f4a05d403dcc3b094a11ca02ccd4500a2014c64e800319ea050402c8fa502ea30ec7f7847280b3000c67a805104a2346434e8d451b6618146db800b19b9014e0018cf5193a07bc0ee8d7d04a23462028c02f1b6632746a2800319ea14bc276918117fa03dc58c886908e6390466e805103de07dc6be86051b6d01460098939223603e41718b2f08ae123415b403f805e35140018cf5193a00fc6db864103ee24e4029918100a1014e12e82590419014664e8db31a8a00fc6db81f708e605cc352867517a2000c67a814100a218cc31885f11032145c2ee8db11afa29ec0298da280a301442398059150a17c42ef853080b305a429b81b10e663d9c25d83fe80a3177c8c0403f8c6618c412a402f800633d401f802f0bd6444201fc63909e215145908b0b10da011c301834a805f36cc64e8d45000633d429784ed02d200bc1508fcf09ee0ee42398e410f6a480c25a8da101f209946db402f800633d42768169005e0fbc6db402f800633d429784ed0ade173c01788690fd900be6a28c9d03ee15bc66e85ad1b66000c67a81410ca62adc22f8d1904a2183c01f8b3708e6485c0f3400d9b6e36d46be8c9d03fa12c449c8a97226a083423e8dad145a26c474784090f2d000e6a28c9d1b6600bc2d680511b6e07dc0018c3b054e1a8c3638059001a351464e8003187600bc2d6814100a236dc0fb81711b5a009408b8d190aa20f3202cc215046d003602880030422351464e802f0b5a05046db81f7187605c46d680910b9e15b42024003805e000c6da8051001a35f403d85ff00b101ee6d98c9d000636d46a280511b6e00bc2e7807b0ad21a8c3b581f70b5a05040068d7d1b5a0c6c3048db080f700346be809f08e501665859189080d01460018db5001a18146be402f800636d40068d7d0c0a351464e8db3028200346be8db70c8207dc49c8cdd005e1d643ae800b0d4e34647d2843c805f36dc0018db50c8233746d984bf1a8a05040068d7d0d02134407c85370bfe17cc140827d22ca20aa007c00b042e1b0a006cd450302327413481ef001a36dc3208c330fe2153c0078d18801b000c6da800d17a200bc018cc9d1a8a07bc6d991eb0d461b4c301827301da36c2017c00d000636d411d823d1a3240c41348603077d00360018db5193a35140f78db323d61a7435791a51b46412c68c8ec3047640c461d800d01c605041348181030e003e33f8dac801b048c59b80eb1b61000e64e84e3001e00346be80311a8a07bc6d991eb02da1a743578189000600bc5168273063a038c02c4031801e32742568030801b003c64e84ad001a00c65e8847314e1003601b8c9d1876009400784e3095a35140fa81750d3a1abc80a818917a2003401787be801f08ec077800f006201446d69027042a32746db8c3b0e961a8c3638d4503ee01ea028cc9d1b6e1e1461d4031801e36dc64e8d4503ee03bc11d84e3095a058458d808500623ed481381d704060aac2a58d7d04861314619869d0d421d8c0288500806303bc0188bd1001e36dc64e8d4503ee08ec27184fb01320b9c0d086bd007a041c02a81ab125502666db8c9d1a8a07dc26286a10ec61a8c363876b042a05ac27d82031afa3a9c18e8099020e36c40d591bd007a36b42f1843a813335146db8099017e36ba04ccc9d03ee16ec11b400f9a8a3274077823b206230ec6d9856300622f440fa82a70d461a843638763028e003c071826d15120c7411a8215210d003e077823b2062327425681871b663274077823b206230ec0fa84e3004a0c5c29c853b095a051c12182a70d461b1c34e856f036e2c6c6d69027042a026411b800f0b66132c19b855b1681061e61d8c9d03ea0de20a3c0151af903be0188bd1193a12b468c80ef187600940f481750d4a1a1c56280e3028e12b438841798d421d8c5444147863a017a077c03117a208f401b8d7c80a314740a34031993a00c46db90d50d421d8c028804b09f62a24303879680a300c46db804b047635f411e8d192062118a018c0511a3200c461d8c9d0042012c11d84e3095a13ec58d8d4503ee05d40c3869d0d461a84378876b0d8e1d8c8418db101de35f412185010a46051c89a834f1b59051e2d885b50b720dca077c2031f6a085464e8d4503ee15bc03dc641046d014664e8021095a07ac0ba869d0d7235140288dad05f6) (ReplayFast.packedGroup 6 0x1bc02a80f101ca006428a850b0226181402f85450e1e02fc5c3800317762fac5ed8bef173a0d6c40b85bd20c501be02a85cf18c603c44be4055818245a4037847300aa000c07880e50a6e180c53080ed063a03ac077915707a103be5dd8bdb17de2e741328bf281d701542a385450c0629840d981b100de10641ec80f101760b3c1838c81146209a4075887680df01541a3811c80ab03dc02a811d01dd01560d880a50032015403780bb077903de1ce80ef8a8e151428a916901e203bc1ef896e81db3d540768cba81e303948b480f881df1ffc58b8a811c96004c20740ed9eaa1fcc65440eba19e093a06bc0d70fd90396075852b0caa039400c81ed00ee179c2d281ba81d7039428a82cb0caa006408e8077018220e44158b2f05c206cc2f885eb0786045431d8baa81cf466402d40e58a2a3cf407282e10a8e151417289f910aa123426391a51d96179c3ea81970db229244c040e58a22039405a8b05036206cc166851501d603b40738d3708a60b3c459895081db006402f8567145d03ae2a2801909da3a844388aed08a9039e3f1893f0fbe2504305818500062fbc1778bea81cb329c00c81ed103101ae0358a2e817f145479e409f8012027a050cf65006645a4180409f98aa382465c8df500a312c40b8403380663d942e740339eca0fd4585803305960b3419a915e80671bcc1fa8c7d057616b4170800914c2306416582cd066a127c0198b8f17de2fc45ce8bdb17e62f7c3a58a6f097a058415684e10d3a2fa434d83850aa22ec2019c2cd090a127c1658335063a31f415d86f30012306453083f505c216b40288cbb180a32f46548cbf196212f453782ad0066138465a838507020dbc43c83fb06ca1d42028c2cd090a127c1658c7d05761bcc0048c1914c20fd42d6805118b2383c5378df908720e02028c2bb0012298463e8c190de60b3424f82cb066a0fd42d6859307ba313c6f28de914de377c1c280511a45026627b8cfa81170aec004407f8e5e0fe46b0407b816a0e147e08ed280b32bd465b4053857603e4558866f1976322c65485b907ad01360738c26808f09a408787fa807f232c182837a8063193c19d896c8013000c00080c11eca00c437982cb06860cd4166831d18c607cc2b5849f007e00240b78c330d3a1a8423e80470de21d8c7538d6b17e2379c1fd8302808f30cc2a7804717d100267b280310de6173c0048cb6808f30cc010847d0a9e28b46fc403f9c1e2fcc6f48b97197d00c68b48f650c25003e0fe914680130b3424282cb1eca19f47b08439218a1cba003c5e50fb9000600180011eca001c67583d90b9e339c2db8c7119b207dc49c820319ae1544004800f0742339408488cf11ee22dc028804d1749003e3e78ce68013001c67382ed19be3d9467585b718e20f6466c85cf03ee24e41018009010e0b3417e808b090212243de80bd128d00260fb85b719c20e3c0188021006e2e92003cf6507b2001c8b48ae30012076410185cf18c6003c7078cbf1ad234bc10b804703820bb46ed8227007e04446fd403f810e00fc17e40479ad234bc10b854b090e021c7698ee3016a27b401fc9f307b20f9c16589f5086611aa007c3d918c6080c0ec8ae3001e00fc2a5854f0aa234940438ee3008e0bb41668d1f0902122417187bd1432115a023c1d9097e135201fcddd0859003e645800f18fd002601f8387001232d41c79169197a001c2db8f65097e058c1ec8387196a153c01b8b9d01f601641dd8cb904421b6c658804718e90026003803f0b6e45a47b283d9070e173c07d893900b207dc05080371abe2eec6b3854f001100fe7b283d918c603ec01f80591c1100fe7b2838707160f642e7899a800f3d941ec8cbb1c1a12c402986f31aca318c01f8e0503ee080c1d08d2b1ff2085c3bd87830d721a9c003904e80a73d947068cbb07b2014c6958203007d0166101813e80a732ec25881eb02de1a8c3b58a771c0a014c4678bee80a7382c65d84b103d605bc351876b14ee381401091cb00a604946f24053825e0cd46fb838f130100fe7068d650b9e318c59c402b894232f2000c003000200ac04f8f65059a32fc165831d22d2383c2418bf3007e33fc789886b100900fe0bc90d480573d947014009827615ca000c39f006e000c0008387001234ac6828c7f176234942dc80210a9e0f32004c56f05ae0e1c13481670aa200fc57d8cd919162eec6b28d5f097e12c401082b100fe05d41aa869d0d420b34165916904361ae434d876309060c746b391ff09c6138411d8cf11ab205f419a80090056358c07287a4807f0e1c01f8cbb19ce2fbc6fb821715b500fe2b781e10b7224e406085ce8003000c0ec8001191632ec6388c7f0b72003a000c1d9007e00040108bbb174a2ec45f78217000e1aac0bf403f807e34ac6828bb1059645a418e837f1a5900fe0ec84b102ea1a7401f855103b212c40ba86a10ec60b2c8b4805319b22eec6b28d67097e1a646ac83351ac6420c678827d17f9014e25881750d3a1ae4354805119ce085c17d84c31bee04f46eb40518aa216e41e6403f9bfe338c0058d60806312c46618174801b0094815811f0d0a382c3519132800700bc6da8c9d007e11cc02c800d000633d45fe82511a32014c6a2400d805e36d464e803f17a205040018cf51afa003461d88dd072a00c46d1400d805e36d464e803f08e6)))) (q (q (ReplayFast.packedGroup 6 0x1d40778e6280ff0154306402b80fe00ac63e8002805701a429b802701520c7401540a9857601a400e80550a6e468c6e78ca318e60b1203fc07f0006009c00e827f00d2007429b859480ff32e403f8055097202a42b080f523a502a665c801d0f9a32c419284e100d201540118537196a13fc3af87610e2a19ac3fb8b4680ff01a400e8055004614dc05480030f9a01fc65840a9997e02540138a61015101fe270832501de13fa034c069009601543e9819b05963d9463e90ee80eb0aec00e80551946178413f401d80aa32f402a8d67003a000c2538537001231640128f651c1e0eac674401d80aa14dc03a801d1c020bbc2de807f09ad007603a802100320154163801d0182015c03c8c5901c607d424d407f8eba1a9c46f407580aa359a015d1fd18e1008e253802a804300840048c190006015429b80231aca322c6b38c2715063d943518a610ed619ec7b28d6908fa13843ce8d590d2a358a011c05511623cfc02a88b10042000c03f81b10012002c0348023036619848c782230a92146c26485370fc6100c0668f5f060e019436c8f6505960cd40c28bab06ba08440b283850b72070a011c0551162008c0d98055116203ac11180751e7e2f0a03ac1511a3a1d1c7148b7f00ea14ac17540eb92da22744d68209124101fe32d88a680470f6456c87da8043008402a82bb01f2329c2a491ad0cc2008c8a9845308e2030464c83c300fd008e02a8021036214dc00580eb004632ec70591dd0133138427180991bc9008e01080eb00aa0aec07c8ca70a9219848d6800b004614dc17780ed197a32dc0608c0501e22de463a80f715d632c207bc5371066136c148922a81e30e6c1fc83c3196903b646f86a10ec6008407589b505de015415d80f9194e152433186610c8a46b489f88b1036214dc005866506a60d3420c84f701da03f48ee8e630b66137c26e8ac706461d0479f845d178503b602a8e0101820fe462c83c3073637e2075c055057603e4005831d1a920cbc74691e90f2e0bbc70080c111f60fc44238df88043015429b800b004203ac15d913f1a9247a446f869f0cd6242408640eb80420c741658002804306c400580eb00aa14dc0108cbb1c16477427084f71bc9008607684a700422a0c350869f0ec619ac48484d308f2140c67440ed997a128407680ef8ec219ac4848c7081db32f473284f7196103ae02a8537001603b40108cbb01d631d2076c0ed18ea33f467d84a7150641748ee40ed81d632ec42d8e0a81d703ac65e8707097e31c2075c4a71cce1a8434f87630cd6398c4848ce881cb015429b8d6719162b94678400b97de002c29b8b9d01ca237c34f866b10be2f6c034c055001b329c8e9400b977603945ce800d17e607dc5f78b4517d62eec5ce8bef1006002a006c0e505760034034831d0f46180c1ef40699776006c03480e5173a12cc15d8473036a2fbc14c866f099e0bbc5f58239018203aa006c0ed00d206d414c8bbb174a2fbc0728b9d09660aec2398c770d3e19ac8558beb0d461b1c00c8e8d17e203041488b8f003a07d403c800d046a0a9410b8091176103b600d8bf100d203b45d384e301ca0aec2398a2d173903b607282bb030213dc747834d122e224c7a8807080d32eec0348beb17de2e940728b9d0c422e3c2de82ef057611cc88d81ef03ba2f1c1cf8bb081d707d45c7406980d216b40ce80e501d62f6c5f790090eb21aa45508ba480d301a4075c19d01ca2e7425980c117762fbc5d28b8f03ea3e9425f8b490d3a2fa435483c302f6085c076406981ca0aec0d780f900d22eea005c0e517e612bc01481f70ad2418c34e86a317b61dac07583c3174a002c076c385176103ae5f980e505762fa42668ab881cb00245c780e717d603945f98b9d0e962fd41d486a30ed62eec2dd857681cf2f447b28b9d17de03b407381d901be2fd2073cbef17e603ac07340ed97e603ac1f180e781ce00245c740eb80122e3c3a58bd118c21a943438201037e2fa407680ef078603ac8b48bf081df0e148078bb081d703b40048b8f0e961a745e88c610d4a1a1c10086a30ed606fc5f48bdb055a12f4165831d03722f1c0758bdf066a2fb4225857708fa133c16d40eb85960c7437884b102c2138434d8551176226c41fd903501d62e9a076cbd1239600245c78bd1075e2fb43798bf10e9631843528687040206fc5f4812f024a2f7a075c2510af9039e63080ef17e60d245f58bd118c205cc3528687037e23645f440e59eca2f42034c069147d02fe03480bf036901a60ce823f00d224fc11f8a3f051202bc79f815d0c72039413b869681cb0a2400e4069927e02bc0e2828900d225444be8f3f0c723bcc00e82190d2e09340c78869064e318c22b80e5040a2a644754069946201a400e40e5927e02d439740bf817e24fa066c055231e439a05fc05511623cfa037c06f017e01542878605019a17ac30185f701760d6c0da83d3037620f45cd8561020101be05f8113024601bc7b280f880df1814066850f0bd617dc469860308d60d6c072870f107a01bc03f8a270f1e10a46fe40e58c0611ac30280cd0226015407291d50a25039606683cf04521cbc6c740bf9e7a01de07c896e80df23a439740558a2a039402a852b06d204b49188019118e01bc32a807702563b544f383c5017e03e45c3893f177501be29580e680ab015400c807680ab) (q (ReplayFast.packedGroup 6 0x8441309027000900b600c806b00e61814631813301ba24e4530808b005e015400c85ff00d617cc302850f0a2e06bc024802d105614d409e402f80d6145c287805504c2006415181b524d238f40398605005e3ed407d402f80d604cc00c860500aa06d471e807301ba2984634401980d6145c039805506b6143c0da812b003200bc0228048805f04cc28b831d118a0efc0d6890b00de43e200cc05506b606d4035850f0266145c039831d1e2601c40d48377049a00bc00c806e805f15ac109816922d500b6035831d005a00bc53091451eaa060403f407380d604cc0608073022618141ce83be80e70304035813300e6169c1ce407380d6143c28b813b018204cc8b4831d06960a441338055005e0074530809122b2049c494801b030206142678ae907623832035c043023a002c03582cf0c120292035c04300d603048b4802f00aa41c45c3817701f240dc010406b8182180c1be8605077d010e02a907100e63cf4021807d090605e40058c6312fa03e446482e500d602062ac898a80fb010c2e78f3d0086015428c84eb21d641c42218c6312fa03e446482e506ce390405a81b5025a3b5413c828103a203ea039c04300e6017c7e88055050a0c441068081039e087416080ff142501ce02f804300e604142b54073808629842e78c6880870df408986050c0601cc02189c080e7002c6c783511bf9010e6e5805520e21e8c1be8113147a002c79e912b05be03e45c3403f82424932016cfd90085009e63e856f012a298415d9023005a009c7038073013e109470281610e960b2c46c869d067237546f182ad097a138434d803f0aa234a2039c07307520ebc6fe4073805a009c012809514c2408c5ff81e4804f0254530802d191632e465f83af197600740138c7105aa31fc01fc2cb0afa26c419c8f32804f32ec0018027085e34d402c83c3058e0b84228808f04cd00b601f8095005a007201fcc6301820612016c181012a29842d6802d1c1a12c43a586a30ed600fc6318d651c0a0b2c16683af038e2eac19c84852372077c13a82fd00e634aa01fc4b1012a298400183b12372318c1638266805b009404a8a6102e6318c34e82c700fa1aa46b48e0919d600fc14981c7000645a416588d9106e0ce46ed8de9005a10dc6978d97022e409c02b8e5d1f0500fe04a8a6118c60b1c253803e80fb129c16385b91ac60ebc01fd1b904cd007600281a5030205fc0be4005988a2984002809d197232fc65a8cbb0946232c158854f00fa1dec3c0877d007e1a1c376866b07f60ff43488cb10016421465e8c7102c612fc268869b09fa136c098801d1d0d027600283d5094e00140128c4514c205cc3528687030637ec074809d1c05060e0128bff02e500166228a6118b6315462b8c51180a128c18d877b0f061c5435381730306001460c800306f61f341fe8c4e830b05f462b418182f632ea0bfcc6314c2069425380e90b72357c1248d6281d337ec704839701c603a41ce800a82fb0644613417b88f6322a0a7c14f110903c66968df9197a33f48a18d9480330064078406b803201aa003c019000d05e600c871c82eb0064200417180320c9a06ec01901b905be00c855e82db0064289416b803212da0b4c01907d9059e00c843082cb00641894153803216220a3c0190e59050e00c88d2827f00644fd413d80321bea09dc019154d04de00c8b8082570064123411f803220f208ac0190fcd005e00c8016822300643de410f80321ed2086c0190a5901461008050821320941548240820f312412b82e905de312a07ec1f1012e23aa07bc1030be20e8c42a80f9127d03c62f5841d05fd03be19082ef0cdd03b6006801a805b085c016817e81d735e40f58d0e81cb197c1b640cd91de452a054c5530aae0c8a04ccf65000501fe6388137197501c600c80b7052901a602a91d280cf23440f1404b82b6065201bc0550fa500ae02a8e8080470e9c0a14021a4360e641d88c50801b06c4006401d8672000a006c055001a382c6b2801d004202640068cbb00aa382c29b904323ba07bc0fa800b1b2600dc62b402180aa003470586c100aa0034705833106562fbc3e68002803b008400680550a6e19540d881b31c1632ec7028e811aca00743068e0d04d207dc7b18505111e244c4b086c102a20bdc208401d801a32ec02a8e0b095a359432a8e810a9206c400c86070f62364c3e481ef0d422224486892d0ec6054400e8410804306cc32a800d00aa14dc0d88e0b197638142a48e811aca149c01089691132054c48f898d135a104411982f714d61412010c307087e017c010401d80aa0034705853705ee29ac732400d8362008432a800d000614dc01588df0d3e19ac0d9805500461524740851b003a24644b0889506e22424653836a803b01542a485290a363a0400680030a6e00ac46f869f0cd6217c00e86a10ec6218c025802306b21c4c3418071110e068c033859912120c7408e88c8801b3d94006805514c90036006802b00fe233c859883f00050036034800d057600243e6802b00aa008c29b8a6100fe233c0548c5b1822309c25f8198815300ac00e8055004614dc01280cd015233fc6f48e09064a2b92066c05516aa0392054c025037a1ccc25f8ce4801b0154006836a80eb01041a0406980aa22c40108417168500ae010801d00aa008c29b8069005630142528c750012) (ReplayFast.packedGroup 6 0x1240338447016644c2033c0071f2e181c2068e870092048422340498c0e180c0038435087e0c1c53d82f100923e5c20683191d9e004c71c8ab300ce253c0cf892a809310fc21a85ed0bf2162c2c1804902da00440a9404985e210fc21a84ef14f600ac0248861062901260098696801b003402440cd801a113a065c00d1fa5031e006862e813f003431b409d801a209a046c00d22c9006e00681230036130412540898f8e07e466840338066010a03fc4e7009d01464248402809f000c000c0010111003e1cf80c68003013c00080091ab213846458c27004a003c6318e31063a28b2007cc271ac2003c1d4807e801f3d940468d688003013c03f8d650942322c6b085b700a2358c1d0808d0002003c69b408d8ade322c6138a6118bd01460978d5f00a20024613404f809e01fc64586950012309c6b180dd059611f418e83391956039a03ec20100f901fe7b28d68809f3d946b480c1184e3d94094808d11b20b2c6b28c8b1ab2354c0b0874b055e138425e869d0d361bc42a88d0513620fec2be807f009e3cca046c0c1184e11dc645408b8402309a044d1691acd01fe1948c9a80fb0ebc04e4069818246fa027c343001500fe215804f007e2f3a021c0070b9d00e601983d901a200640168269126a27bc091814d005a09a40038653036609e400d89250602193406484191d2a0f441478933125e417c1c9893080670f6400c802d04d2001c329828104fa00e488e884b060203a420c859d0066275c021828f011227aa021c93d223e267c4ab89490daa269201cc3d9005a0a0413488f4806f001c180402d800e022c6424007805a01a4003402d8b0a15fc07a8007800e17140ab40079b96161c01685852426043c7658039000e015c7248864800f16141668587006e00b451e8ecb000e00e432e879706a6048c02180f9143628741ed822a8087194c00882e3242e04c201bc0370bda181c20c857f0b0e194c02183b90b8e1674019807d1db621546c780031b0a027c6c6407da2b6405c61a9217102212440798d36808715fc2c28101021a00dc2f686070832001c2c380390ca6405c019915b0726125469b8003008630d440783a701fa1242021c497010500de303857f0b0a00dc08080f50c5900de30390170b0a17b432983b9021e1194303857f0b0e00e44a7808d031a00ae00681b4800f161c01c80db027a001c2d080cf11d9001e0038607006e194c03e83b90b0e036c2e384650b3a34dc019849910aa2042003d15b0b0a00dc329807d0772161c06d85c7008616742cd8465027a15fc01c861104d200540a1800709322154166855c800f025476d8007005603341168138805700ac11688a91e5227c2015c07f115e23b44f28a0b141e283409d828d0156032c345868d065a1d0c0328f1b141200ac00d414381b600dc03e85c70ca6456c1dc859d1ac2050c5058a0f07c228020a1c585006e01f42e386530772166c2c380db0b3a456c0218611028615fc76d800704d2053c3718996829f00e401b865300fa0ee42ce915b0b8e202442a8f6515ad050e01c858701b604f401b865300fa0ee42ce915b0b8e010c30880151ac2161461381431b9a053c0f48d0b1a0e057c1da88551a05057e5238a45083e24020a7c59d0b36323440482cd05ca2b5a0a1c039006e194c03e83b90b3a15fc2c2814317a626047918e3111f101f603e841922ce161c03780370ca601f420c86110c72265c0a78269223e0f64909414f8afe161407a801b132e01f420c80db0202246c0868039115e241c504815f1e4a423c17b82d104be2f4a03ec0db0afe161408080f50036246c03e915b132e087c15f407d827a036c01c807d0b4223b203ec57f0b0a03d409e827100f9050e2ce91ed021d04f62c3892e806f161c2f68037027a459c4ef413d81b6161c01b89cf007223842ef89c904da17744ee88a5083e3ca201bc5df01b6161c01c8037028630a209dca0f141a416c476403781b600e409e807f02761b2436b86cd0e92177401b801b132e3cbc45789071e3504f62f69166827717742ef85ed01b6161c01c813b22ce053a06dc1b301b504ee2ee85df0baa161c01c813b185227dc506813d1cf6236c4f2414f949627f44718fbb032639ea0a1c26b04e2239a09ec26f1f76240a09dc6310ca617441ec858700720a644a7911e81d30c7c0744133817e28fa018c537006104c62c28174825b02ec0b8412b844a006208ac041022904a627d8ca082430104409411381fe3a2a02ac05520e1041607f82830cb23a2a07fc307003103de016829e81a7034c1dc40e990320b7206ec2010895027e1c688be813b12b478c827b1e71023e29a85331191022e8ad801881130af40014085829a052444c407f8572214c0a7846880fb036c4b14073870a294a037c0191f2201c400c802d08ce0fcc8b4806f01ed01c6205801880df00641fb802c80d70b8407c40459eaa2bba016c045005a03ea022c60506b6010e301804508d6010a022c0550c0a00b47b285eb0bee044c25a850f028601144a7806b036a28fc408801102ce14d4117406b8bd61814089802d008a253c3028d36808b098c09486b7003100b6016804503a6015400c815d0d6e110a022c08501123e9c00c402f8fb21f1c604402d8032195c016810308d900b60ae8019803201cc03580550a2e04cc287860518c600b471e827d0092))) (q (q (ReplayFast.packedGroup 6 0x38f41ad8123002e09a448f80ed0192193402a891a8117022c046ce3d002d022e04580cb0245022e1ad811904d2246c6578910811302bc518408780c223141ec85908107221c0a88149089a247a017c02f1ac101f65d5847080f716041f24079866201f203bc27d002d01c63f680c102220384033406f81b203aa035c0891922022c6bc40678416078c00b405b842229d400b405783fe00e61098017802224bc02d890d111201ac49a801704d23ca402b401780b6243402b893500d603b44448f1b0e9a1b8402d890d0072048c14c872300ce16b43f180af016a0fe400b406b926a106c2138039024624ac499810501aa034418687e3016a027a034c0630b21016e067819d126a016c49c83e900d5016e01c803f805a0a0c091403980d224e449a80ed0c9a00e4037901704d2222401f892a807301a449c8935029a03b42148ea90e821cac00c802d0ca600e4003805b235601bc13c893312621e54492406f80d224e40168269126a053407684291d521d343708f2b124d01a6034893507d2038c491806b035e320c79f8a870c72062c133406980d224d41f481af00d501a6034893480d703b449484cf019901a61f4892704622e8a033c02d1271017601c804280b7001c14740598162020a02bc1af124d008e14c802a803702e483c82f480233d840088657060e456c0ae81cb1ebe46fc03482cb139602ec07c805d0036025450f811b170e2e44178817c8037195c16591bf1ebe072c4e580f900d2008c0088e8f157e454c00d87c71251008e03891690cae072c7af86090be202a442a80f8802300247c880690022008c2fa821280473d8432b8e3d03960c1c02b88550045015e02f800b170e0b2c03540118cae072c7b0830700be3e4402b85830b16019c2f68e311d1e01dc00881370929015e32b91d080ab025c0e64027809e0aec69b841314a20edc8a9401d809e2c94613807f1e2d002600491bf003100268b4801d0032002475a802b1fb201bc07c802d01fe006475a81d9017e34dc5b383a312a20c74284815880473f64015401d8032002475a802b01fe195c00e836706be0cfc0058023004e05bc09581f307a1009e00c80091d6a0074011802b06ce13ac0b680690425008e159808c803b01bc17190a1018201540b382128013083c00c4005803a322c65d8c71097e0014386831d018232dc0048acc800b31c465d8c8b003a30148a28023196e001400e9145180a0aec0a082c70186099c03c802700ae0b2437786890eee026a02bc31d00b5009e0498aee800b0b1c00e82bb01f2301400e82bb000a05041338079004e0edc02b8cb901c60eb42474027980a31c46458c9503e2366465a8561012201ec63f820b042e270a00ec0990009002603a9144800b016400187cd196201640019023197a13841578005001232ec65f801d196e16dc2518c05004e10646388163097e3aec3a782211e7e152c43c8cb5002628dc08b4005801232ec65f80590006007465b85b7180a0bb40138ca90832173c093804f000a488c19980910ada28da02cccbf001232ec25180ed180a0aec8a280872192133c02c82c704ce030c5308a6f196a024e81b880b08920d8404940878012301465f83b1197606048a28a61085d00260438cb5018232dc0698009057602f405b870d0a1a0c7402c8cbf191616ec2a784af05861bac3b5857907760b5a043c087017a02dc286826681a7002465f83a5018232da01acc27004a000c64c83ad11fe358c0858eee804b3d9400ec0c1003a316c65f8025003a408c16583391bd20c7465f81251c1d007615d800905960ce41a183d9003a38ec6028cb9196212a41d78e470ebe1c5423f8cb519760d1413486f91ec2105447a89b101b60a0453a817b127100761658339063a0d0c8118693003a00d406980dd189e391c3b486a714c2131206ec02501ba11f451640358d2631646f38e071c160ebc100874b0d3a1a8c378876b01da2d842bb857b03be191c2d7847d0a9a34b401a89b10a42094a00ec2cb06860072069cde318aa13840128a2c8027004c08a8eee819f067401540a9874600b4081893e8107055402080c48093005477940458bda17e4003804900360c7419a80450b16020c184816502da047c00883f90e5e03e42a140838c06012400d833d008a0cd465281d908720c740038f5708e627040418cb71c021c4467c4083803601242228123010a001c4e080ed0bf217b402285830b160cd41fc8e3d061e00ac05a80bf0202034c07c40458036001c14e8445067a01243038045235202a41e482e5078e020c4e08a99024502a61af90a0808b006c19a8049083203e417b80ed112225e4210821f12e23f6448a401b8bf2181c033811300be019c003801b0bf2181c08980490bda10642b7804501520f242c7800b019e03b409181770102092c26780851ca1033e5c3800a815318941ad802a812b048c4c0809713a501160098a5f1c723b8400581e307a1006e2fc860700ce044c02f8419000e180c30385f90bda012403384090226162c00d81d90246301c0058177012a38c407c8003065e011204ac1d900220b2c0b6800309b60cbc79c8aee8037295c8e68e31012a07642b784f501da002c155800308e605dc040824b0036191c1f487450e821c7c1d98ca501e20cbc44989530b7e0a2c29c84cf099602a47aa8ed718e9019e02484470082) (ReplayFast.packedGroup 5 0x3e44eb400f823a0c7403a800b002e1f1c41889b5009d003600080750016005c8bc800d0026173c887873e801b0004068839c8003002c00b8015001a0aec0008f65001d003600a80b70016030400b801b008202f4006835b0056052c09a80ed070e0d8c00890e3061e07bc6c7400d80360054005800d035e007400580090182181c3cb8011017a010400b80ed014e116406f897713823f0403083911ac2149401a81dd0b2219bc04e8d30803b002c00a801b0182007407b8779077603ea00ec015018200241cf800b002e03641f1806f15c20c2c0ed89b505de35ba006c0bd008200ac14380530019006e00a80c1008500560058017008a002c00b80510016005c00a8021003a0754462838902b61d6c06280ad003601340638030803b0054004804d194a007c63b86a50dda009c027801d0065009e005801703ea1f8c0999223020d0056010804d003e002c30380c3004e0154052800b0012329400b8c7702461a843b18015184e013c04b89b4802b002c0d78009194a005c0ee81f502320054025810916fa304a02ac02b014a0a1c029cc23028e0054583405189ca309c0fd8d36809b001c010c01f0012329463b86a50dda0082007c1ef001e0362022c2bb00023d943e340358016005c02781dd175e346c1ba8cec804f002c004801707e207d40fd80268067013c03f89b48043007c0058009002e1f1c8a9802080631b3c56a40218016005c02d87c700d60e0c0278d6d0efd002e0058e3d017a030405180b7008200ac09f86cb026a09dc34b890b0c7201ec79f8faf21c63584099840301da1f7c0a5852100ca110435682d31345007637f8d6105de0072005c01100420b2c01080030062017c0054031850a0c4405980668017002c0198b87010205dc15e83eb024600a454c804d1c7a32044a0402984d20a044f54021804200a401282f31c7a009419c82bb000200ac0768367006223140b58e49049a242c31c8f3f0fb6088c0288bc2805338f40108f650042028415d8001042609a416689c1090a00a400c800b18c638046298e0300f22a2a014c0ed19021f7c5e18a59010e1fb2010ce3d008a0c740ec802b00062ba47aa8029004203e49118033138200d4033805302d6023c126405380aa0e7201ac56f01f209a4048803508a50086001805b00a6008461282d8808b0114045409181da1f7c5e1911f180625b2022c01906a601141a6408b8032016c18e800306a60d344da91fb0041020e0d7802280ab0104059831080470044015802300aa2454072891d07c245e448780ed010602ac2cb83c105a2028407c40558046022c4904023804626ec1ad8023137609e448880111fa2)) (q (ReplayFast.packedGroup 4 0x2402b895d0b42108c2b7888f05f225b2005c003008627040008d61005e012473a40059cea3582001c0cf0002030c05d8003003e0014013801b028a28c40158070800b03045308f65006203e2001c00101820f6400c83f501420344003803b001e23d2000c01100062704000800c8007010c000c0110002009400c8f65018200e401086b100ee15f460c801d0026010453780148003005c00f80190002000c0058004803f0f640998a3a800b02ec00c80cf07b2007c0968a3101ae01c45fe834d0009000e00c80010016030400b80cf004e00a405a800300fa03e44058034805300cc07c401787ee0172002c029002d00060008004808300040c0403d83b20e1a01dc1d9008d00d60008aee804704d401140338c2e008a018c1d9110100ae0ec881c804f2cac01140218422005a00fc1a7004500760008c04803701b40114015800232d2009c001197d003e000807300b500360008cb68017000455f4009992a00060058017000201d4022800100ea002c00b8051001600240008075001e0d5c01e8013002e00340ea873e801b00040078357007601d4462800d0056009c485804f1ac22aa427440138016005c3e3806b005e309c02782011aee03bc6ae400f801a000400582c7073a0edc0078fd1073a0c1c37c87ed07b209a4015806d1102) (ReplayFast.packedGroup 3 0x110002000c44c80ed0106001c00080050cbe0f2c001889101ca028417286de800b00040418003113203b40028007913a3f44091808524ce2242002c00107b203b400188990c9a0064002802d006e00fc422826908320214446846101921d0c3468eb901b5000e00389c10002001c04180ed1fa2048c04280690002020c0018978800f010c00280c1000e2982002c08d0001000e0768523000622647b6889c800703b429180630b221ab44d640018022000c06780010086001405b80bd004600f41b190e30019001600180430002231400480590112438c00240098006010c07680010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24704 : (runProg 6 (evenMask 217) (s24704,get4 s24704 0) p24704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h68 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4294 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1308,(R (R Z5710 u100 100) u106 106),Z1308,Z1308⟩,⟨Z2304,(R Z7043 u82 82),Z2304,Z2304⟩,⟨(R u126 Z3219 126),(R (R Z7825 u40 40) u104 104),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u126 Z1539 126),Z6110,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2525 113),(R Z7222 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨Z711,(R Z5172 u106 106),Z711,Z711⟩,⟨Z1894,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1894,Z1894⟩,⟨(R (R Z2775 u22 22) u62 62),(R Z7567 u92 92),(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩,Z3661⟩,⟨⟨Z1023,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R Z6690 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,(R Z7694 u116 116),Z2995,Z2995⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1364,(R (R Z5768 u100 100) u106 106),Z1364,Z1364⟩,⟨Z2353,Z7105,Z2353,Z2353⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z486 76),(R Z4815 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1631 u24 24),Z6166,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),(R Z7252 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R u15 Z732 15),(R (R Z5325 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,(R (R Z6544 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u63 Z2814 63),Z7604,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩,⟨⟨Z1142,(R (R Z5405 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2148,(R Z6916 u82 82),Z2148,Z2148⟩,⟨(R u127 Z3056 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3950⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4568 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1454,Z5829,Z1454,Z1454⟩,⟨Z2389,Z7133,Z2389,Z2389⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4894 u72 72),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1730,Z6298,Z1730,Z1730⟩,⟨(R u49 Z2609 49),(R Z7278 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R (R Z5343 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1967,Z6612,Z1967,Z1967⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7643 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3758⟩,⟨⟨Z1259,Z5510,Z1259,Z1259⟩,⟨Z2214,(R (R Z6979 u92 92) u116 116),Z2214,Z2214⟩,⟨Z3094,Z7759,Z3094,Z3094⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨Z300,(R Z4652 u106 106),Z300,Z300⟩,⟨Z1495,(R Z6056 u92 92),Z1495,Z1495⟩,⟨Z2477,(R Z7160 u116 116),Z2477,Z2477⟩,(R u127 Z3298 127)⟩,⟨⟨Z669,(R Z5108 u106 106),Z669,Z669⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z6424 u40 40) u104 104),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u49 Z2706 49),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5365 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R (R Z6645 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩,⟨⟨Z1292,(R Z5569 u106 106),Z1292,Z1292⟩,⟨Z2247,Z7011,Z2247,Z2247⟩,⟨(R u127 Z3162 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4259 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4302 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1333,(R Z5725 u106 106),Z1333,Z1333⟩,⟨Z2326,(R Z7048 u82 82),Z2326,Z2326⟩,⟨(R u126 Z3223 126),(R (R Z7829 u40 40) u104 104),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4785 u22 22) u72 72) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3420⟩,⟨⟨Z716,(R Z5176 u106 106),Z716,Z716⟩,⟨Z1900,(R Z6478 u92 92),Z1900,Z1900⟩,⟨(R (R Z2779 u22 22) u62 62),(R Z7573 u92 92),(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩,Z3680⟩,⟨⟨(R Z1048 u22 22),(R (R Z5387 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,(R Z6884 u82 82),Z2135,Z2135⟩,⟨Z3006,(R Z7702 u116 116),Z3006,Z3006⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1390 u92 92),(R Z5775 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2361,(R Z7112 u92 92),Z2361,Z2361⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,(R (R Z4831 u72 72) u106 106),Z512,Z512⟩,⟨Z1659,(R Z6192 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5330 u22 22) u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,Z6552,Z1934,Z1934⟩,⟨(R u127 Z2837 127),(R (R Z7614 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩,⟨⟨(R u88 Z1159 88),(R (R Z5410 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2152,Z6941,Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z7746,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨Z244,(R Z4593 u106 106),Z244,Z244⟩,⟨Z1467,(R Z5841 u106 106),Z1467,Z1467⟩,⟨Z2401,Z7140,Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5076 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z6322 u40 40) u104 104),Z1737,Z1737⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7286 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3589⟩,⟨⟨(R u15 Z760 15),(R (R Z5348 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1971 u104 104),Z6628,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7647 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3762⟩,⟨⟨Z1267,(R Z5525 u106 106),Z1267,Z1267⟩,⟨Z2229,Z6987,Z2229,Z2229⟩,⟨(R Z3118 u116 116),Z7765,(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4156⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4660 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R Z2501 u104 104),Z7166,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3318⟩,⟨⟨Z689,Z5134,Z689,Z689⟩,⟨Z1820,Z6442,Z1820,Z1820⟩,⟨(R u113 Z2731 113),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5369 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R (R Z6650 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩,⟨⟨Z1296,(R (R Z5610 u100 100) u106 106),Z1296,Z1296⟩,⟨Z2254,(R (R Z7016 u40 40) u104 104),Z2254,Z2254⟩,⟨(R u127 Z3166 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4268 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5736 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2342,(R (R (R Z7061 u40 40) u83 83) u104 104),Z2342,Z2342⟩,⟨(R u126 Z3227 126),Z7833,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4789 u22 22) u72 72) u86 86) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6142 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩,⟨⟨Z720,(R (R Z5315 u22 22) u86 86),Z720,Z720⟩,⟨Z1912,(R (R Z6506 u40 40) u104 104),Z1912,Z1912⟩,⟨(R u126 Z2790 126),(R Z7577 u92 92),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3686⟩,⟨⟨Z1069,(R (R Z5395 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2140,(R Z6898 u116 116),Z2140,Z2140⟩,⟨(R u63 Z3023 63),(R (R Z7714 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4462,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,(R Z5789 u106 106),Z1401,Z1401⟩,⟨Z2370,(R Z7116 u92 92),Z2370,Z2370⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4855 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨(R u79 Z746 79),(R (R Z5334 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1944,Z6568,Z1944,Z1944⟩,⟨(R u127 Z2849 127),(R Z7624 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5418,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,(R (R Z6964 u40 40) u104 104),Z2156,Z2156⟩,⟨Z3075,(R (R Z7750 u40 40) u104 104),Z3075,Z3075⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4608,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1478,(R Z5847 u106 106),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7152 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5080 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z6338 u116 116),Z1765,Z1765⟩,⟨(R Z2669 u20 20),(R Z7292 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3601⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1975,(R (R Z6634 u40 40) u104 104),Z1975,Z1975⟩,⟨(R u49 Z2921 49),(R Z7651 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩,⟨⟨Z1283,Z5538,Z1283,Z1283⟩,⟨Z2237,(R (R Z6994 u40 40) u104 104),Z2237,Z2237⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7776 u40 40) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,Z4168⟩⟩,⟨⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4684,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1512,Z6078,Z1512,Z1512⟩,⟨(R Z2505 u104 104),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3335⟩,⟨⟨Z695,Z5144,Z695,Z695⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z6454 u92 92),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u113 Z2739 113),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5374 u22 22) u86 86) u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2089,Z6656,Z2089,Z2089⟩,⟨Z2981,(R Z7681 u92 92),Z2981,Z2981⟩,Z3829⟩,⟨⟨Z1300,(R Z5634 u106 106),Z1300,Z1300⟩,⟨(R Z2264 u12 12),(R (R Z7020 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3211 126),Z7817,(R u126 Z3211 126),(R u126 Z3211 126)⟩,(R (R (R Z4276 u22 22) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,(R (R Z5754 u100 100) u106 106),Z1349,Z1349⟩,⟨Z2348,(R (R Z7100 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z7843 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1606,Z6150,Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z7248 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R u15 Z727 15),(R (R Z5319 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,Z6540,Z1922,Z1922⟩,⟨(R Z2802 u86 86),(R (R Z7590 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3701⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,(R Z6907 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7722,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4514 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5803,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u126 Z2382 126),Z7128,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z595 76),(R Z4878 u72 72),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6256 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R u79 Z750 79),(R (R Z5338 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1957,Z6588,Z1957,Z1957⟩,⟨Z2860,(R Z7638 u92 92),Z2860,Z2860⟩,Z3746⟩,⟨⟨Z1236,Z5441,Z1236,Z1236⟩,⟨Z2198,(R Z6974 u92 92),Z2198,Z2198⟩,⟨Z3086,Z7754,Z3086,Z3086⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4630,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1482,(R Z6036 u82 82),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7156 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5084 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,Z6410,Z1787,Z1787⟩,⟨(R Z2673 u20 20),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3615⟩,⟨⟨(R u79 Z788 79),(R (R Z5360 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1998 u40 40),(R (R Z6640 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩,⟨⟨Z1288,(R Z5547 u100 100),Z1288,Z1288⟩,⟨Z2242,Z7000,Z2242,Z2242⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7780 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩,Z4180⟩⟩,⟨⟨⟨Z406,Z4700,Z406,Z406⟩,⟨(R u126 Z1530 126),Z6096,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2514 49),(R Z7216 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3392⟩,⟨⟨Z705,(R Z5158 u106 106),Z705,Z705⟩,⟨Z1873,(R Z6464 u92 92),Z1873,Z1873⟩,⟨Z2750,(R (R Z7469 u40 40) u104 104),Z2750,Z2750⟩,Z3649⟩,⟨⟨Z937,(R (R (R Z5378 u22 22) u86 86) u100 100),Z937,Z937⟩,⟨Z2105,Z6672,Z2105,Z2105⟩,⟨Z2989,(R Z7687 u92 92),Z2989,Z2989⟩,Z3837⟩,⟨⟨Z1304,Z5659,Z1304,Z1304⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7028 u116 116),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u126 Z3215 126),(R (R Z7821 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩,(R (R Z4284 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4296 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1320,(R Z5713 u100 100),Z1320,Z1320⟩,⟨Z2317,(R Z7044 u82 82),Z2317,Z2317⟩,⟨(R u126 Z3220 126),(R (R Z7826 u40 40) u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4757 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1542 126),Z6118,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2526 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399⟩,⟨⟨Z712,(R Z5173 u106 106),Z712,Z712⟩,⟨Z1896,(R Z6472 u92 92),Z1896,Z1896⟩,⟨(R Z2776 u22 22),(R Z7569 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3665⟩,⟨⟨Z1037,(R (R Z5384 u22 22) u86 86),Z1037,Z1037⟩,⟨(R Z2131 u106 106),Z6694,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z2998 126),Z7696,(R u126 Z2998 126),(R u126 Z2998 126)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1383,(R (R Z5769 u100 100) u106 106),Z1383,Z1383⟩,⟨Z2355,(R Z7107 u92 92),Z2355,Z2355⟩,(R u63 Z3244 63)⟩,⟨⟨(R u76 Z488 76),(R (R Z4816 u72 72) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u88 Z1646 88),Z6168,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2543 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R u15 Z735 15),(R (R Z5327 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,Z6546,Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R (R Z7605 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩,⟨⟨(R Z1153 u24 24),(R (R Z5406 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2149,(R Z6921 u83 83),Z2149,Z2149⟩,⟨(R u127 Z3057 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4576 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1456,Z5832,Z1456,Z1456⟩,⟨(R u126 Z2390 126),(R Z7134 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R (R Z5073 u22 22) u86 86),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1733,(R Z6302 u92 92),Z1733,Z1733⟩,⟨(R u49 Z2610 49),(R Z7282 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3581⟩,⟨⟨(R u79 Z755 79),(R (R Z5344 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1968,Z6616,Z1968,Z1968⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7644 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3759⟩,⟨⟨Z1260,(R Z5511 u100 100),Z1260,Z1260⟩,⟨Z2217,(R Z6980 u92 92),Z2217,Z2217⟩,⟨Z3096,Z7761,Z3096,Z3096⟩,Z4132⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4654 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R Z2478 u40 40),Z7162,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3299 127)⟩,⟨⟨Z671,Z5111,Z671,Z671⟩,⟨(R (R Z1814 u67 67) u100 100),Z6432,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u49 Z2707 49),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R (R Z6646 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩,⟨⟨Z1293,(R Z5598 u100 100),Z1293,Z1293⟩,⟨Z2248,Z7012,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4260 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4304 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5732 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2327,(R (R Z7050 u82 82) u116 116),Z2327,Z2327⟩,⟨(R u126 Z3224 126),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨Z717,Z5183,Z717,Z717⟩,⟨Z1901,(R (R Z6482 u92 92) u116 116),Z1901,Z1901⟩,⟨(R u126 Z2781 126),(R Z7574 u92 92),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3682⟩,⟨⟨Z1063,(R (R Z5388 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2137,(R Z6889 u92 92),Z2137,Z2137⟩,⟨(R u126 Z3009 126),(R (R Z7705 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4444 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5777 u100 100),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2363,(R Z7113 u92 92),Z2363,Z2363⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z531 15),(R Z4836 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7260 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨(R u79 Z743 79),(R (R Z5331 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1941,Z6556,Z1941,Z1941⟩,⟨(R u127 Z2840 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩,⟨⟨(R u88 Z1165 88),(R (R Z5412 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2153,(R Z6959 u92 92),Z2153,Z2153⟩,⟨Z3068,Z7747,Z3068,Z3068⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4596 u106 106),Z247,Z247⟩,⟨Z1470,(R Z5843 u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7142 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5077 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R Z6323 u40 40) u104 104),(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨Z2652,(R Z7288 u82 82),Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u15 Z761 15),(R (R Z5349 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1972 u104 104),(R (R Z6630 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2912,(R Z7648 u92 92),Z2912,Z2912⟩,Z3763⟩,⟨⟨Z1273,Z5528,Z1273,Z1273⟩,⟨Z2230,(R Z6989 u116 116),Z2230,Z2230⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7766 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4158⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4664 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,(R (R Z6074 u40 40) u104 104),Z1501,Z1501⟩,⟨(R Z2502 u104 104),Z7169,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3320⟩,⟨⟨Z690,(R Z5138 u100 100),Z690,Z690⟩,⟨Z1821,Z6446,Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5370 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R (R Z6651 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7673 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨Z1297,(R Z5613 u100 100),Z1297,Z1297⟩,⟨Z2256,(R (R Z7017 u40 40) u104 104),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z7808,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5743,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2344,Z7069,Z2344,Z2344⟩,⟨(R u126 Z3228 126),Z7836,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z455,(R (R (R Z4790 u22 22) u72 72) u86 86),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6143 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨Z721,(R (R Z5316 u22 22) u86 86),Z721,Z721⟩,⟨Z1918,(R (R Z6507 u40 40) u104 104),Z1918,Z1918⟩,⟨Z2791,(R (R Z7581 u40 40) u104 104),Z2791,Z2791⟩,Z3688⟩,⟨⟨(R Z1070 u86 86),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,Z6900,Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1407,(R Z5796 u106 106),Z1407,Z1407⟩,⟨Z2376,(R Z7117 u92 92),Z2376,Z2376⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z550 79),(R Z4857 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6216 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7270 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),(R (R Z5335 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1945 u40 40),(R (R Z6575 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2850 127),Z7626,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5420,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2159,Z6966,Z2159,Z2159⟩,⟨Z3080,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3080,Z3080⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4612,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1479,(R Z5848 u106 106),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7153 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z6346,Z1770,Z1770⟩,⟨(R Z2670 u20 20),(R (R (R Z7300 u40 40) u83 83) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3602⟩,⟨⟨(R u15 Z768 15),(R (R Z5354 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1976 u104 104),(R (R Z6635 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3769⟩,⟨⟨Z1285,(R Z5542 u100 100),Z1285,Z1285⟩,⟨Z2238,Z6996,Z2238,Z2238⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7777 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,Z4170⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z4688,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1525 u22 22) u62 62),Z6080,(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R u49 Z2509 49),(R Z7194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3341⟩,⟨⟨Z702,(R (R Z5150 u100 100) u106 106),Z702,Z702⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z6456 u92 92),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R Z888 u20 20),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2095,Z6660,Z2095,Z2095⟩,⟨(R Z2986 u62 62),(R Z7684 u92 92),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z3830⟩,⟨⟨Z1301,(R Z5636 u106 106),Z1301,Z1301⟩,⟨(R u76 Z2275 76),(R (R Z7021 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3212 126),(R (R Z7818 u40 40) u104 104),(R u126 Z3212 126),(R u126 Z3212 126)⟩,(R (R Z4278 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,(R Z5755 u100 100),Z1355,Z1355⟩,⟨Z2349,Z7101,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z7844,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4796 u22 22) u72 72) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1627 u24 24),Z6154,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R Z7249 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R (R Z6541 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2806,Z7595,Z2806,Z2806⟩,Z3703⟩,⟨⟨Z1075,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1075,Z1075⟩,⟨Z2145,(R Z6909 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7724 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,Z5807,Z1447,Z1447⟩,⟨Z2383,(R (R Z7130 u40 40) u104 104),Z2383,Z2383⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4879 u72 72),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1712,(R (R (R Z6266 u40 40) u83 83) u104 104),Z1712,Z1712⟩,⟨Z2594,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2594,Z2594⟩,Z3555⟩,⟨⟨(R u79 Z751 79),(R (R Z5340 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1958,(R (R Z6603 u40 40) u104 104),Z1958,Z1958⟩,⟨Z2870,(R Z7639 u92 92),Z2870,Z2870⟩,Z3747⟩,⟨⟨Z1248,Z5460,Z1248,Z1248⟩,⟨Z2210,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2210,Z2210⟩,⟨Z3087,Z7755,Z3087,Z3087⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z4632,(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨Z1490,Z6042,Z1490,Z1490⟩,⟨Z2454,(R (R Z7157 u40 40) u104 104),Z2454,Z2454⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5085 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨Z2700,(R Z7351 u83 83),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5361 u22 22) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,(R Z7665 u92 92),Z2935,Z2935⟩,Z3794⟩,⟨⟨Z1289,(R Z5559 u106 106),Z1289,Z1289⟩,⟨Z2243,(R (R Z7002 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7781 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4712,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1532,Z6098,Z1532,Z1532⟩,⟨(R u49 Z2515 49),(R Z7217 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3393⟩,⟨⟨Z706,Z5160,Z706,Z706⟩,⟨Z1885,(R (R (R Z6465 u40 40) u92 92) u104 104),Z1885,Z1885⟩,⟨Z2753,(R (R (R Z7471 u40 40) u104 104) u116 116),Z2753,Z2753⟩,Z3652⟩,⟨⟨(R Z939 u20 20),(R (R (R Z5379 u22 22) u86 86) u100 100),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2108,(R Z6678 u116 116),Z2108,Z2108⟩,⟨(R Z2990 u62 62),Z7688,(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z3842⟩,⟨⟨Z1305,(R Z5688 u106 106),Z1305,Z1305⟩,⟨Z2295,Z7029,Z2295,Z2295⟩,⟨(R u126 Z3216 126),(R (R Z7822 u40 40) u104 104),(R u126 Z3216 126),(R u126 Z3216 126)⟩,(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4298 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1321,(R Z5714 u100 100),Z1321,Z1321⟩,⟨Z2318,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2318,Z2318⟩,⟨(R u126 Z3221 126),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4764 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 Z1545 126),(R Z6122 u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2527 113),(R Z7225 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3417⟩,⟨⟨Z714,(R Z5174 u106 106),Z714,Z714⟩,⟨Z1897,(R Z6474 u92 92),Z1897,Z1897⟩,⟨(R (R Z2777 u22 22) u62 62),(R (R (R Z7571 u40 40) u92 92) u104 104),(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩,Z3670⟩,⟨⟨Z1038,(R (R Z5385 u22 22) u86 86),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R Z6706 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3002 126),(R (R Z7698 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4430 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5770 u100 100) u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2357,(R Z7108 u92 92),Z2357,Z2357⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z497 76),(R (R Z4819 u72 72) u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u88 Z1647 88),(R Z6184 u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2544 49),(R Z7255 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u15 Z739 15),(R (R Z5328 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1932,Z6548,Z1932,Z1932⟩,⟨(R u63 Z2826 63),(R (R Z7612 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨(R Z1154 u24 24),(R (R Z5408 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2150,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2150,Z2150⟩,⟨(R u127 Z3061 127),Z7743,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z3986 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4584 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1464,(R Z5838 u106 106),Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z7136,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3264⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5074 u22 22) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1735,Z6310,Z1735,Z1735⟩,⟨(R u113 Z2632 113),(R Z7283 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3582⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1969,Z6624,Z1969,Z1969⟩,⟨(R u88 Z2889 88),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3760⟩,⟨⟨Z1262,(R Z5514 u106 106),Z1262,Z1262⟩,⟨Z2218,(R Z6981 u92 92),Z2218,Z2218⟩,⟨Z3100,Z7762,Z3100,Z3100⟩,Z4140⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4656 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,Z6064,Z1497,Z1497⟩,⟨(R Z2479 u40 40),Z7163,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3300 127)⟩,⟨⟨Z686,(R Z5120 u106 106),Z686,Z686⟩,⟨(R (R Z1815 u67 67) u100 100),Z6434,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2719 49),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5367 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z6647 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩,⟨⟨Z1294,(R Z5601 u106 106),Z1294,Z1294⟩,⟨Z2250,Z7014,Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4306 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5733 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2330,(R Z7051 u82 82),Z2330,Z2330⟩,⟨(R u126 Z3225 126),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6132,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨Z718,(R (R Z5313 u22 22) u86 86),Z718,Z718⟩,⟨Z1905,(R Z6486 u92 92),Z1905,Z1905⟩,⟨Z2782,(R (R Z7575 u92 92) u116 116),Z2782,Z2782⟩,Z3683⟩,⟨⟨Z1064,(R (R Z5393 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2138,Z6891,Z2138,Z2138⟩,⟨(R Z3015 u106 106),(R (R Z7712 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,(R Z5783 u100 100),Z1395,Z1395⟩,⟨Z2366,(R Z7114 u92 92),Z2366,Z2366⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4849 u72 72) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z7262 u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R u79 Z744 79),(R (R Z5332 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,(R Z6558 u116 116),Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R (R Z7616 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨(R Z1181 u83 83),(R (R Z5413 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2154,Z6960,Z2154,Z2154⟩,⟨Z3071,(R (R Z7748 u40 40) u104 104),Z3071,Z3071⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨Z258,Z4600,Z258,Z258⟩,⟨Z1471,(R Z5844 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7144,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R Z6324 u40 40) u104 104),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨Z2658,(R (R Z7290 u82 82) u116 116),Z2658,Z2658⟩,Z3595⟩,⟨⟨(R u15 Z762 15),(R (R Z5350 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1973 u104 104),(R (R Z6631 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3764⟩,⟨⟨Z1277,(R Z5532 u100 100),Z1277,Z1277⟩,⟨Z2235,Z6991,Z2235,Z2235⟩,⟨(R Z3120 u92 92),(R Z7767 u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4160⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4668 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,(R (R Z6075 u40 40) u104 104),Z1503,Z1503⟩,⟨Z2503,(R Z7171 u116 116),Z2503,Z2503⟩,Z3324⟩,⟨⟨Z691,(R Z5141 u106 106),Z691,Z691⟩,⟨Z1826,Z6448,Z1826,Z1826⟩,⟨(R u113 Z2733 113),Z7413,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5371 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2083,(R (R Z6652 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z7677 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨Z1298,(R Z5615 u100 100),Z1298,Z1298⟩,⟨Z2259,(R (R Z7018 u40 40) u104 104),Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z7810,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5745,Z1341,Z1341⟩,⟨Z2345,Z7097,Z2345,Z2345⟩,⟨(R u126 Z3229 126),Z7839,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z459,(R (R (R Z4791 u22 22) u72 72) u86 86),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨Z722,(R (R (R Z5317 u22 22) u86 86) u100 100),Z722,Z722⟩,⟨Z1919,(R Z6522 u116 116),Z1919,Z1919⟩,⟨(R u126 Z2793 126),Z7586,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3697⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2142,(R Z6904 u82 82),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R (R Z7716 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4480,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5797 u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u126 Z2377 126),(R (R Z7121 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z4859 u72 72) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6222 u82 82) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3536⟩,⟨⟨(R u79 Z748 79),(R (R Z5336 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,(R (R Z6576 u40 40) u104 104),Z1955,Z1955⟩,⟨(R u127 Z2852 127),(R Z7631 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z5424 u106 106),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2191,(R Z6971 u92 92),Z2191,Z2191⟩,⟨Z3084,(R (R Z7752 u40 40) u104 104),Z3084,Z3084⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨Z282,(R Z4624 u106 106),Z282,Z282⟩,⟨Z1480,Z5863,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7154 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5082 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,(R Z6404 u92 92),Z1783,Z1783⟩,⟨(R Z2671 u20 20),(R Z7321 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1977,(R (R Z6636 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R Z7655 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3771⟩,⟨⟨Z1286,(R (R Z5544 u100 100) u106 106),Z1286,Z1286⟩,⟨Z2240,Z6997,Z2240,Z2240⟩,⟨Z3124,(R (R Z7778 u40 40) u104 104),Z3124,Z3124⟩,Z4174⟩⟩,⟨⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4694,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1527,Z6082,Z1527,Z1527⟩,⟨(R u49 Z2510 49),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨Z703,(R Z5153 u100 100),Z703,Z703⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z6460 u92 92),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5376 u22 22) u86 86) u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2096,(R Z6662 u116 116),Z2096,Z2096⟩,⟨(R Z2987 u62 62),(R (R Z7685 u92 92) u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z3831⟩,⟨⟨Z1302,Z5648,Z1302,Z1302⟩,⟨(R u76 Z2278 76),Z7022,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3213 126),(R (R Z7819 u40 40) u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩,(R (R Z4280 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4356,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1356,(R Z5757 u100 100),Z1356,Z1356⟩,⟨Z2350,Z7102,Z2350,Z2350⟩,⟨(R u63 Z3237 63),Z7845,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1629,(R Z6158 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u15 Z730 15),(R (R Z5321 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1924,(R (R Z6542 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u63 Z2808 63),Z7596,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩,⟨⟨Z1129,(R (R Z5403 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2146,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7726,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4556 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1452,(R Z5818 u106 106),Z1452,Z1452⟩,⟨(R u126 Z2384 126),Z7131,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4884 u72 72) u106 106),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1723,(R (R (R Z6267 u40 40) u83 83) u104 104),Z1723,Z1723⟩,⟨(R u49 Z2597 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3557⟩,⟨⟨(R u79 Z752 79),(R (R Z5341 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1959,(R (R Z6604 u40 40) u104 104),Z1959,Z1959⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7640 u92 92) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3749⟩,⟨⟨Z1256,Z5462,Z1256,Z1256⟩,⟨Z2211,(R Z6976 u92 92),Z2211,Z2211⟩,⟨Z3091,(R Z7756 u116 116),Z3091,Z3091⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4636,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1491,Z6050,Z1491,Z1491⟩,⟨(R Z2475 u40 40),Z7158,(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5086 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z6422 u40 40) u104 104),Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3617⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7666 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩,⟨⟨Z1290,(R Z5567 u106 106),Z1290,Z1290⟩,⟨Z2244,Z7004,Z2244,Z2244⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7787,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u126 Z1533 126),Z6100,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2518 49),(R Z7218 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3394⟩,⟨⟨Z708,Z5161,Z708,Z708⟩,⟨Z1892,(R (R (R Z6466 u40 40) u92 92) u104 104),Z1892,Z1892⟩,⟨Z2756,(R (R Z7472 u40 40) u104 104),Z2756,Z2756⟩,Z3654⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5380 u22 22) u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,Z6686,Z2109,Z2109⟩,⟨(R Z2991 u62 62),(R (R Z7690 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩,Z3843⟩,⟨⟨Z1306,(R Z5689 u106 106),Z1306,Z1306⟩,⟨Z2300,Z7032,Z2300,Z2300⟩,⟨(R u126 Z3217 126),(R (R Z7823 u40 40) u104 104),(R u126 Z3217 126),(R u126 Z3217 126)⟩,(R (R (R Z4288 u22 22) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4300 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1324,(R Z5715 u100 100),Z1324,Z1324⟩,⟨Z2319,(R Z7047 u82 82),Z2319,Z2319⟩,⟨(R u126 Z3222 126),(R (R Z7828 u40 40) u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4784 u22 22) u72 72) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1547 u86 86),(R Z6124 u92 92),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2528 113),(R Z7226 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3418⟩,⟨⟨Z715,(R Z5175 u106 106),Z715,Z715⟩,⟨Z1899,(R Z6476 u92 92),Z1899,Z1899⟩,⟨(R (R Z2778 u22 22) u62 62),(R Z7572 u92 92),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩,Z3672⟩,⟨⟨(R Z1046 u22 22),(R (R Z5386 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),Z6710,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3004 126),Z7700,(R u126 Z3004 126),(R u126 Z3004 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4436,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5772 u100 100) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2359,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2359,Z2359⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R Z4827 u72 72),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨(R Z1655 u92 92),(R (R Z6188 u82 82) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2545 49),(R Z7256 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u15 Z741 15),(R (R Z5329 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1933,Z6550,Z1933,Z1933⟩,⟨(R u127 Z2834 127),(R (R Z7613 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3726⟩,⟨⟨(R u88 Z1158 88),(R (R Z5409 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2151,(R (R Z6939 u40 40) u104 104),Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z7744,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z3988 u22 22) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4592,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1465,(R Z5839 u106 106),Z1465,Z1465⟩,⟨(R Z2396 u106 106),(R (R Z7138 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R (R Z5075 u22 22) u86 86),Z618,Z618⟩,⟨Z1736,(R (R Z6321 u40 40) u104 104),Z1736,Z1736⟩,⟨(R u113 Z2634 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3585⟩,⟨⟨Z758,(R (R Z5347 u22 22) u86 86),Z758,Z758⟩,⟨Z1970,Z6626,Z1970,Z1970⟩,⟨(R u88 Z2900 88),(R Z7646 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3761⟩,⟨⟨Z1264,Z5517,Z1264,Z1264⟩,⟨Z2223,(R (R Z6985 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3109,Z7764,Z3109,Z3109⟩,Z4146⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4658 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,Z6066,Z1499,Z1499⟩,⟨Z2492,(R Z7164 u116 116),Z2492,Z2492⟩,Z3317⟩,⟨⟨Z688,(R Z5131 u106 106),Z688,Z688⟩,⟨(R Z1817 u67 67),(R Z6438 u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5368 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z6648 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩,⟨⟨Z1295,Z5604,Z1295,Z1295⟩,⟨Z2253,Z7015,Z2253,Z2253⟩,⟨(R u127 Z3165 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4308 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1337 u92 92),(R Z5734 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2338,(R Z7052 u82 82),Z2338,Z2338⟩,⟨(R u126 Z3226 126),(R (R Z7832 u40 40) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6134,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3455⟩,⟨⟨Z719,(R (R Z5314 u22 22) u86 86),Z719,Z719⟩,⟨Z1906,(R Z6490 u92 92),Z1906,Z1906⟩,⟨(R u126 Z2787 126),(R Z7576 u92 92),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3684⟩,⟨⟨Z1065,(R (R Z5394 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2139,(R (R Z6894 u40 40) u104 104),Z2139,Z2139⟩,⟨Z3018,(R (R Z7713 u40 40) u104 104),Z3018,Z3018⟩,Z3868⟩⟩,⟨⟨⟨Z194,Z4456,Z194,Z194⟩,⟨Z1398,(R Z5784 u100 100),Z1398,Z1398⟩,⟨(R Z2369 u62 62),(R (R Z7115 u92 92) u116 116),(R Z2369 u62 62),(R Z2369 u62 62)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4852 u72 72) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z7264 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨(R u127 Z2847 127),(R (R Z7617 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3738⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5415 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2155,Z6961,Z2155,Z2155⟩,⟨Z3073,(R (R Z7749 u40 40) u104 104),Z3073,Z3073⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨Z262,Z4604,Z262,Z262⟩,⟨Z1473,(R Z5845 u106 106),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7145 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5079 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6334,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2664,(R (R Z7291 u82 82) u116 116),Z2664,Z2664⟩,Z3598⟩,⟨⟨(R u15 Z766 15),(R (R Z5352 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1974 u104 104),(R (R Z6632 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7650 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩,⟨⟨Z1282,(R Z5535 u106 106),Z1282,Z1282⟩,⟨Z2236,Z6993,Z2236,Z2236⟩,⟨(R (R Z3121 u92 92) u116 116),Z7768,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4680,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1506,(R (R Z6076 u40 40) u104 104),Z1506,Z1506⟩,⟨(R Z2504 u104 104),(R (R Z7177 u82 82) u83 83),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3326⟩,⟨⟨Z694,Z5143,Z694,Z694⟩,⟨Z1832,(R Z6452 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5373 u22 22) u86 86) u100 100),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2084,Z6654,Z2084,Z2084⟩,⟨Z2965,(R (R Z7679 u92 92) u116 116),Z2965,Z2965⟩,Z3828⟩,⟨⟨Z1299,(R Z5633 u106 106),Z1299,Z1299⟩,⟨Z2263,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2263,Z2263⟩,⟨(R u126 Z3210 126),Z7813,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R (R (R Z4274 u22 22) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4344 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,Z5748,Z1343,Z1343⟩,⟨Z2347,Z7098,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7841 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z478,(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),Z478,Z478⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7247 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨Z723,(R (R Z5318 u22 22) u86 86),Z723,Z723⟩,⟨Z1920,Z6534,Z1920,Z1920⟩,⟨(R u126 Z2796 126),Z7587,(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3699⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,(R (R Z6905 u82 82) u92 92),Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R (R Z7717 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4482,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5798 u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2378,Z7127,Z2378,Z2378⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4866 u72 72) u100 100),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3542⟩,⟨⟨(R u79 Z749 79),(R (R Z5337 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1956,Z6584,Z1956,Z1956⟩,⟨Z2859,(R (R (R Z7636 u40 40) u92 92) u104 104),Z2859,Z2859⟩,Z3745⟩,⟨⟨Z1235,Z5432,Z1235,Z1235⟩,⟨Z2197,(R Z6972 u92 92),Z2197,Z2197⟩,⟨Z3085,(R (R Z7753 u40 40) u104 104),Z3085,Z3085⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z4628,(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1481,Z6030,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5083 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,Z6408,Z1786,Z1786⟩,⟨(R Z2672 u20 20),(R (R (R Z7325 u40 40) u83 83) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3614⟩,⟨⟨(R u79 Z787 79),(R (R Z5359 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1990,(R (R Z6639 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u49 Z2929 49),(R (R Z7657 u92 92) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3774⟩,⟨⟨Z1287,(R Z5545 u100 100),Z1287,Z1287⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4176⟩⟩,⟨⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4696,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1529,Z6086,Z1529,Z1529⟩,⟨(R u49 Z2511 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨Z704,(R Z5155 u100 100),Z704,Z704⟩,⟨Z1871,(R Z6462 u92 92),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨Z935,(R (R (R Z5377 u22 22) u86 86) u100 100),Z935,Z935⟩,⟨Z2104,Z6670,Z2104,Z2104⟩,⟨(R Z2988 u62 62),(R (R Z7686 u92 92) u116 116),(R Z2988 u62 62),(R Z2988 u62 62)⟩,Z3832⟩,⟨⟨Z1303,(R Z5656 u106 106),Z1303,Z1303⟩,⟨(R u76 Z2287 76),Z7027,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3214 126),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4360,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1361,(R Z5759 u100 100),Z1361,Z1361⟩,⟨Z2352,(R Z7104 u116 116),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z7852 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z484,(R Z4813 u72 72),Z484,Z484⟩,⟨(R Z1630 u24 24),Z6162,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z7251 u82 82),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u15 Z731 15),(R (R Z5323 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,(R (R Z6543 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u63 Z2811 63),(R (R Z7598 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3710⟩,⟨⟨Z1141,(R (R Z5404 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2147,(R Z6915 u82 82),Z2147,Z2147⟩,⟨(R u127 Z3051 127),(R Z7731 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4564 u100 100) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1453,(R Z5819 u106 106),Z1453,Z1453⟩,⟨(R u126 Z2388 126),Z7132,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z604 76),(R (R Z4885 u72 72) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1729,(R (R (R Z6268 u40 40) u83 83) u104 104),Z1729,Z1729⟩,⟨(R u49 Z2598 49),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3559⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1960,Z6608,Z1960,Z1960⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7642 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3756⟩,⟨⟨Z1257,Z5509,Z1257,Z1257⟩,⟨Z2212,(R Z6978 u92 92),Z2212,Z2212⟩,⟨Z3092,Z7758,Z3092,Z3092⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z4640,(R (R (R Z299 u66 66) u72 72) u86 86),(R (R (R Z299 u66 66) u72 72) u86 86)⟩,⟨Z1494,(R Z6054 u92 92),Z1494,Z1494⟩,⟨(R Z2476 u40 40),Z7159,(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z660 79),Z5102,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),(R (R Z6423 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2705 49),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3618⟩,⟨⟨(R u79 Z794 79),(R (R Z5364 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩,⟨⟨Z1291,(R Z5568 u106 106),Z1291,Z1291⟩,⟨Z2245,(R (R Z7009 u40 40) u104 104),Z2245,Z2245⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7797 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩,(R (R Z4258 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4724,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u126 Z1536 126),(R Z6104 u82 82),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2524 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z710,(R Z5165 u106 106),Z710,Z710⟩,⟨Z1893,(R (R (R Z6467 u40 40) u92 92) u104 104),Z1893,Z1893⟩,⟨(R Z2774 u62 62),(R (R Z7473 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3656⟩,⟨⟨(R Z941 u20 20),(R (R Z5382 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2128,Z6688,Z2128,Z2128⟩,⟨(R u126 Z2992 126),Z7692,(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z3847⟩,⟨⟨Z1307,(R Z5708 u100 100),Z1307,Z1307⟩,⟨Z2303,Z7036,Z2303,Z2303⟩,⟨(R u126 Z3218 126),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u126 Z3218 126),(R u126 Z3218 126)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24704 ok24704)
