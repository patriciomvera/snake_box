import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s24454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598160438) (lf 57349) (lf 57349)) (node (lf 64325524299797) (lf 1080959575597367342) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 122608834625592) (lf 1843423) (lf 1843423)) (node (lf 1056889) (lf 1044928579018031146) (lf 1056889) (lf 1056889))) (node (node (lf 10182981059645083369476) (lf 1080987068958376032) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916332482716) (lf 963886874261880908) (lf 103916332482716) (lf 103916332482716)) (node (lf 16577781927) (lf 1044950575089516626) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 891816085010481208) (lf 3506497) (lf 3506497))) (node (node (lf 88255274378863047984037892) (lf 837764092583575592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052440094493458500) (lf 990868890211549196) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17248952553) (lf 891802890870751252) (lf 17248952553) (lf 17248952553)) (node (lf 3416479) (lf 8117477228414757322822) (lf 3416479) (lf 3416479))) (node (node (lf 12684992683) (lf 1117015860944044072) (lf 12684992683) (lf 12684992683)) (node (lf 1843415) (lf 105014500917286) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 936838887815643172) (lf 16712114409) (lf 16712114409)) (lf 878297596391964716))) (node (node (node (lf 2617368583) (lf 981886984287633466) (lf 2617368583) (lf 2617368583)) (node (lf 66524279136309) (lf 1008908577555300404) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1004417078730031164) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 103358120001584) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 1134992876326158364) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1117024657037197388) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 7231862344203410636812) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162451) (lf 936859778536783928) (lf 3162451) (lf 3162451))) (node (node (lf 1035927981531652258) (lf 1008901980485435432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583965261) (lf 12818251796) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 846774590507466772) (lf 16846315731) (lf 16846315731)) (node (lf 89620667072540) (lf 9002956978249003581520) (lf 89620667072540) (lf 89620667072540))) (node (node (lf 131403384971431) (lf 837764092583641132) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139035) (lf 860285396771553322) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 1044925280483213348) (lf 16846119099) (lf 16846119099)) (lf 981879287706239020))) (node (node (node (lf 1155085) (lf 123158389325900) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 1008922871206674484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 945863679390810160) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 963856087936040988) (lf 121508719730829) (lf 121508719730829)) (node (lf 5302181895) (lf 8265123246295321624660) (lf 5302181895) (lf 5302181895)) (node (lf 16980467885) (lf 909804095509233676) (lf 16980467885) (lf 16980467885)) (node (lf 3490145) (lf 7674737350748855124028) (lf 3490145) (lf 3490145))) (node (node (lf 32438747504683) (lf 100060658843688) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 122610311200788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 936856480001851412) (lf 139104664576213) (lf 139104664576213)) (lf 1116999920441557020)) (node (node (lf 32439284441139) (lf 1008900880974053420) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 103360468844592) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549821) (lf 9002902910864219226148) (lf 16980549821) (lf 16980549821)) (lf 95668451000366))) (node (node (node (lf 1712271) (lf 1008922877850550356) (lf 1712271) (lf 1712271)) (node (lf 33539064504349) (lf 9150593966940080570422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876165) (lf 1098987168514957382) (lf 1876165) (lf 1876165)) (node (lf 3195187) (lf 1044950569250865200) (lf 3195187) (lf 3195187))) (node (node (lf 1826959) (lf 1116978477548535836) (lf 1826959) (lf 1826959)) (node (lf 43435877294091) (lf 1004400582834143244) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194343) (lf 8560172032700990390284) (lf 16175194343) (lf 16175194343)) (node (lf 3506545) (lf 8560181070686570725444) (lf 3506545) (lf 3506545))) (node (node (lf 1417261) (lf 136347495530536) (lf 1417261) (lf 1417261)) (node (lf 16443416787) (lf 1004406082002976804) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 1099005860212703252) (lf 16712130743) (lf 16712130743)) (lf 13086851112)) (node (node (lf 31339638579221) (lf 837765192095268910) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766813) (lf 882810542271004722) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 846767993437749286) (lf 2056415) (lf 2056415)) (lf 102265520603188)))) (node (node (node (node (lf 1204363) (lf 981891933365026870) (lf 1204363) (lf 1204363)) (node (lf 65424767508519) (lf 8265123225404600696878) (lf 65424767508519) (lf 65424767508519)) (node (lf 70925010313297) (lf 115461539381304) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050873) (lf 1098971775351849002) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 138551150084252) (lf 1117009263874179148) (lf 138551150084252) (lf 138551150084252)) (node (lf 66528037642343) (lf 1099000918718709842) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 1098981670956531768) (lf 3293509) (lf 3293509))) (node (node (lf 125355869642914) (lf 963864884028997672) (lf 125355869642914) (lf 125355869642914)) (node (lf 61028197556295) (lf 1098983321835044876) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 846767993437601812) (lf 1990771) (lf 1990771)) (node (lf 3359103) (lf 8117513257211776352326) (lf 3359103) (lf 3359103))) (node (node (lf 11611185293) (lf 6715398563727063498796) (lf 11611185293) (lf 11611185293)) (node (lf 2040021) (lf 122606687027238) (lf 2040021) (lf 2040021)) (node (lf 8389615707) (lf 801730897383931940) (lf 8389615707) (lf 8389615707)) (lf 107213926858796))) (node (node (node (lf 2885787659) (lf 1080966176089964602) (lf 2885787659) (lf 2885787659)) (node (lf 8120639541) (lf 5235114036) (lf 8120639541) (lf 8120639541)) (node (lf 1892581) (lf 1004423675799896124) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 114354578456624) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477269) (lf 774704902915325980) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 1008923970718318670) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 8117306059743079727116) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 990906273405468728) (lf 3424599) (lf 3424599))) (node (node (lf 26940786663461) (lf 100059182432296) (lf 26940786663461) (lf 26940786663461)) (node (lf 16107962577) (lf 107764957872148) (lf 16107962577) (lf 16107962577)) (node (lf 2007157) (lf 1044932977064558612) (lf 2007157) (lf 2007157)) (node (lf 837759151358033948) (lf 8560280157574954451026) (lf 837759151358033948) (lf 837759151358033948))) (node (node (lf 1071961176664260750) (lf 963864884029063212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 7453331372673524531236) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1080958479508570156))) (node (node (node (lf 81000834017453136196747268) (lf 138551552344140) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001260109979) (lf 1008923970718318644) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1044942878508122180) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 909835981346619440) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873420) (lf 1134992876326256668) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126458200121538) (lf 9298140915524447191126) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980418733) (lf 846753699786588172) (lf 16980418733) (lf 16980418733)) (node (lf 3228003) (lf 8117477222917199183932) (lf 3228003) (lf 3228003))) (node (node (lf 58827831894059) (lf 1080963973643681832) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045651) (lf 134153237331988) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 1098986069003108372) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 94568939094056)) (node (node (lf 92487031319405306755432466) (lf 1008900880974069804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725987057741) (lf 122608834625584) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 8560226089090658467876) (lf 1056887) (lf 1056887)) (lf 963865988708352046))) (node (node (node (lf 3422724115) (lf 981902379597906006) (lf 3422724115) (lf 3422724115)) (node (lf 4094074925) (lf 1008908577555447866) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 990902981514461258) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 846774590507515954) (lf 3359031) (lf 3359031))) (node (node (lf 794657) (lf 8265096193911231774748) (lf 794657) (lf 794657)) (node (lf 128656485138570) (lf 1004406080392364044) (lf 128656485138570) (lf 128656485138570)) (node (lf 1080995317913796782) (lf 8560199054298754662412) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309941) (lf 8117477227315245695044) (lf 3309941) (lf 3309941))) (node (node (lf 33538124898341) (lf 131948912164904) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416773) (lf 1004411579561197604) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 7674593222366639472676) (lf 16577781943) (lf 16577781943)) (lf 117660831105064)) (node (node (lf 64325524299827) (lf 1116988373152989230) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053717661) (lf 945860937054306354) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023615) (lf 1044926379994841126) (lf 2023615) (lf 2023615)) (lf 116561319460916)))) (node (node (node (node (lf 1597587) (lf 1135007172595253302) (lf 1597587) (lf 1597587)) (node (lf 11437512781245968597014) (lf 9150666020136072118318) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12987084341976450695200) (lf 127558314950712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 7674692304856976687146) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 783712100156768284) (lf 10537361555) (lf 10537361555)) (node (lf 4094107697) (lf 1135024762163740748) (lf 4094107697) (lf 4094107697)) (node (lf 8121098345) (lf 1099000919389798492) (lf 8121098345) (lf 8121098345)) (node (lf 3490121) (lf 945863679390810168) (lf 3490121) (lf 3490121))) (node (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 105014500835348) (lf 1712209) (lf 1712209)) (node (lf 8255332435) (lf 107756703318036) (lf 8255332435) (lf 8255332435)) (node (lf 3539327) (lf 9003056051943247773766) (lf 3539327) (lf 3539327))) (node (node (lf 26941189349415) (lf 7822203208151649861676) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 1004411579695415334) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7674647265562168016932) (lf 16980599027) (lf 16980599027)) (lf 94568939356204))) (node (node (node (lf 10403029131) (lf 1135014320964337722) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487979) (lf 123151745384500) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 882808885621522480) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 783712102170083356) (lf 51131384569877) (lf 51131384569877)) (node (lf 5704884293) (lf 1008926169741606990) (lf 5704884293) (lf 5704884293)) (node (lf 2056427) (lf 7231889365801174908940) (lf 2056427) (lf 2056427)) (node (lf 3473755) (lf 1098993765584617528) (lf 3473755) (lf 3473755))) (node (node (lf 57727649128487) (lf 116553870114856) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438002440724053245970) (lf 122608834625556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 114354578456596) (lf 68727597867061) (lf 68727597867061)) (lf 107212853329948)) (node (node (lf 3288719401) (lf 1135001672419278892) (lf 3288719401) (lf 3288719401)) (node (lf 53332555817037) (lf 945860936517435434) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025498824769596) (lf 9002857874867945439268) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 95668450787374))) (node (node (node (lf 94568470126730) (lf 123156241842254) (lf 94568470126730) (lf 94568470126730)) (node (lf 9224227824150619963546) (lf 1117015860944044084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 1098986069003329604) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 1098987168514752560) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 8855274910680699322396) (lf 270351) (lf 270351)) (node (lf 7047094341) (lf 134153237332063) (lf 7047094341) (lf 7047094341)) (node (lf 138554573144236) (lf 990868890009927692) (lf 138554573144236) (lf 138554573144236)) (node (lf 3211625) (lf 8560226102284798001212) (lf 3211625) (lf 3211625))) (node (node (lf 96218878664843) (lf 1008908577555300392) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158293) (lf 860280998322323492) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 945866977925742612) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107214061027368)) (node (node (lf 133603213598867) (lf 8265096202707324796972) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995575837) (lf 122609640030256) (lf 51132995575837) (lf 51132995575837)) (node (lf 14093889000144529899614) (lf 765703199339659302) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 1008901984982138926))) (node (node (node (lf 14161240211) (lf 1117010368419266646) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 9298167921729048674362) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 8117414167024857743410) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 891817738975625228) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323209296) (lf 9002947933666353479692) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3449251) (lf 9002947964452679057476) (lf 3449251) (lf 3449251))) (node (node (lf 26941055082509) (lf 1080980466318344232) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 945860936114782244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 6936741473815424745508) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 123158389325864)) (node (node (lf 33538930286629) (lf 9150422825756193669166) (lf 33538930286629) (lf 33538930286629)) (node (lf 1135030266232520860) (lf 1044957721042681906) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 8560181054193896308774) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 131952334995508)))) (node (node (node (node (lf 4630618117) (lf 102265520767034) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399910) (lf 954863182198259764) (lf 135252682399910) (lf 135252682399910)) (node (lf 17248821469) (lf 882808887433527356) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 7674737340853250474026) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 954848888546983964) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253529727008) (lf 1135026961187029068) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 136905372803303) (lf 6272631652368769122316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440975) (lf 936857579513495608) (lf 3440975) (lf 3440975))) (node (node (lf 88859811084653856798556166) (lf 837765192095219752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 12818186260) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 115454224236564) (lf 16443662547) (lf 16443662547)) (node (lf 774708756574732316) (lf 9002947967751213940810) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 11142328842871013457934) (lf 8855220876281263800364) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825608357357895706) (lf 1044940128051331110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 882795691481956388) (lf 16846315739) (lf 16846315739)) (lf 954857689941966892))) (node (node (node (lf 13624270987) (lf 117660831105100) (lf 13624270987) (lf 13624270987)) (node (lf 11584825526706189451290) (lf 117653516173364) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1044938474622779440) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663780156267462668) (lf 819740897712701468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125358554259650) (lf 1117024657037197390) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250155) (lf 8560054939110678544396) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 7674728343549600366652) (lf 3375457) (lf 3375457))) (node (node (lf 57728185999397) (lf 131948911951912) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 122609505796116) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 936852081955274772) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1008895937198424092)) (node (node (lf 7583703085) (lf 94563235102764) (lf 7583703085) (lf 7583703085)) (node (lf 68725718605909) (lf 1098983323848310826) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050869) (lf 8560172045895129923620) (lf 17249050869) (lf 17249050869)) (lf 837765199141748782))) (node (node (node (lf 1171595) (lf 138551552344142) (lf 1171595) (lf 1171595)) (node (lf 4094124077) (lf 100060793241654) (lf 4094124077) (lf 4094124077)) (node (lf 16443580645) (lf 1004418178912763974) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 945870276460675120) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 963856087936237596) (lf 1269903) (lf 1269903)) (node (lf 180326886932548) (lf 1004393985764278284) (lf 180326886932548) (lf 180326886932548)) (node (lf 7584211023) (lf 8560136003903971360780) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 9003002003250161090620) (lf 3408241) (lf 3408241))) (node (node (lf 8633913991695816810658) (lf 117653516156968) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044950569250865172) (lf 7986667575) (lf 7986667575)) (lf 107214597963816)) (node (node (lf 1089973376418857106) (lf 8855401020266358947884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103322218715) (lf 134153237332016) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 936839987327270950) (lf 2105567) (lf 2105567)) (lf 1116988376039227438))) (node (node (node (lf 46731190509573) (lf 1080983770423492698) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399599773) (lf 123151745400908) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257831) (lf 1098992671106433104) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 8117477217419641045042) (lf 3375425) (lf 3375425))) (node (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 51132727140421) (lf 945860934504169484) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161131920359472) (lf 90163174998036) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3219847) (lf 8560280149878373056580) (lf 3219847) (lf 3219847))) (node (node (lf 103915460059301) (lf 1080981565829988392) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101255893) (lf 1044940127917113380) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710125199416) (lf 8560054952304818077732) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 136352529055784)) (node (node (lf 64325255864357) (lf 1008901980485681198) (lf 64325255864357) (lf 64325255864357)) (node (lf 794719) (lf 107764957872184) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 846770192460939306) (lf 8658067553) (lf 8658067553)) (lf 138549404860468))))) (node (node (node (node (node (lf 286725) (lf 954870335600754742) (lf 286725) (lf 286725)) (node (lf 64324987297813) (lf 1116988373153202222) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 122609103093816) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 801734195918815274) (lf 8657969249) (lf 8657969249))) (node (node (lf 83418980840616371454885892) (lf 1117015863829921888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138551150198956) (lf 981901273039798348) (lf 138551150198956) (lf 138551150198956)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 909830483788398648) (lf 3522881) (lf 3522881))) (node (node (lf 88255274414891845003001860) (lf 94563100622888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249052440094493409292) (lf 1004423672578670604) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175145169) (lf 936838887815544852) (lf 16175145169) (lf 16175145169)) (node (lf 3441021) (lf 9002920943954426413126) (lf 3441021) (lf 3441021))) (node (node (lf 11611234445) (lf 1135030259721961512) (lf 11611234445) (lf 11611234445)) (node (lf 2040023) (lf 860285396503117862) (lf 2040023) (lf 2040023)) (node (lf 17249018089) (lf 990882084149395492) (lf 17249018089) (lf 17249018089)) (lf 94561490010147))) (node (node (node (lf 2617434119) (lf 981891933633462330) (lf 2617434119) (lf 2617434119)) (node (lf 3825655849) (lf 1080966172666970164) (lf 3825655849) (lf 3825655849)) (node (lf 876647) (lf 945860937725395004) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 107756703383600) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 6420241642551826022428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 963886874261880910) (lf 581699) (lf 581699)) (node (lf 136355549880550) (lf 7305649320498383061004) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342675) (lf 990902974870536248) (lf 3342675) (lf 3342675))) (node (node (lf 126455515504802) (lf 1080959575597105192) (lf 126455515504802) (lf 126455515504802)) (node (lf 62128917192781) (lf 14965735444) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315699) (lf 882803388063301652) (lf 16846315699) (lf 16846315699)) (node (lf 107212853116956) (lf 8560280156475442823248) (lf 107212853116956) (lf 107212853116956))) (node (node (lf 131403384938639) (lf 94563100688428) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 122606955462698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1098968476816965668) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 981891932693938220))) (node (node (node (lf 42334217805837) (lf 131952334995532) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393267) (lf 1117009263874179124) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 990899682979577924) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 990899676335603760) (lf 3227941) (lf 3227941))) (node (node (lf 103364630364300) (lf 1008892084880834588) (lf 103364630364300) (lf 103364630364300)) (node (lf 126458200121538) (lf 9150593983432754987092) (lf 126458200121538) (lf 126458200121538)) (node (lf 16980517093) (lf 936825693676109836) (lf 16980517093) (lf 16980517093)) (node (lf 3514795) (lf 8560181066288524214332) (lf 3514795) (lf 3514795))) (node (node (lf 32438613270539) (lf 954863182198259752) (lf 32438613270539) (lf 32438613270539)) (node (lf 8929206034056095482002) (lf 127556167467028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 945863679390810132) (lf 139104933028053) (lf 139104933028053)) (lf 1134996726765027356)) (node (node (lf 32439284424723) (lf 1080958476085723180) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555767885) (lf 107764957872176) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664395965) (lf 7674755351953225105444) (lf 139104664395965) (lf 139104664395965)) (lf 107214061289518))) (node (node (node (lf 1712269) (lf 1080980471888609364) (lf 1712269) (lf 1712269)) (node (lf 68723570860085) (lf 9150666024534118629430) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876133) (lf 1099000917913403462) (lf 1876133) (lf 1876133)) (node (lf 3227955) (lf 1098993765584617520) (lf 3227955) (lf 3227955))) (node (node (lf 122058542629006) (lf 1134992876326453276) (lf 122058542629006) (lf 122058542629006)) (node (lf 58829979623499) (lf 105012756152332) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 9002893890470824935436) (lf 16175194287) (lf 16175194287)) (node (lf 3539313) (lf 9002902928456405270596) (lf 3539313) (lf 3539313))) (node (node (lf 26941055131685) (lf 138546787221544) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206611) (lf 882810541331480612) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 747687701318516772) (lf 16577880279) (lf 16577880279)) (lf 13086867496)) (node (node (lf 64325255864371) (lf 95662612316206) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103322218709) (lf 882803389875388466) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 882796790993584166) (lf 2056383) (lf 2056383)) (lf 107214866432052)))) (node (node (node (node (lf 1335435) (lf 1008906383028650038) (lf 1335435) (lf 1335435)) (node (lf 30239992635415) (lf 9150566940944269787182) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555735073) (lf 122609640030264) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050865) (lf 7231970447087142141994) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 1135023662652096588) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 1044956072647655516) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 891820483057057848) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 100948774286038799349235726) (lf 1099000914021089292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255348851) (lf 846770192460890132) (lf 8255348851) (lf 8255348851)) (node (lf 3383707) (lf 8560235114981610897478) (lf 3383707) (lf 3383707))) (node (node (lf 12684992653) (lf 6862972516317008347180) (lf 12684992653) (lf 12684992653)) (node (lf 2040033) (lf 882810541465698342) (lf 2040033) (lf 2040033)) (node (lf 8389615675) (lf 6936777502612443775012) (lf 8389615675) (lf 8389615675)) (lf 819749701120606252))) (node (node (node (lf 5033271307) (lf 1080971125435793466) (lf 5033271307) (lf 5033271307)) (node (lf 66524279119913) (lf 116553870311476) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 1044957721713770556) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 115454224302128) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521685) (lf 7822194192156302082076) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663171) (lf 1080981565829988430) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 8560027917512914272268) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 1044949469739221048) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174565) (lf 102258474123304) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 107758515421204) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1098976173398310932) (lf 68727597867123) (lf 68727597867123)) (node (lf 878304192388087836) (lf 9003002015344788996178) (lf 878304192388087836) (lf 878304192388087836))) (node (node (lf 1071961176664227982) (lf 981879282806980652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 7674692301558441803812) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1116987276527599660))) (node (node (node (lf 10537246859) (lf 116561319460942) (lf 10537246859) (lf 10537246859)) (node (lf 7010609527555859234970) (lf 1117010363385823284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 1044942872669577284) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 936857579513495600) (lf 3211559) (lf 3211559))) (node (node (lf 120958896808076) (lf 9150404801462079504412) (lf 120958896808076) (lf 120958896808076)) (node (lf 5436399685) (lf 9150666047623862812768) (lf 5436399685) (lf 5436399685)) (node (lf 138554573144292) (lf 882782497342423052) (lf 138554573144292) (lf 138554573144292)) (node (lf 3309923) (lf 9002920938456868274236) (lf 3309923) (lf 3309923))) (node (node (lf 90068884532267570048622626) (lf 1116992771199516712) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132995624981) (lf 134155384815636) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 945864778902454292) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 94562496643112)) (node (node (lf 102816619585683) (lf 1080958476085739564) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555702301) (lf 122609103093808) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056879) (lf 9002947946860493013028) (lf 1056879) (lf 1056879)) (lf 963877534318641198))) (node (node (node (lf 5570207763) (lf 1008923975214694486) (lf 5570207763) (lf 5570207763)) (node (lf 4094074909) (lf 1135009369000869946) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 936846584397103154) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 9150539909450900865052) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 882810539720867852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 8560199085085080240196) (lf 3252619) (lf 3252619))) (node (node (lf 24741897609229) (lf 136347495546920) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 909832139095752740) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 8560036937906308562980) (lf 16577650871) (lf 16577650871)) (lf 119857706909736)) (node (node (lf 29140480991253) (lf 1135002771930906670) (lf 29140480991253) (lf 29140480991253)) (node (lf 1135030266232520916) (lf 1004418177570586674) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 1098969576328593446) (lf 1958111) (lf 1958111)) (lf 117660831105076)))) (node (node (node (node (lf 106663500726410) (lf 1135014320695902262) (lf 106663500726410) (lf 106663500726410)) (node (lf 135801968418983) (lf 9298276001523035996206) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095471648) (lf 134153237332024) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1157563659344281824) (lf 8560136020396645777450) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10537361547) (lf 85765396955164) (lf 10537361547) (lf 10537361547)) (node (lf 3825606689) (lf 1008926169741606988) (lf 3825606689) (lf 3825606689)) (node (lf 7584161833) (lf 1099005860212703327) (lf 7584161833) (lf 7584161833)) (node (lf 3391821) (lf 990899676335603768) (lf 3391821) (lf 3391821))) (node (node (lf 30239724199943) (lf 1135001672419213352) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436465229) (lf 122606686879764) (lf 5436465229) (lf 5436465229)) (node (lf 7718199347) (lf 108856349163540) (lf 7718199347) (lf 7718199347)) (node (lf 119859854393379) (lf 7748569370736682729546) (lf 119859854393379) (lf 119859854393379))) (node (node (lf 61026184060971) (lf 7895990184446622285868) (lf 61026184060971) (lf 61026184060971)) (node (lf 67626206978123) (lf 1004417077253636134) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 8560090981101837107236) (lf 16980599019) (lf 16980599019)) (lf 107213927055404))) (node (node (node (lf 11476770955) (lf 10939383884) (lf 11476770955) (lf 11476770955)) (node (lf 67624059232299) (lf 131948912148532) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 891820484734795844) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 891816085010481200) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569869) (lf 8264925057125391384604) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943859833552900) (lf 1080987063388209230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925323) (lf 7305676342096147333132) (lf 1925323) (lf 1925323)) (node (lf 3490139) (lf 1044956066809086008) (lf 3490139) (lf 3490139))) (node (node (lf 57728185999399) (lf 117653515960360) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 111063492804628) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 115454224302100) (lf 66528305913909) (lf 66528305913909)) (lf 954870333855924252)) (node (node (lf 62125695688745) (lf 7822239236948668891180) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 1004418177033715754) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 7305793448880598712356) (lf 16980599029) (lf 16980599029)) (lf 107214061076526))) (node (node (node (lf 1171471) (lf 123158389325902) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 1117024657037197364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 936859778536783920) (lf 3195179) (lf 3195179))) (node (node (lf 221207) (lf 9297996768450533867548) (lf 221207) (lf 221207)) (node (lf 1477237857751449668) (lf 105012755857420) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 138554170441900) (lf 7231970430594467725324) (lf 138554170441900) (lf 138554170441900)) (node (lf 3260777) (lf 9002947960054632546364) (lf 3260777) (lf 3260777))) (node (node (lf 102815948431499) (lf 1116994970222805032) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 105014366699556) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 1098989367538040852) (lf 2023543) (lf 2023543)) (lf 10939170856)) (node (node (lf 837769598262853778) (lf 8855392013067104190508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 122610311200816) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 801731996492890150) (lf 2105595) (lf 2105595)) (lf 1008913530592428078))) (node (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 116553870327884) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 1004418179583852624) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 9002857882564526833714) (lf 3440955) (lf 3440955))) (node (node (lf 1351843) (lf 9298122869240100470812) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 1004411577950584844) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312605488242360368) (lf 9002956940865608237068) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3506553) (lf 8117513256112264724548) (lf 3506553) (lf 3506553))) (node (node (lf 33538393350157) (lf 1117009263874179112) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134471) (lf 1004418176631062564) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 7231889378995314442276) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 131952334995496)) (node (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135028616763703452) (lf 1098983324385181746) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 7674755353052736733222) (lf 2105473) (lf 2105473)) (lf 131954482479156)))) (node (node (node (node (lf 2483200005) (lf 107214866595898) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220161190) (lf 1116992771199516724) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564942032) (lf 1004410481660166204) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293443) (lf 8560226092389193351210) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 1008892084880736284) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253529661472) (lf 1080987063388209228) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 136905372803301) (lf 738667307924226060) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457359) (lf 945864778902454328) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 95662612267048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 14965669908) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 120952453464084) (lf 16443662515) (lf 16443662515)) (node (lf 878296495806578716) (lf 9002956974950468698186) (lf 878296495806578716) (lf 878296495806578716))) (node (node (lf 11142328842871013425166) (lf 9150368781461153497132) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510733439179) (lf 1098983323579875366) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 891802890870915108) (lf 16846315707) (lf 16846315707)) (lf 954870334929666092))) (node (node (node (lf 11476885643) (lf 119857706909772) (lf 11476885643) (lf 11476885643)) (node (lf 11585104750433446281242) (lf 123151745400884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990891) (lf 1004417079266902084) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 891820483057057840) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 837755296490618908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 8043744303011894837332) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 846753699786522636) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 8117450201319434911804) (lf 3408225) (lf 3408225))) (node (node (lf 57728186064937) (lf 136347495333928) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929206034056162730178) (lf 115461539381268) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187076642734132) (lf 1098981670956531732) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1008913529384468508)) (node (node (lf 7583703081) (lf 954857684640301100) (lf 7583703081) (lf 7583703081)) (node (lf 51133398294557) (lf 105015306240048) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 9002893903664964468772) (lf 17249050845) (lf 17249050845)) (lf 878304193596047406))) (node (node (node (lf 1433743) (lf 963886881576763476) (lf 1433743) (lf 1433743)) (node (lf 4094124061) (lf 1008906378532192310) (lf 4094124061) (lf 4094124061)) (node (lf 15638241477) (lf 1004423676470984774) (lf 15638241477) (lf 15638241477)) (node (lf 3440943) (lf 990906273405468720) (lf 3440943) (lf 3440943))) (node (node (lf 1564827) (lf 981870486714155036) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 860280996711710732) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 7674737355146901635140) (lf 3441009) (lf 3441009))) (node (node (lf 8633859947400709554314) (lf 119852807847976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509879364) (lf 105014366765092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130803) (lf 1098993765584617492) (lf 16712130803) (lf 16712130803)) (lf 102265520603176)) (node (node (lf 8929061901273685835922) (lf 8855446056262632734764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 122607492333618) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 1044926379994775590) (lf 2105535) (lf 2105535)) (lf 1135002774548742190))) (node (node (node (lf 46732801187861) (lf 1117012567442522202) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021037) (lf 131948912164940) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 1099000918584492112) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8117504239017405317170) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 783720896249823272) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 945832893937762316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194345) (lf 90163711868948) (lf 16175194345) (lf 16175194345)) (node (lf 3244411) (lf 9003002007648207601732) (lf 3244411) (lf 3244411))) (node (node (lf 95119232770189) (lf 1117010363385823272) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868629) (lf 1044957720103157796) (lf 16711868629) (lf 16711868629)) (node (lf 16712130805) (lf 90163711967268) (lf 16712130805) (lf 16712130805)) (lf 138549404860456)) (node (node (lf 64325255864341) (lf 1080959575597350958) (lf 64325255864341) (lf 64325255864341)) (node (lf 778331) (lf 107758515421240) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 882798990016774186) (lf 1056893) (lf 1056893)) (lf 138551552344116))))) (node (node (node (node (node (lf 286739) (lf 963877534855512118) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 8043735274921919152174) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 114362027737144) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 6936777505910978658346) (lf 1056881) (lf 1056881))) (node (node (lf 10182981059645553156100) (lf 1117015865977405536) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138551150198940) (lf 1008922871206674508) (lf 138551150198940) (lf 138551150198940)) (node (lf 9076870068535266164902) (lf 1044957723190165586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 936852081955274808) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 94563234840616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535523139655) (lf 1044912086343999500) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248952529) (lf 1044925280483049492) (lf 17248952529) (lf 17248952529)) (node (lf 3506557) (lf 7748569368537659473990) (lf 3506557) (lf 3506557))) (node (node (lf 103915460010125) (lf 1117024657037197352) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950549) (lf 1004400584578973734) (lf 16711950549) (lf 16711950549)) (node (lf 1153058410315284712) (lf 1044925280483147812) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 94568939159596))) (node (node (node (lf 4765048839) (lf 1008908582051905594) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 1116994970222805044) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3260685) (lf 108856349229104) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 774704901304713244) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1008922871206674510) (lf 680003) (lf 680003)) (node (lf 136355549880548) (lf 7453223273088327909388) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424597) (lf 1044946171204288568) (lf 3424597) (lf 3424597))) (node (node (lf 126456052375714) (lf 1116988373152940072) (lf 126456052375714) (lf 126456052375714)) (node (lf 7584096337) (lf 105015977410580) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 891810587452260372) (lf 16309182643) (lf 16309182643)) (node (lf 819744752848519196) (lf 9003002014245277368400) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 855780147877691534) (lf 94563234906156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 860290894329774122) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 7231970443788607258660) (lf 2072701) (lf 2072701)) (lf 1008900885470511148))) (node (node (node (lf 9887652997285959254020) (lf 131954482479180) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916399583387) (lf 1135023662652096564) (lf 103916399583387) (lf 103916399583387)) (node (lf 1597603) (lf 990899676537126980) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 1044942872669356080) (lf 3260709) (lf 3260709))) (node (node (lf 120956816408716) (lf 1080949679992504348) (lf 120956816408716) (lf 120956816408716)) (node (lf 14362927298) (lf 9150666041026793046100) (lf 14362927298) (lf 14362927298)) (node (lf 16175112365) (lf 990868890009862156) (lf 16175112365) (lf 16175112365)) (node (lf 3539297) (lf 7674755365147364638780) (lf 3539297) (lf 3539297))) (node (node (lf 58827831877675) (lf 963870381587218472) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 127550328922132) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 990899676335603732) (lf 139104664461525) (lf 139104664461525)) (lf 1135014318951071772)) (node (node (lf 63225878470707) (lf 1116987273641558060) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057749) (lf 107758515421232) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980353213) (lf 8117477209723059650596) (lf 16980353213) (lf 16980353213)) (lf 954858789453594670))) (node (node (node (lf 13959807116) (lf 1117009268907638868) (lf 13959807116) (lf 13959807116)) (node (lf 33539064438813) (lf 102259816497210) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547845) (lf 1004417079669555274) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 1044956066809086000) (lf 3277107) (lf 3277107))) (node (node (lf 270365) (lf 981870486714171420) (lf 270365) (lf 270365)) (node (lf 128657491845314) (lf 122604942196748) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040943791) (lf 9002902897670079692812) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 7674755369545411149892) (lf 3178869) (lf 3178869))) (node (node (lf 33538393350187) (lf 116553870327848) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832804037) (lf 882795693293994020) (lf 14832804037) (lf 14832804037)) (node (lf 16577880247) (lf 747687701855387684) (lf 16577880247) (lf 16577880247)) (lf 116559171977256)) (node (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709890928797) (lf 1004411580500721714) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023663) (lf 891803990382542886) (lf 2023663) (lf 2023663)) (lf 13086851124)))) (node (node (node (node (lf 1597579) (lf 1008913531129298998) (lf 1597579) (lf 1597579)) (node (lf 65424633258023) (lf 8855446057362144362542) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695248) (lf 127556167467064) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050849) (lf 7305757423382114566186) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 1135043458626453624) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 981902372551442508) (lf 1564855) (lf 1564855)) (node (lf 7047274537) (lf 1044957723861254236) (lf 7047274537) (lf 7047274537)) (node (lf 3424585) (lf 909834881834975288) (lf 3424585) (lf 3424585))) (node (node (lf 30239724216359) (lf 1008900880973791272) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 105014366601236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 3758489620) (lf 7852679251) (lf 7852679251)) (node (lf 3408255) (lf 9002956972751445442630) (lf 3408255) (lf 3408255))) (node (node (lf 846771849111306380) (lf 783720898263105580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136354475983060) (lf 882796792805621798) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255135803) (lf 7231925407792333471780) (lf 8255135803) (lf 8255135803)) (lf 837764099630121004))) (node (node (node (lf 5033517067) (lf 1116999922454822970) (lf 5033517067) (lf 5033517067)) (node (lf 8120639529) (lf 117653516156980) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 1098983325056270396) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 127550328602672) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 783712100559470620) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 1117010363385823310) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 765688905688498188) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 1098992666072973368) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241189) (lf 5100699688) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 122608700391444) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 103358120001556) (lf 66528306159701) (lf 66528306159701)) (node (lf 89620667269148) (lf 9003056058540317540434) (lf 89620667269148) (lf 89620667269148))) (node (node (lf 8781505959233624260750) (lf 1008900880973856812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 1004413778987139114) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8117414159328276348964) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116999921515298860))) (node (node (node (lf 11610988683) (lf 117660831105102) (lf 11610988683) (lf 11610988683)) (node (lf 9224227824150620029098) (lf 1117012562409111604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1044957722250641476) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 990900775847247920) (lf 3227943) (lf 3227943))) (node (node (lf 270363) (lf 837755297698627612) (lf 270363) (lf 270363)) (node (lf 7047012421) (lf 105012756471820) (lf 7047012421) (lf 7047012421)) (node (lf 1135039063198040236) (lf 909804095509299212) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3342691) (lf 7748569363040101335100) (lf 3342691) (lf 3342691))) (node (node (lf 90068884478223274941366282) (lf 102259682132008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158341) (lf 860278799299035172) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 990900775847247892) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107213926793256)) (node (node (lf 133603213631667) (lf 7896161321232462676012) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 114362027737136) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 8560235096289913225252) (lf 1007735) (lf 1007735)) (lf 981880387217866798))) (node (node (node (lf 5570453523) (lf 1008923977362178134) (lf 5570453523) (lf 5570453523)) (node (lf 8389107765) (lf 8043735281518988918842) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1044957722653294666) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1044932977064607794) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 882782499154460684) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 7748569336651822268428) (lf 62129856913457) (lf 62129856913457)) (node (lf 3375481) (lf 9002920942854914785348) (lf 3375481) (lf 3375481))) (node (node (lf 33538124898317) (lf 963886874261880872) (lf 33538124898317) (lf 33538124898317)) (node (lf 65426781003847) (lf 1004413778584485924) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 765702099828031524) (lf 2039929) (lf 2039929)) (lf 119859854393384)) (node (node (lf 64324987412517) (lf 7822239238048180518958) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008927827197329564) (lf 990896933328093234) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958079) (lf 7453331373773036159014) (lf 1958079) (lf 1958079)) (lf 119859854393396)))) (node (node (node (node (lf 1409392645) (lf 102265520750650) (lf 1409392645) (lf 1409392645)) (node (lf 104465887019174) (lf 837769590141796404) (lf 104465887019174) (lf 104465887019174)) (node (lf 12987084341976450596896) (lf 134155384815672) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 7674728333653995716650) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 819740897712603164) (lf 12550643867) (lf 12550643867)) (node (lf 8657510449) (lf 1080983764853276748) (lf 8657510449) (lf 8657510449)) (node (lf 8121032745) (lf 1099005867393450088) (lf 8121032745) (lf 8121032745)) (node (lf 3359055) (lf 1044942872669356088) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 95661001654312) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 105014769303572) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 111055640854548) (lf 16577896691) (lf 16577896691)) (node (lf 89620666974236) (lf 8117504252211544850506) (lf 89620666974236) (lf 89620666974236))) (node (node (lf 25841409253391) (lf 8043564137036567134252) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694859) (lf 1004418176765280294) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 9002812838871671652388) (lf 16980599003) (lf 16980599003)) (lf 94568939372588))) (node (node (node (lf 13624254603) (lf 13086867532) (lf 13624254603) (lf 13624254603)) (node (lf 32439015923739) (lf 136347495530548) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1004411581708681284) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 909830483788398640) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 8855220867485170778140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14228693186) (lf 1117015860944044110) (lf 14228693186) (lf 14228693186)) (node (lf 1925291) (lf 7674611223571009454092) (lf 1925291) (lf 1925291)) (node (lf 3539291) (lf 7305793462074738245692) (lf 3539291) (lf 3539291))) (node (node (lf 31339370061861) (lf 119852807651368) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953392339) (lf 122609103093780) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 127550328602644) (lf 68727329169461) (lf 68727329169461)) (lf 963877533110681628)) (node (node (lf 7583703087) (lf 9150404810258172526636) (lf 7583703087) (lf 7583703087)) (node (lf 53332555816989) (lf 990896932791222314) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 7453367401470543560740) (lf 16980599005) (lf 16980599005)) (lf 819750800632234030))) (node (node (node (lf 3154239499) (lf 131954482479182) (lf 3154239499) (lf 3154239499)) (node (lf 1548349) (lf 1135043453861691444) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 990902974870536240) (lf 3244331) (lf 3244331))) (node (node (lf 188431) (lf 85767142080540) (lf 188431) (lf 188431)) (node (lf 180325276237892) (lf 122604941901836) (lf 180325276237892) (lf 180325276237892)) (node (lf 138554573095084) (lf 7305757406889440149516) (lf 138554573095084) (lf 138554573095084)) (node (lf 3285391) (lf 8117513251714218213436) (lf 3285391) (lf 3285391))) (node (node (lf 102816082649227) (lf 5235114024) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 122606552743972) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 1098992666072973332) (lf 8121147479) (lf 8121147479)) (lf 13086654504)) (node (node (lf 1089973376620322978) (lf 9150539918246993887276) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718491165) (lf 127556167467056) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 91263223595046) (lf 2105591) (lf 2105591)) (lf 1080959579020197934))) (node (node (node (lf 115460667555987) (lf 1008926174237950042) (lf 115460667555987) (lf 115460667555987)) (node (lf 33538661785629) (lf 117653516173388) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 1004423677142073424) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 9002893911361545863218) (lf 3522875) (lf 3522875))) (node (node (lf 1368227) (lf 8265123215508996046876) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 1004413776973873164) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323012656) (lf 8560280119092047478796) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539321) (lf 8560235113882099269700) (lf 3539321) (lf 3539321))) (node (node (lf 33538124849165) (lf 1135023662652096552) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650887) (lf 990896932388569124) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 7305676355290286866468) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 131954482479144)) (node (node (lf 64325524332597) (lf 95662746730542) (lf 64325524332597) (lf 64325524332597)) (node (lf 1135030266232471708) (lf 1099000916571226162) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067577) (lf 8117504232420335550502) (lf 8658067577) (lf 8658067577)) (lf 136350381572148)))) (node (node (node (node (lf 4630683653) (lf 954865386523361338) (lf 4630683653) (lf 4630683653)) (node (lf 3825655861) (lf 102259682132020) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 1004411581171810364) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 97860293378096) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 1080949679992406044) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253261226016) (lf 1117015860944044108) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1117024664621465828) (lf 738667308461096972) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490127) (lf 1044943972181000248) (lf 3490127) (lf 3490127))) (node (node (lf 127005875364007) (lf 95662746484776) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 105015306240020) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 127550328537108) (lf 16577880275) (lf 16577880275)) (node (lf 783715955829489692) (lf 8560280153176907939914) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 11142328842320922066958) (lf 9297942734051098345516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 138003542139091) (lf 1099000915765919782) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 936838887815708708) (lf 16846250203) (lf 16846250203)) (lf 963864889196724268))) (node (node (node (lf 13624369291) (lf 119859854393420) (lf 13624369291) (lf 13624369291)) (node (lf 11585104750433446215706) (lf 131948912164916) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925315) (lf 945863686705791044) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 909834881834975280) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186381) (lf 85767007666204) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 8265105231896812109908) (lf 5839118407) (lf 5839118407)) (node (lf 16980517099) (lf 882782497342357516) (lf 16980517099) (lf 16980517099)) (node (lf 3440993) (lf 8560172059089269456956) (lf 3440993) (lf 3440993))) (node (node (lf 10920940896786848227366) (lf 138546787024936) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8043744303020015894674) (lf 122609640030228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 891820483057057812) (lf 139104933028083) (lf 139104933028083)) (lf 1080953531236483100)) (node (node (lf 11216124826914795126824) (lf 963864884029259820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718605901) (lf 12818251824) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050813) (lf 7674737337554715590692) (lf 17249050813) (lf 17249050813)) (lf 95668450983982))) (node (node (node (lf 1171597) (lf 981901280086278228) (lf 1171597) (lf 1171597)) (node (lf 8389107771) (lf 1116992771199696950) (lf 8389107771) (lf 8389107771)) (node (lf 15638241445) (lf 1044943972181205062) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 1044949469739221040) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 1008892084881031196) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 105012756086796) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 7674728317161321299980) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 7748524331441874059332) (lf 3457393) (lf 3457393))) (node (node (lf 8633913990596238000266) (lf 123151745384488) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544200348022960848916) (lf 122606552809508) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130791) (lf 1044956066809085972) (lf 16712130791) (lf 16712130791)) (lf 107214866432040)) (node (node (lf 33538930286643) (lf 9150666019036560490540) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103053766869) (lf 860290894866645042) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 801731996895559718) (lf 2056439) (lf 2056439)) (lf 1135014320159031342))) (node (node (node (lf 10182836931262867980292) (lf 1135026965952036954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100906021021) (lf 136347495546956) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 990907379560972370) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 9003056040948131495986) (lf 3440961) (lf 3440961))) (node (node (lf 29140078370853) (lf 94561490010152) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140365) (lf 1004418175020449804) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194321) (lf 846766893925957652) (lf 16175194321) (lf 16175194321)) (node (lf 3375485) (lf 9003056050843736145988) (lf 3375485) (lf 3375485))) (node (node (lf 11611234469) (lf 1008926169741606952) (lf 11611234469) (lf 11611234469)) (node (lf 1761493) (lf 1098983323445657636) (lf 1761493) (lf 1761493)) (node (lf 16712130793) (lf 846766893926055972) (lf 16712130793) (lf 16712130793)) (lf 138551552344104)) (node (node (lf 33538661720085) (lf 1116988373153185838) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 122608700391480) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 936842186350526506) (lf 8658034801) (lf 8658034801)) (lf 100066497495094))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981884785264377910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 8855392014166615818286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 122609505796152) (lf 1843297) (lf 1843297)) (node (lf 1056865) (lf 846770192461004842) (lf 1056865) (lf 1056865))) (node (node (lf 5838921751) (lf 1135030264486920288) (lf 5838921751) (lf 5838921751)) (node (lf 1135011022429847708) (lf 1080980466318344268) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1908841) (lf 1098993770618060882) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1044938474622779448) (lf 3178821) (lf 3178821))) (node (node (lf 15302172834) (lf 954857684640038952) (lf 15302172834) (lf 15302172834)) (node (lf 61028331806791) (lf 1044957718492545036) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731804368) (lf 1098968476816801812) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539325) (lf 9002947965552190685254) (lf 3539325) (lf 3539325))) (node (node (lf 12684992677) (lf 783720896652492844) (lf 12684992677) (lf 12684992677)) (node (lf 1843413) (lf 105014500982822) (lf 1843413) (lf 1843413)) (node (lf 2056315) (lf 1098968476816900132) (lf 2056315) (lf 2056315)) (lf 94562496708652))) (node (node (node (lf 1138699) (lf 1008913531397734458) (lf 1138699) (lf 1138699)) (node (lf 3825639465) (lf 1135009369000722484) (lf 3825639465) (lf 3825639465)) (node (lf 106994141370981130044981282) (lf 990896933999181884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 111055640920112) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 6862963500321660567580) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 981902372551442510) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 945870276460675128) (lf 3408215) (lf 3408215))) (node (node (lf 1035927981531652258) (lf 1135002771930857512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079633) (lf 122608163454996) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056519836713138) (lf 936846584397053972) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878301993364799516) (lf 9003056057440805912656) (lf 878301993364799516) (lf 878301993364799516))) (node (node (lf 1071961176664260774) (lf 954857684640104492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 1004406082405629994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 7305757420083579682852) (lf 68727329235005) (lf 68727329235005)) (lf 1008913530458210348))) (node (node (node (lf 9887797121270128132100) (lf 136352529055820) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816351084699) (lf 981902372551442484) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1004423676336767044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1098986069003108400) (lf 3309861) (lf 3309861))) (node (node (lf 120958896808090) (lf 1116978477548339228) (lf 120958896808090) (lf 120958896808090)) (node (lf 15436669122) (lf 8265123247394833252438) (lf 15436669122) (lf 15436669122)) (node (lf 16980517037) (lf 1044912086343614476) (lf 16980517037) (lf 16980517037)) (node (lf 3162467) (lf 7748542341442337062972) (lf 3162467) (lf 3162467))) (node (node (lf 32438747488267) (lf 1008906378532012072) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995625029) (lf 127558314950676) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 1044942872669356052) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 94560953106467)) (node (node (lf 92487031301390908245950482) (lf 954857684640317484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555767837) (lf 122608700391472) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 8117504231320823922724) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 954870335063883822))) (node (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 981886979388571706) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 1004418179181199434) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 1098999263142838320) (lf 3309875) (lf 3309875))) (node (node (lf 6509830173) (lf 8043735265026314502172) (lf 6509830173) (lf 6509830173)) (node (lf 119860392116362) (lf 860290892316508172) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040911023) (lf 7748542315054057996300) (lf 16040911023) (lf 16040911023)) (node (lf 3277173) (lf 7748542345840383574084) (lf 3277173) (lf 3277173))) (node (node (lf 26941055131661) (lf 123151745400872) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443482325) (lf 1004410480049553444) (lf 16443482325) (lf 16443482325)) (node (lf 16577781975) (lf 6936723459416915230756) (lf 16577781975) (lf 16577781975)) (lf 116561319460904)) (node (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218653) (lf 1004417078058942514) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 936839987327336486) (lf 2023647) (lf 2023647)) (lf 13086867508)))) (node (node (node (node (lf 1335443) (lf 1080963977066709046) (lf 1335443) (lf 1335443)) (node (lf 11437512781245968695318) (lf 9150593962542034059310) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12986944728738600452128) (lf 127550328922168) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018097) (lf 7453331375972059414570) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107389979) (lf 774704900767809564) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1008923970718318668) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 1098999268176199772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457353) (lf 936856480001851448) (lf 3457353) (lf 3457353))) (node (node (lf 30239321546759) (lf 1080958476085461032) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644900102929432590) (lf 122606552645652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 103358119936020) (lf 7852679219) (lf 7852679219)) (node (lf 3506559) (lf 9003002008747719229510) (lf 3506559) (lf 3506559))) (node (node (lf 1433647) (lf 783720898397323308) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 1004410480183771174) (lf 1794139) (lf 1794139)) (node (lf 114248065300118170422165562) (lf 7305712384087305895972) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 878304193461829676))) (node (node (node (lf 9597722763) (lf 1135009371618508858) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 119852807847988) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1099000917242314812) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 134148203675696) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 6862972507520915324956) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1135024762163740750) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 6936741460621285212172) (lf 1958123) (lf 1958123)) (node (lf 3391835) (lf 1044950569250865208) (lf 3391835) (lf 3391835))) (node (node (lf 31339370061863) (lf 5234917416) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438020456222141603906) (lf 108864469516308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 107756703383572) (lf 68727597867093) (lf 68727597867093)) (node (lf 107212853313564) (lf 9003056064037875679324) (lf 107212853313564) (lf 107212853313564))) (node (node (lf 3288719405) (lf 1116987273641361452) (lf 3288719405) (lf 3288719405)) (node (lf 53332555817045) (lf 936853737262678058) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227422780) (lf 8560136017098110894116) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 1135001675037114412))) (node (node (node (lf 11611119757) (lf 119859854393422) (lf 11611119757) (lf 11611119757)) (node (lf 9224227824150620029082) (lf 1080987063388209204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 1098986074036666436) (lf 7047258149) (lf 7047258149)) (node (lf 3424553) (lf 1044943972181000240) (lf 3424553) (lf 3424553))) (node (node (lf 270359) (lf 8264979100320919928860) (lf 270359) (lf 270359)) (node (lf 7047094343) (lf 107764958093380) (lf 7047094343) (lf 7047094343)) (node (lf 131957100675244) (lf 936825693676175372) (lf 131957100675244) (lf 131957100675244)) (node (lf 3178857) (lf 8117504244514963456060) (lf 3178857) (lf 3178857))) (node (node (lf 102816082665643) (lf 954865381221548072) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734814781461) (lf 1004393987374891044) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 1098987168514752532) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 95668450738216)) (node (node (lf 133602945163411) (lf 8043735273822407524396) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718556749) (lf 122609505796144) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 9003056033251550101540) (lf 1007727) (lf 1007727)) (lf 981891932828155950))) (node (node (node (lf 12013756563) (lf 1080981571400237142) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 9150539925943575281722) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 1098989372571549770) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1098976173398360114) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 8043744272225569259548) (lf 352291) (lf 352291)) (node (lf 51132727140427) (lf 1004410478438940684) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454063665) (lf 8560226075896518934540) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424633) (lf 8560226106682844512324) (lf 3424633) (lf 3424633))) (node (node (lf 33538393350181) (lf 1008922871206674472) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 1004417077119418404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 765702100364902436) (lf 66528306077753) (lf 66528306077753)) (lf 123156241842216)) (node (node (lf 64324987412501) (lf 7822257252446690033710) (lf 64324987412501) (lf 64324987412501)) (node (lf 9298167940976811344028) (lf 1004423675128807474) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1827007) (lf 8560172046994641551398) (lf 1827007) (lf 1827007)) (lf 123158389325876)))) (node (node (node (node (lf 2483134469) (lf 107214866579514) (lf 2483134469) (lf 2483134469)) (node (lf 135252682399922) (lf 100060658843700) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101305041) (lf 882810542942093372) (lf 15101305041) (lf 15101305041)) (node (lf 3219847) (lf 8117450191423830261802) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 85767007567900) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529727024) (lf 1117012562409111628) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 108807751488355205487820840) (lf 76969035333644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408207) (lf 1098986069003108408) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120685952419553314) (lf 819750793317302312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62127843434573) (lf 122606955347988) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846332147) (lf 114354578391060) (lf 16846332147) (lf 16846332147)) (node (lf 107212853018652) (lf 8560226109981379395658) (lf 107212853018652) (lf 107212853018652))) (node (node (lf 61026049810471) (lf 8264925065921484406828) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 846766893926121508) (lf 16980598971) (lf 16980598971)) (lf 107213927071788))) (node (node (node (lf 11476787339) (lf 116561319460940) (lf 11476787339) (lf 11476787339)) (node (lf 67623924949035) (lf 116553870327860) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 909834889686761540) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 936852081955274800) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 9297942725255005323292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15302435010) (lf 1135030259721961550) (lf 15302435010) (lf 15302435010)) (node (lf 16040943819) (lf 8117333081340843999244) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 7453367414664683094076) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 123151745187880) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410819158163) (lf 114362027737108) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434528969722038816768052) (lf 134148203675668) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 981891931620196380)) (node (node (lf 3288703017) (lf 7822257251347178405932) (lf 3288703017) (lf 3288703017)) (node (lf 51133398294605) (lf 1004423674591936554) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598973) (lf 7674728330355460833316) (lf 16980598973) (lf 16980598973)) (lf 878301994572759086))) (node (node (node (lf 5301985295) (lf 136352529055822) (lf 5301985295) (lf 5301985295)) (node (lf 4094124085) (lf 7822257256844736544822) (lf 4094124085) (lf 4094124085)) (node (lf 1908965) (lf 1004417079401119814) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 1044946171204288560) (lf 3457325) (lf 3457325))) (node (node (lf 10551960966120767406094) (lf 954848888547278876) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 180326886932550) (lf 860277698176778252) (lf 180326886932550) (lf 180326886932550)) (node (lf 1957999) (lf 8117414146134136815628) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 9002956967253887303740) (lf 3375473) (lf 3375473))) (node (node (lf 6862972516324592599178) (lf 116553870311464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 860285396368900132) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 990907372917112852) (lf 8121147447) (lf 8121147447)) (lf 100066497314856)) (node (node (lf 1089971177395601554) (lf 9298113870836938735660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890978005) (lf 127558314950704) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 846767993437683750) (lf 2105583) (lf 2105583)) (lf 1080971124630487086))) (node (node (node (lf 46731190509587) (lf 1008926176385433690) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723570810909) (lf 119852807864396) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 1044957723055947856) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9002902918560800620594) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 9298140883638609985564) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 1004417075508805644) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991730552880) (lf 9003001976861882023948) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3187075) (lf 9002956971651933814852) (lf 3187075) (lf 3187075))) (node (node (lf 11068316686594672459788) (lf 1008923970718318632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1108007568553951430) (lf 1004423674189283364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417144) (lf 7674611236765148987428) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 136350381572136)) (node (node (lf 31339638464533) (lf 981880382318805038) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 122608163455032) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 8560226090190170095654) (lf 8658067569) (lf 8658067569)) (lf 136352529055796)))) (node (node (node (node (lf 4630814725) (lf 954870335869190202) (lf 4630814725) (lf 4630814725)) (node (lf 31339772813353) (lf 954865381221548084) (lf 31339772813353) (lf 31339772813353)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 846774590507466800) (lf 3482023) (lf 3482023))) (node (node (lf 14698111115) (lf 1116978477548240924) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1135030259721961548) (lf 1597507) (lf 1597507)) (node (lf 131957033582820) (lf 6936714439023520940044) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539279) (lf 1098987168514752568) (lf 3539279) (lf 3539279))) (node (node (lf 100067236438178) (lf 954858784151683112) (lf 100067236438178) (lf 100067236438178)) (node (lf 6510223437) (lf 122607492284436) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 134148203610132) (lf 16577880243) (lf 16577880243)) (node (lf 878297595318222876) (lf 9003002010946742485066) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 96218744414351) (lf 819749693805723692) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139083) (lf 105014769352746) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 945846087204667428) (lf 16846250171) (lf 16846250171)) (lf 963877534184423468))) (node (node (node (lf 13624500363) (lf 123156241842252) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 136347495546932) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 945863680263340100) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 936856480001851440) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730843) (lf 954848888547082268) (lf 121508719730843) (lf 121508719730843)) (node (lf 6912860231) (lf 8855401042256591503444) (lf 6912860231) (lf 6912860231)) (node (lf 16175161517) (lf 891789696731316236) (lf 16175161517) (lf 16175161517)) (node (lf 3473761) (lf 9002893916859104002108) (lf 3473761) (lf 3473761))) (node (node (lf 1400875) (lf 837769590141796392) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 120959097602068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 909834881834975252) (lf 136905641320661) (lf 136905641320661)) (lf 1080971123422527516)) (node (node (lf 1466419) (lf 981879282807177260) (lf 1466419) (lf 1466419)) (node (lf 51133398229021) (lf 105015977410608) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549853) (lf 8560181053094384680996) (lf 16980549853) (lf 16980549853)) (lf 107214061273134))) (node (node (node (lf 14026924173) (lf 1008922875703066708) (lf 14026924173) (lf 14026924173)) (node (lf 33539064504365) (lf 9150539923744552026166) (lf 33539064504365) (lf 33539064504365)) (node (lf 2007269) (lf 1044957722384859206) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 990907372917112880) (lf 3162419) (lf 3162419))) (node (node (lf 1564815) (lf 1080949679992700956) (lf 1564815) (lf 1564815)) (node (lf 58829174317131) (lf 860285394758287372) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194347) (lf 7748515293456293724172) (lf 16175194347) (lf 16175194347)) (node (lf 3482023) (lf 8117459212916736180292) (lf 3482023) (lf 3482023))) (node (node (lf 8633913991695749628042) (lf 131948912148520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832804051) (lf 860290893927120932) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 1098999263142838292) (lf 16712130775) (lf 16712130775)) (lf 10939367464)) (node (node (lf 31339638579237) (lf 819750793317351470) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733455517) (lf 1004406082942500914) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 6936777503711955402790) (lf 2056431) (lf 2056431)) (lf 107214597963828))) (node (node (node (lf 10182981046450943836164) (lf 1080987066810892384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100905906333) (lf 138546787237964) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577781959) (lf 1004423677276291154) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 882808885621522488) (lf 3473729) (lf 3473729))) (node (node (lf 88253503491431971867082756) (lf 819749693805658152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 990896930777956364) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192074449) (lf 882795691481792532) (lf 132507192074449) (lf 132507192074449)) (node (lf 3391869) (lf 7748542346939895201862) (lf 3391869) (lf 3391869))) (node (node (lf 103915460059277) (lf 1080987063388209192) (lf 103915460059277) (lf 103915460059277)) (node (lf 16711950551) (lf 1099000915631702052) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 882795691481890852) (lf 17249018101) (lf 17249018101)) (lf 783720904101576748)) (node (node (lf 64325524299813) (lf 1008901980485697582) (lf 64325524299813) (lf 64325524299813)) (node (lf 778319) (lf 108864469516344) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 990885382684278826) (lf 8658034785) (lf 8658034785)) (lf 107214598144054))))))
set_option maxRecDepth 524288 in
private def p24454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0e34286828ceb1a1433a40d78d86035a31bc6c30c6d1a76361869c8d231b0c35946778d861a42003c677000d18a633b86288c371adc30d46278d6e189a36ec6df0db91a6e36f869a8d1f1b7c34746578dbe195a352c6f10d491aa637886a88d1b1bc434646e78e021bfa357c7010d5d1a4e38086928ce31c0433846c98e161b22356c70b0d591a5638586948cdf1c2c33746698e1619a236ac6d50dcd163e375858e8cbb1bac32e46238dd6188a363c6f70d8d185637b86148d431bdc35045d18e221742366c70d0ba11b2e38785d08d931c242e8458f8df6163a213c6c9084d1b1e36384268c7b1b34213463b8d96109a06bc63b01ad187631e80d6800f1874003461b8c36001a30ac615000d0e5e1fd839686df0ff41b7437187fa0dc2185c3ff06150c3e1ff830e9e6b0c8479a4333854a0cca7f0c3f9082110361fc840c881f0fe42074fcb81d23f827dac28b1f953eb61458fac9ed3181c7b44035855600d27bdc5251ef53dc61558f709e9b0a847a64f4981f23d227bbc2ab1eed3d061478f409b130f846c441a7851e069a0d6c28f0359041e079810682af03dc0ab415b81ee056a0acc0f702b10e8e20183a2856b0a9c15a42e785560b9a172c2ab05c90866146821884370a3410d433b855a0cea129c28b04a50936145824c84970a2c125412781ea049a0aec0f702b9074e07c81d283af03e40eb4343855a0d0a19ec2ad0679047e07a811e86ef10141bb4217851a085a0edc0f903b5075607c81d483b303e40ec415f81ee057a163c2a9058d0b0e15482c2858b0aa416242e985560ba2175c2ab05d50d0615683408757100c1d543a788060e9a1d2c40307490ea620183a88837100420d42c985520b227d9c4631f693ebe1568fae888b11147d94f5f81f23d7a7a7c28d1e9d3fd627185069fe70f3c51a41a9879228d2092c11f024a11f40d4464f8de2193a7f8c14114491aae36186aa8cdb1bc43364fef9f6e29427f6c09501853fae31786e89fd312f42618446834717c40d180e28593120c1644fe7885e13527f2c43702453f8e1468561042d3f861fc860708213f6e12d8fda9fbf16541f085c6867f0ab419f4fdd84de3f6e1e38fb69fb30a3c02d8f409faf039412d808b01693f561a88ef29fa70d641a88ef49fa3027c02c80e28d4f17fc1fe8fcd065a1ab4357870b0e021ae43538411019e0dba7e7c45709413efe2ff83c71f7e039c36280b50c731a1431c4fb781d23eda7e6c08f0b1a0cb41cb4fcb8b2e093220ac3f908293f26202840107193f1e23c84a09f8b138426f8446842b0a3410a4fc381ce0f1c1fc85ff082215c47e0c6bd0ddf1bc43774fbf87f2039c1e3841088d311a426a4fbd9abe3bec1a78f2a867f149419f4fbb969632241a78c529f7334ec76b834f1d7d398e7238d1f069e398a19fc073067d3ede1fc860708223dac14d4fb5831213527d9c4370249093e145824e9f6329bc0924faf8806101419d4a6f890211f42f841c781e2071a475c8eb04b629ba7d6c597049d3eae156833e9f530aa423b82c699cb3394675830519e13e9e7718eed060a3bc2090c0f508f20482128c28b04a13e96145859704a13e8e04a80c89f4317d429885ac9f3f013c03241ab851e06aa084c0f308ce04227cec5f70b593e6e14585170a36094a0c2c0f3030a0422344c6b70d113e66035801b04060d447a38f979e860202317c6b70c5d3e5622f85c10a913e4e2e183670a953e4615082ff015e3d347ae8f8f8d1618c633b86309f1b10cc21a85a29f17120c7ba4f8980f602d27c3c45708f216427c2c6ff0e021b627c1c05b00c93e062fd82989eff164430485f09efb0aa420282c8805b00b40a6465f8dee197a7bdc07306853de622e84d4839f004c0e78216806b00d417346598e16196231ac6bb0b271c0431a400380061a522c8c5930b22111a091c0f502453dde01a82e89eeb03d40924f73811a0e627b8c03505d53dbe22b84b3099d3db61fc80e91ed2104c7b5c6810d831b0c3604f6981d20a727b3c58d011e08ea7b2c28b0b3e137c2f84f6388060a2c2d085f09ec3150c2e34f5f8a4a01cc0eb4f5d83de0d6403480829eb7113c0814f59807610e421b843302be02640094f578b2e17c27aac5c509a13d4e09b816302013d462178429058d3d3e2b582169e9b114400e835905653d2e28084fb0be13d2629185a103b13d1e229820302093d160418f438c8a18b636a862c9e83138c0d545838afa160c2f84f3f855612ec01f82e88df303cc23181088da3197c37b86e48ccb0a3c0d446618ba213dc38480038e161b5a000c003000211bc08c46518dee194230bc6170da1186630c8664856f0a9c23482b68c97192c37c86609e7b1be43254f3b854e116c15b41a5851e069279cc64b0df2194a15cc2a70571192637b86489b2b0a9c15b46558dd6195226ac0f30211134626a842b09a136262ca8097074d187e22b85068aa31afc30f86dd09e9152e2a8842d0a9507a6114821d044e252a0f1c1e31d260bd475141e385ee0bfc746410181d604020eec1dd1b12078c6d881df1ce507760f481f503ba07c46ca4f37907a0cb441c41e383c607e46c54e6f855a0aac1538ebf1d963b5c76c82f3072220f26c4cf3703d339bc0f481ff1b1139be6d181e51cdd3cde6cb8e6903da3a2279ac325063629e2799c7bf036a2112798c0e90531) (q (ReplayFast.packedGroup 6 0x28948368feea03f136480f5077829e3e9283ac0992059411e04590468127024404980129e8f06a47a345518c0615440e450738132038a7a3c3ad07623d1a823c267208d290e0d4838714860edc5268097018d3e8e0d48fa3019228940448097149a417481a90718d5e1a5a837c4db07b6293482e906d8d2a41ae36b84f4a0d302547d250678b1609742d74ff189ba06647f78ff0a0cb16942685063998a32f41798cc09ec33d8414d501d8c0a06a42c5825d203a0eb41de8f46a0c312f40ad505f8792413a82ec2dd20b7137418650598b36093c28fc51f0be1066626e8198a09302548245057a0ae0bfc17b8e3ca0af390c17a8e549e8f3d1c0645055829e408c06c8fa4a0a7022c12d80b6a0a309cc2fd829aa09f131c52a504d8b420942825c3cd0bf20722824c14f2046177c12850478b1608f2822c4b502b13b961588ee4a087119415c4cb582e232d2820c0e90c0e105281fc40501c540f62fd901c9ec316247b0503b8d1e1afa7c3c6a906e1292e1c08a4b1f0e28fa81cc39114993fbe2cb830d05b60b7452683d91fdd40de1c3854ca06b163416e8398a067015c18750318b420eaa817c4c5088d40b60268012a0570c4451f88c714aa29441e680e70bf2072435c8695146a137402b830d061e0b6c16e82bd149a292c2d080a107560ea419a83f4a0530af42ac808706e1409e6538cb502c6330a0e8c59b01320744129502189b606d4810502580b6408e0a78664a043405480fc71109e93fbe05083a89f6316bc279c6390e0d06a67d8901f1fde294449d8255146a06a4463827f135e181c07481b7202506a67d884f3203e182c0d48fef14a224ec12a80e70796181c80481c9026a1b143418f30a03f3ec47f78a5101d229542fc893b04aa28d41e481c920121aec0db86e7135e3ff47c24fb19fde3ec4528501b836e06c44d789e9202f016c7cf4fef89e63fbc80b83272035405e80b84f3127606dc26389aea03b0a6c7b0cf610cf5405e49d901d202e13cc308841b01823f447f7901aa03b405c7f7893b05120a147fe901b946a0e1c52182b5056238fa80cc4790245405e19384f2a01b0f9c20d4fef946a1c2e1898a3e8db3025c1d4467f8b120e62279c4f30be6294c49d8255146a1b645288323037603a414d867f0dba13d426c8a3e8db324ec52984f3146a18340dd8a550db21c2c20c838714860f3c72d470b837609547f746d994a60c8451a45cb8d221c1227cc70b09e913ce529893b04aa28d436c81bb09e6231c8068a5107ce4062279c93b14a606ec2498a350642095480a867f0dba13e42e584f28db324ec5298493146a0c8452a85f7037613e437086c10db229441e4840c8db328d449d8a530642124c52a81bb0bee13e436c86e70dc61a0c80b88c709a217dc12a8279144a162c2d783ad20333fbc20d501794a6095480ac0e505a5404e7e690118d021b0420a465781ce0f2c80442d38c0a0a6a0d4ca3504aa06a4169893b04fe26bc0db8657201f2944806c0e90c0e0a6c34086c1063e10527f9c05b0cc9195e1f3841b1fe606dc7f74177853605dc32b867e9fdf18141888a3f2002136437086e30d3a1a0c14d80d1061e0af41c08a4a9f9b181c14d42d3918e0b4c5288fcd1fdd18d631a80b69fdf231c1698a5101ce095451a8fef063e4022805c05b1ff14026303829b200f3dac0e44fef92763fbc0d4893b037640162638a529fdf06dc4d74fcd879628d27c3c4d9057a0c3a169c93b1f0e106c1c3838106220c9c5218a4b146a294c51f82b1092606ec26c82bd05a61a3436d84f29f0f17140d447118d061b8a385cfff082906a63858a5503521c2c52a83870e213e165128d138b1616ba385ca551a2624ec12a8f87135e06dc7f7893b14aa344c7c389af036e095437c8d8301820f6c3858f849f0f17ec12a8279009e28942c58f8514a203a47c38fcca0070af416b4f859fa23e1420d8065070e0f6c02c8a43056a29341738a35147e0ac416e8e3c9fa306c47fb8f8313d1344e52a88c71fa2231c52a8289050a17ec0728d129ca302342c4832d072d344e12a893b1ffa0a6c34086c11f9a294412a893b1ffa0a6c33f86dd1276400420d8381070e3e4c5258a4320060adc51f82c5057a344c72883591c75400e1c38d8719f20d6415a8d7ea0030c441938a53147e124c26c84f69fff1b043704ffd837606c452989e91ff7016c0a78ff989c619927fbc1bb1fe70c9c5294fd1879a0f4c52883871485066e26e819a9f9b07247d8c31f14693e6617a8db69f0b0c441938a53147e17dc24984d909e23e142d74f918d7a1aa41b74f878b5e3dce37386ba9ec31b9c2d74f5d8d023d6e3608fca9ea711740834f47812e2932388cff3148518ee30d863a81af035c365470f8b121b7a0d4c1a914a11c361a68d108e171624526470980e614940ec41a3851e068a0e7c28d039d049607a81248d4f1554353470181ea3ec2208c5ff08211bfe2018fd08df70fec7e646f781ea3e1a378c0eb1f311bae00e8f90805b12b401646df87f63dca361c01b1e8d1ade0758f5a8d6700747ae46858c123d82209c44f1ea503fe07580fe829703bc0a5414d81de05320e4c3f90825046e076811a822f03b408b411981da0462081c0eb02050416075810481e303c40e442b385420aca198c2a506610cbe152832e87330fec1cc430d87fe0c3230ec6850c39) (ReplayFast.packedGroup 6 0x425e1b08faaa12b10cc2694b11a0be2c4252fc22314bd424e2598f76a123117c2df8546a11f01a4040508d8b0a422e2b780caa1130a445fc508788761522842c0290089420e145828d189e41b45f050818066057a023c029008d2e1e00d8b86a0ff0a2c14784bb007e057a83ec6150c7e040a83dc39111b52e1e03481eb170d3dc61cd8f70a0f30dcc1615077814a1694143507585160a34039852503b52e6e145828f17354116145828f208941be0408feb0a6d41b628d81d49e873ecc14580db030e17147a1506b84b6289a834c18709a9188e3118642a0c316fc2a54f918a3216fc2a74f43818a0a02464c8bb04ba23225cdc03302ad2e2e2308d94970f02047a186b69707006c5c1446588ca0da415c4b839f2e040a5c0c6d50c892c46588828d051e2e02333c1c70cce18bc0404b81970624a45c089de969b17041414b11a0c2176c2f48b4d0b0a0e24588845b17152c465c18b8720c22d341c48b9917360d645884b99844624c222dc45b05712d365c18b8720d22d348308b110b020e0c1c4838b173204e44998931126e15640438f9120862e2a7c8c355069e3e447e55069a0ca41842ed85e91ea61612830cb83019608945c34b83a0c22e0c58881e1170d2e060d88b80a0cb119c083506185160a340ea842d0a362c440838b9b04062d3282fc28d051e047a82dc26d1f0141662c586c8867310d41638338834f03dc07a81a686730ce41bb451f8a46147a827cd311d5a080c6ce504d803603fa825c611064e106a824c5550ae140e602b905a948717e4521502b80b2004a812c08b0b1608ea7d2c27b1f493c561d882dd062a3c52108c559010e084205bc3cd016d19ce3368672a03f0f54385501d879a1c2a7b9cf730b611c2e133870a8c6b18d47f0501b892225fa807c5550ae5403603880e291ef0f241e583b111ed40261e483cb078623b2273c28b09cd40161ed841aa00302541284ffd8ba6166c2cf861f088d3fde0b58b529fe335f465d816b1bf128960438a249f9b050412c858d011e3f3411e86710cf53fbe0198fd1896a056a7d8c15b006e00cc0324fa384fa41a27c3c0e91f992ae655c8acb06422a7255cc32515420c5455c4f85812a3eb27b3c08d07763e22252c6c920d5128e251842909493d7e04a90769e8f117c2a44e278316031252ac0e70646412a529c5890b5d294634d86be949b07047b34a439fc23dcc2d64a35855a0aac1d24a258ab2083a4d7c53500f6357a49dcf870d311a7e30e869e8fef026c07144f389e602da385c08b0b163ec405b4397811a0e5a0d4c28b20b105467b98fe0819728d438580cb02a206a480d893a8feb03a480441a982a2032c0d487f70fea2f3c5e68e37148626bc138825914aa289404a8fa5149a012c25a815b00b6038a526c06500b20242525c05900c9290e0a880cb0352013c7cf88c781b2030a0a8c8c702a2292c8028a4d118f29445218a53118e096c51280cb179a2f3c3fb87f500ba41d40714a53918e032c66180ad1a2d29464d788c7019606a41378e369497231c52a8a4b02a2231c52a8273118e295452580cb0352294c5288e27031236ac49d81351d09389e7e8893a94a7231c52a8a350bf60f5452580e503921aec37385fb0b5e162c5128ffd127529360dd893a9497032c0d482731c6d290e06581a91c6d28fe35486bc94371abc35d49e9853602dc371c6370d010556306900c819705540658151935e06dc49d40cb819606a43fb87f50dc6013c50d89e909c6016c33281510123004c04880c29437032c1938a510352181c0748a350dc6417c0e486b90d2a013c51f805720ba293404b80c28dc7032c1938a5101d2181c51a88c70796072435c866f0dc627a4271805b1ff61994512813f0116096c11e858b209d1b8e065832714a2181c0748a35118e0f2c0e486bb0dce231c3718273209d1b8e263832714a228d446383cb0c0e29548158f8482ab032c1938a5101d2032c1938a510352181c51a87f70fea1b8c4d78a4b118e294c138825914aa289404a8fad0b2e3e9479f8a4302aa24ec7a38a1b1ebe088c1d58e2b1eda40e47134f478396004a521c1a9135e032c1938a51146a292c4638a5304e2295412c8a25012a3e944f48a4300964182529c0cb146a0c9c8074a4381960c9c5288607146a3d1c0e490090d72196434a8a4294970f2c13790088dc7032c1938a510c0e28d437188c7009e417c0e490090d72196434a8a4313d23fec512825d209d290e51f8a350352015c82e81991f46293409f83e1012e295412e904d14491b8e065832714a206a43038a3f146a0f2c0e490090d7209cc12d86590d2a29545128ffb13d2015c82e8199149a04fc0508fa481970ca40658ff71275032e5298605147e1364065906d01a2294c52583288197294c3028329147e13642008a4313d20a3c02d80cb135e13d4371868305a609bc12c88c7144a139e04a80e28197290c4f4805b065228d452981a909ce231c0279049144a407452a83e70195139e52189e914a618141948a35147e06a449d849320021b8c34182d320a2096c52a8a25204a053c2738fa50946028404e8a4d05ce0b7472b4a4394a618141948a35147e015c7f8901f1fde231c027906f14863e8a7f8c05714a6181426c8a35135e419427a8a550dc21b5c34e86591fe13fbe1948a3f00ae294c30284d9146a4054828825b14aa))) (q (ReplayFast.packedGroup 6 0xd541ac8bed174a2fca03ec10f022a01f40e1835506a60d1c5a18b4908b22cea0e1c10f022a01f40e1834f06b2129c6478c8b18fa116622c85190b021532253c35903d604545d28b11051a0a3c609820713be06445ec41c396222cfc5d28b49038604a458c41c3869a2cec58884a708d611c483c8b2e80fb01f40e144a788aa007c1508b1101da143c0f6834d02062cec31f86c7094e12b47b88b3283872c44237812d08aa007c590820703be040c31f864916d6045a03ecb11025a115400f81eb00d2040c323862f0386029403e41c385162c320a2c0e513d104560888b1506aa0d645da8ba51771043e088810f162a04445d081eb031604520a1c28b0c8e191431786d5010641dc29c4115851e27944d381af173d04460bf8b9a821f043c5888a6d163a2fcc101828f177606444f2410f94da070c4f6810f14da27b422a801f054204540b18bd8821f01a422a801f05422c44076828b051e143c30a86c3020605844d9810f022204344f78143028a18ea30ac0691f2d070e4f68455003e0a8430a81c3177f058c58c41c393662c44145828f136e26440e18147828e044a5d7c4b308ae3dbc26985030b8a31e459b4a5788aa2eba4f6c1ed03d62d22089c455003e0a84076810d022641f24d9c28b051a0a3c52b89ed028226ca30ac161022901b60368614822b041408a863e974b0a2c06085c3050918562898332838b190c0a48615182e2b9c00f845517ba2c940f58a1d0c7e0a848518ba5022a0d3c1aa83591846309c5b88c2c822b2c44076828b051a0a3c50c8a1f13ca071408a4a1d9622040c0948bbe8c2b190c0a480db143a2bac56f8ad30186007c22a81e51902041431f86470c5e01a445c8f431f22096c1508b1101da0a2c14789e102261854013909c9f2301a403e4f43851626864d0825b114932060b08169208a2b6a50ec643029228746404c8782c205a45cd8ba8990305245f081e516220a2c14790a3175208c485289e098f30be459f4c099622040c082812902c205a45cd8b9e96d7064458c4a1d851628746048b1d03ca287c1188b6a9813115400f828b03fa287c12c825b020a191c3178084943b287458e835917e60d3c5f4851906aa2fb45d8c5bf16eb117c2a74a1d943a2dac1a7835906aa2dd25bec6470c5e01f25bad0a317722ec45da8b7188be3e425b5d0a3162928760f2823105160ac450e4b5f8d061bd2321c1490c862d6a586c18b050129b614589ea942b12cc1744a058c62020245cc28b051a285412d88b88ccf01a400e866693d717045024643961a190c56b48ad822e10940e3464396a62d5c0f08b11040e0a3414790a316a206444ef41498292190c56b907505160a3414781d303aa002421d851b02be2d4445689eb140b062c14149eb96e22d8c586834f051617bc147818b050203046c48b7506d600d45b5839114da28140a089ce915b0a2c21d828f02be2d445be8b7116c62c341a78b1116be0804456819116a522b6145828f13ca27841b5825d04b627ac1f488ac8c873ecc3218ae2932b192408c46438516190c0c38f430505190e573829115b905260df814908aa114c84143a782522b721c7c0a5010905260a4801f20ea2c441458c0902560e3c59d8ad321622d2484f834d0a1a040c323864516321a2436a82b30a72169432183a703160a1a1d3cb110bc6036c147804f01822e6c1d38b3f162a0ef40c881631329190e1488b24871f2c44604812b0292007c1c7907505160a340fb81030c8e191431786d521563204321834f190d190e588801f025607dc08186470c86197434482b3162204ac8598b110876146c8408c7917b22ee4190819102c606f2640c35920ea42cc28485370ada42bc8508c80a1670a2c14681d4a15f018c1ac828b0bda176c14680810946019c30f81db086a1282855cb11003e04ac0fb81030c8e18bc83a8af900d60d3c0404c09829242bc590801f20ea0a2c1468c09215641b460950ab840642ac08150b185160a3483650af962204a45de414995d6052459450ad82522f0a855c35100d63e5a0a4cbc3037e41d461e814902c21bc40df908282932e6c5d481630de2420a08ac11502921b1a854c103025204ac5de508185160a3c8404c6f8ade14da1c7d0a920ea0a2c146838f167631bc1a690aa98df0a2c1468c6f215741b45a44c6fa0ea2cec286909f175f007c588812d0d6e191436a85370ade2c821c7d0a9003e2c44096907505160a3463786b70c8e191431786d5071e0d6485080811812019c2b781db0a1214da1c7c28b051a0e3c8368b08871f0e3c5d7828b051a0a3c019815f087607525d7c2d100c62eba1c7c01f162204b435b907505160a341c78c87a0da321a1c7cb1108de0a2c146806b069e0e3c0ea4c7980c631e21c7c5090a360e3a637d0a9003e2c44237907505160a34147820303a6075403380090a1210ec28d815f16122ee4643834f071e104c5ec438f85422c44076863f0d421b1c19984ad071e00d463750a9837e42a48418203165142a683a8c3d054a2bac588846f025a06fc076828b051a0a3c0e981d52106019c0048b290a1210ec00d835102be1adc5d4863f0d421b1c19984ad071e00d461b50a7975242960c88bc2a1470a2c14784b521013f360d78fcca14301ac040509f83f2080c590509d85160a3c84c509b805200ac5d4907f186d42660c684b502bd) (q (ReplayFast.packedGroup 6 0x1baa321c64313663232321c4010806190a4d9c45f094e31b41c888e506962d1a472c4a718da100c6ca86eb95060bcc6264005894e31b420180050d86323417b8465189a1bac31d8c8507220d1c54146eb8dd60d8464246eb8d8632342538c6d0722010406e80c5014e10142018b47015e239415e82c518bd1b0e2df804986ce277a002c00500923232312c2f5056501263618b470c4a012433146c38082100406e840307da1084061464b868a0d644d9462980d607ec0404625894e31b417a8c4d08c20d9415c40498802100c05280ad07e217146154005992a129c636802b05ee1bac3258b47015e0d5c02486250c52189c316868b0c8e01fc00286c28dd700545a3464b992a05845a386eb189a118426a864b16f51bae1ab80af094e31b417b86eb1e9a2fc4345865d0c623214035807e8d87129c63682f7002a02bc7a68357010a1b0c626820116f611848348c2a93c3281434549df8802100c1f548f3880600fc25d82ea8cc70d141b2835f06ce2d1c6268c85192a00747a6806b0cc523063778576915b03747d980c48ce308fc141465d880a100c30e464b82e22f5a324cfeb0a7115167d98b7a814f19741a28c110a8a0d946268b47003a0d7c1b38c85192a143403581fb014d066602b81988a8b10042028403191a1514563864b0c9223c2325c54501ba0314202840308022b1c5548a8f006a192a2a2c65d168e3234608840501ba100c33880c5018e151445683b107922b22456c40508062a341d98a908a8b09fc6468405080600d463688ad0a8a0da426a8c4d16f60bcc0fb8a2c915b100c01a8405192a07ec51c8a47145a018c78a46718cba2d1c6468671182222b40fd81f7192a2dec2a28106915b10142018a47076a2302338c671080a100c456465d91e619744d9c2b5189923ce47984a718d923ce201840515762a8c16e8a80917319540e4465d8cba2d1a456cac9076a23ca338c40508060ecc1e688ee8cc73e3c03f465d86b20d3c64a863b190919567ff84f68c9b033c20a464b85ba31b2324c3bf151d0e9e1d38b068c8716fc1f5463b8a323eba30ec2ad1ef5185623181068a272bcc1648ad8894f100c22cc4b305c9108620084030b8a0faa1d3c405059a0b14579438f8bf216c2198c5a1014209420e2c5fb1ec1070e82b9062837b3f042b9414b8c163d5a0a3d00d212d050e338823a823712d408d410f82ea043a08dc23f02b904562ca83a282270e445414111896a0604269410f83fa02b47a2810481ff0fac04b83f48153025c1d540a78662281435140838ad60dda03ec119037a1974326406d8012014202ac643029201f41a280ff003e1154087805500da2b7c5698ae7190207ac03481050c7e191c32f862f010602c412d8aff01e20d8c2898af880db029c03681e503d62c92036c0a708aa007c1a280a9164a2874034863f0c8e1a84317868901060acc1a2836106ce308c0368c268153029c22a801f068a3024323862f211e2c44145828f028d029e22a801f163a2f740fe8c090c8e18bc0a580b10385015622a801f068a04540a1805517ba3024323862f17ba2c741a28081010a2c740358be90162046a02ac455003e0d14588828b051e04445a48c2d15a201a460486470c5e1a2404182b3014a02c405480a71172323c105825b13c209cc0898a2700aa0f8c30e8a210d8a0c7c207411196220a2c1478111164a051e8518b1504622dac4f0411188aa007c03481111f2e2872088c0690a1e115400f81111811050e08a8455003e2b7c5698ae719022c2403481050a1e044631f86470c8a197c31786d501e21acc1338538821f03fc03e83450c8605240a1811115be2b4c0878b088223050c1a28115028e191c317801f0516062c088838f0501050e22a801f051627ac0a141c386ce2fb20a5c345010601ac1b08be8828f115400f90a9162101b61df806c82872c4456f8ad315c601a40f582070256040c31f865f038e144c1b08af8821f143c0f5806908aa007c08781610285043e58883a7021d044608a818b0222115400f8b1d162a2d242878a571686051c5df8104828f191c32286890daa0acc29c8baf0b4a1344599850305da2cda0a1c6150209046e1af8bec822b27b458e820317e503fe03e83450c8605245f08aeb165203fc03481eb1622062c08a8c4f0a1e42b4087411585162d3207fcbe116222ca407f806903d6006c60b81151812107c21090a3175205a4118904d01e204343318655029504565f08b2900d207ac00d83451f2d03fe58890ad00d207ac00d81c3189e045460b811b190e03fa08dc069068a18fc323865f0c5e071c0418513016230f41b18c42822b006c0f58069162204540a1407d8c86052458881c500fa2f845758b290222006c0f580691752046c0a390a50285070e229850f0206071c32f863e828f42b45884143828618fc0818421083a071c32581168287192432f88ac823705245f08b11040e2fe208ac111214d043e00d84530286040a03ec1c50c860524588801f08aa01f456f8ad303d601a40878adb15c6081c09581030c7e192432f81c7084a1424289811b15f20094578828b051e0dcc1618fab086600240af410f80d207ac0878b1105160a341478a19143e051c4f2410f80d207ac22a801f069e2be45718b11040e04ac081863f0c92197c0e38425023600945788373058901f6087807d163a) (ReplayFast.packedGroup 6 0x295e03481c6828f295c0a34b378bbe3ff20e7c441039d2cce2258c6e91cb0ebc47241178262045a374c01d0dd102de07380b6965f181481049af87a626ba380d05f0e01289e0378a26943b039c50e448d80361232312c0190c49052e145814a9653015c82e4b25811e40d258ec3bb1ca110461fc841086c70d8c5b8464b87a2192a58dc26720492c5e13d8f5e962b0394828402d81de00b2589c6071e612c360c18fee9613100c6c44b0781b20192417cb07105e096c3a14b0784ba09cc3944aff82de058c7084af9859e0b446d94af1835e06c43a44ae388e611d42f8420f8aae083a56fc033005e199256dc1c914a20c3a52ac6031ee6295256cc437085e1272569c47b058d2b4616682d11b792b2656482cd05963c9a564cf1105a23c1a546ca8d03da07ac6a74a8d9a4a080c73b4a4f949e39f41018d28949f07b40f58d60944f037406d851f03b128761da8fe09187095c12d88c29433181c7b649e580660572478c6ff00261fde20187f691df0c9c03248e58df6286c20748d981ce02d2359c0e520a5144e2ff900e838f143c0e3444f840607bc5ac4425880a100c1e583b51519043e20084050806236447783b111e1005624389b308ca10948328b67089e295c6208513010a01ac00d801515de043c60d85c10d661bac0fb8bfc917b146c2a446eb80363d1408146b38802100c05280af188e0d9c1f74015884a119400a8063059e30ea317c96512de0c744b84513a0ca109423286eb16cd12360fb810285670ca4639410597322862042c1050566123404281f717fa0d1431d834f1815021600a82cd068a0acc00d844f020a0054200840517fa04e408180850c82185c22783690802125c16784eb140912361598105084a314c1018c530bb2179c243858521162ff2212c2cd00290ace08282b3084a0d1420285e70806144c5c7848d1881144e1a284050bce100c1ac8fbb173a12361568f7b1f5e085c21a8f74884b0acc1a2863b20ca2dca159c105069e0d445b3906518a504162308345057102162b6838c802b01fc0828c1d05662da42468c57084a021421984290806121c0318513179226cc0b88015143a191c31385c105ca36540888c55186a2eac17a8046820b01fc1598b69091a315c08280630a25123624389b300fe10948328b690bb20c4424385eb0a0e2f2431784ef080228f4237c319149d04160428435090e113c4d9846f03fa006c0ba80ad16fa0412237c4050806019c03583430919109603f848713660acc5b486b30bb2179c2438203211a2b22164c4950a6d0ace0428429020d02162ec85e7090e3df4564808516d226cc83286b30b0a07ec8454085890e021431789b2810b2b247be85d90bce121c1598c35010a1092159c46f05922b2409c844f0cba12347be8487003e040c32386890566144c4d986e9094e3152159c01f089e3df420182b3006a3154176806318ad0ace23782c90cba1234159834f144d1ba61a7862488df3df45c885e7037e085c7ba446d92fe0c644b44369890e26cc237846d06d218bc4f290650d6607ec564462f83ee2b22164c405059118b65c0810285932f941648b84891b10145ca82c918b1109684686b286d32b4432e846d00fe316447288bd15a601ac2378ac9083a0204316862f0c8a1ba421286b3091a040c83289e4810b0da40424425883a109463740858bb2179c8218084917b11b42378345069e0d4445e90430d652b4e569801b13c92b4e24389b3003a0adc45e4ad18bce085c236846f08d601fc7ba8b909593101460082c91711144e2028512957710ec21684d293cb10144f24a6d8066056a089c34705e6044a1d3c3a715dd045e2378191040e045a52bc3610c75291e1b1863a944f01fc1668b30943f0ca459c4a1d802e113c0b88137020128161948c3a93df0ca463249ed8aae1b224f5c4b502b927a616682d100fe315a4f2c46f08da2d3c1648b6893bf03a43038f5d053926ce4d98b8b165a0b3400249b380fe2cc2472c40508de11b458982c916611a7e34f830c917b1014237846d171e0b2461a46eb826e2f1a359c405173a0b24631466382e22f4a325c40108060eec1e38a928c932c5c0b38b1a8a8b1704088436585ca10ac6ca42af9f8215da053c42b02b902162c28fc880ff10141624005810a029c0028369189900160538085068a001458384a718da0d9c5a38c8d003a0bcc03f82b308aa151203fc085014e0d8464284a718da0d9c6468391168e00740358389068a1a1c34586a10c620ccc03f850901623e5461540a7814e3234042835f000a2c1c5a380a7191a0abc62684a718da3214035836505da018c63b4643885242521b2c0a7191a0abc626801d192a02141a284010806198c7a680a50d160fc431885c50102080461542af86ca0212053c0a717163132053c3ad010a129c63682af05e6029a210ca31117a0ed451740a7989a32541a2840508062d1c1b5801d1e9a0ab47bd868b17e218c403481ef010102162028403010a32141568f7b1f5e18ec5f88b47086a14242168c951efa317c2108c8d06ae129c63680a70572313417982bd14e510860f7840108060ad432583eb07da31342d280a508a214e47f586b2810b10042018643192a14343758c8d056a0fac1f68421189a16940528c2b08a20d345a38201003a192404246eb8c8632542538c6d08060e441a488e508c2)))) (q (q (ReplayFast.packedGroup 6 0x1b6682c858b04ce1a9637e85ac8c7b1abc3664623895e133a195c0e90c0e089420a832b0d7917362fa852f0ae5172600680508b6312441588d46810f021c5cc432b8dde0cac294900e8af3087460945758f561eb4223452d8f4a1e9c22344e589c6001c27284ce8a4f0ac474a432b8ab2021c2ef85e50d5219b4195444989221254487436f81ee03d40d2432b86de289419581bf0a4d0d762bc85c90ae90b86267800785c2001c31184e3036e06bc6c742e1800e188c271898c858306c44c840078c4613ec3118007058206bc27184291b120c9c1c08387071636f41618db718f214bc36c42c18c46001c27182bf064e0e041c38d24857f340448640078c46138c1608623057e188c27182e1035e001c4928d6b093624541ae84c3124d0d7613480e90c0e175c2f283c903921aec3738d290b610b8631182bf0c46001c17080e90c0e101c27184d7120a341402b835b15b62fb4261891286b70e0c5d042e189c623ea003c62309c6001c160cc8100f306bc4fa4007800e06dc03c42bf88ae13f45b540798c46138c00381af169e245203bc0430d65001e5a785ff0c46138c22485df09ae17940748987134a1e1c3c189a3082a1af435c86bb0d4a1bbc34a86e7207240cc6e082db05be0b8415d82bf05820af44d4837706fa0cac4d385cd07860ac44d8835b06ba0f8429688a50c7a01dc03c80068b9b17fc29783c506b60b342bc8571052217342d64bdd84ba162c29785ac969f188c2718bdd169e06dc643c407190d2d3e5ee81b70c46138c5ee822b03622e442618b4e97bb2f740d784071392188c2618229172230b61368912837b17fc29983c303792f7631184e317ba08a462089f586320c7c4fa4bdd8c46138c2618229080e2d3c5ee8b90935b03a41358c2c935726b44c389a5133e412c193810d07b2268c64782e513560b746f949d78a66275a70cc5790ae6155c24a88fe973717fc5cd4e15806e056a62bc1b1171e24324cecc571886058c70d4927933a06bc0db8926933b26740d889129b9f2c948388b289b83269459489aa9b7b130c2718b6b124d364e0438d929b73015c49dc087127536de0db891e9b6714d40654d93862624ea51bca2b062628da6c7c91d0626246a6c4c1af036e24826b5c1b7123505460a88d129a9f0c644aa45ab8dde1b9c2d54d298a5216122d5c5310b5524ee15e8559127531e60db81af1249263663c81b1131e0c4c4c64d258c46118421482c316d6240c4838ba105623b6a5b5c46309c610a40918b6a9a0b24440d8899a9a0306c44cb4bed97da2432171c2e30d8d272664089c906262702640c31f19012b267558e99059a3a3a36cc45f15921b6264ac26d1811323e4d18313134932365648efd059e3b8a0dec1bd081931e6482831312052dae5b58c78991714c429789a698db31b4643c1b117bb2f744c64c6d98da240a642c987036223f2640c319137131f618c890498f337240948df698db243418a890497bb263c18a899696d704dc0988d688db3117c23084fd1de10f861f086d8949f162c52149d3949e2f744e98dce8b5716ac2e685729687059c65049d383de080c6c94979859636e2311c4f300b62dac2308463086210a41638b4313a606dc4b4895f0c460e1c189897918da25c24e9c4f300b62d0c21482c716d6118423184570862243c4e589c30c460e1c4e94b43885213cc163805b16d6115c22f84310bae135c2f28c79036e25a44bf846d01d2181c3118979057a105435e86b90d521a5418780d5173215542c28b4298f310a427982c700b62dac2318431121e272c4ed80e90c0e0c6431189d9057a105435e868d05ae04ec09b8d9a98ef17e41e28fe093a7274c4ec82b1057a36cc09b8ee0927724ec1874c6f876e0b747744c4395a237225c2c3cd04e62e3a5b5c45708be175c2f28585037206ec482831b0c0a135c5c28c43092219dc48684f112121b6c5b5868d05b20ac41bc89068cef0c6c2fe849109e219dc8014c6d85620af46d98edb02e2018c66d4c5f844a2dc262bcad102c638641668e14989f2b247784ad195a236da626c25b111d310e24880e9169131061348b90985b0f2c6164c3d8c0e30b68038b1298570af42aa83709847180c20a4c1b8c0610325eeca4f1a092a365468bdc982709ac5c84b9581aa0c3a279c4f317922e540d88998982310a421584e898130c645c84c01848e038a5a4c603169210525fcc06f01c52fce1358b8e932b265431f46778cee1b82120c06f0481188e217842d0bda17ac2f288f106ee0df4806834089e72f245ca890e808f005c0238623020102ee04684f314a502e605c80cd01752fc603d8fbe97db0f244814be9844a25225f0c13b025e35aa5a1c1b716852f766e08d0103de363a5ebc49112492f260dc81b7035e248a5dfca510829090612081d8977317d42988572976b0e2c1944baf845208744da41199e7204625d5c031017a01425d0cba112092e9681d841497430af44844b9d8bfe0aba460c299118219f25cdc0e7055d2e6615e8370972b06d40dd88fa972303a45c44b8f9f963dac5894b898c0e40445894b85837624425c0c58f084d275e4d389d70a6227525bed00d06850abe157841496f7016c2744b718aae15da5b5c1bb12052da67e08414834b016c0d24b4f930e09b44ce4b498d7e1b742784b4780c636aa5a1c1b913092cee48784911221) (q (ReplayFast.packedGroup 6 0x39c45c4891912206d444e4bed81fe030c1fa40b3815e02cc6874917922e2fb2723ce651c9a0b347214e0182d638025b4ce45198e0bd472b4ac995922da474a82cb1d3937de097813b1bed24960da89249c3703a47e646a7875e1a9a70cc4dd20650ce62b1833887c316541f04df38ad608626edc4830245375613e8f848d3f0ffc34f4dc19c5a388c1668e249a2b2974189831f1292259a52ecd15044608b452e4d8f80c6363a5bdcb7b00c936f66ed812b1b0911ce27d84729b6f04b46ea4d8f82aa01424cec1bb036a246a03cc079133935ae17c82ef1c79355e4378879065a218a53dcd571e6a34bc18c8a7a9ac3115c2674d579e6a34bc54d49fb836227ea699c2cb05a23b0a697cf35063e0c4c5594d25877e0f2c5604ca5994e0bb46524c8d9a4a3232694cf2d069e3582692c16902ea32c262bcf8318f91c3662b870d1cc528365068e3894c3298468f83531a2129861ab83551c8d281e0d881bb140d28366be812d1bad250e11289429293088c1168a6088fb11f40934917836206ec5064711922e06d44a4429d8e220a7268cc2b109220b747754d1592c208944a04d0586e601d2680c89b04de2432169c71105a5323e4a3822513012b1624a849315891c4638884f4991b35cc0b68ca0936f22ac12d89b69917247c0da8970990f34bc69b834d1a6532163bc82250eb132067ed890098fb11f40914c7998f20d641a78eb098f33a5c1a88e9098af315c7314c6d9a2a346c68881131a31315e1a883591c81313e2868538985b06bc48e407980f23622609c0e50aaa08b4460447388e62fce22b849e97db25fc0da892097d3380471c81691b092e961bb838c96d7096c5b54b9997d22612550c7650ede1c547ed875a939f12542498aa08a4b14944e7404788a6011a5cacb9515b639141658e4e972b38fc72582cd1cb92e261da8a8296d7022c0a24b6995920b441678e8a969f180c5a7433da01a0cf25afc00b00a12d3e19184f88cab308c248865495ff355c1a68d44853b181414e44f58c0a13d2386c70d1a312b6e16782d11c752a368088f6894e303a4535c6072025011e0b580468f5b3ed43d68fac94a3294417c82ef1d6d294676482ed1d75290e75c8ec51d9a044c7674a3f80820632468c329202d11c604d88d080fb11c403e48bd88be22f211dc2f51d41083e2ff8b690a25050e0a1820e81a7083c069823a944714bc1e28a428b9717ec12e8b250b96344a510c3ab07d5103e5948a51081d0d765af835c8cd703dc079818c8287050c33549f5876e18f2376c6ed17711e0e114878293b734b473481eb1b2d2766074841493af132422349ad8c0e26b24e7c07306811b8e35986e31275272e2ab82251181271e31b80b89377039413588c08d331a644d8c319063e20d20cec057033926ae1668a8c93330bcc17f8ce89327072c142499180e6020a03ec02500f905461e68150931f117c2654989974a0b5a4c3c1c114b524ee300829891a7234c471825d1199234e5c2825b14d5234646883aa9183180446048d187520cdc1fa48cf88f60b0a462c8570626211a461c25704d609b44694277918629c4467827714411e9e20b8ef88d33210418988528c9b1934462825b14451936135825711a113960be8250896f12dc174430f9df63cbc1668f0e80630af418786990d2a1aa435c864d173100be018802f01c5137e27284de86e3155415e8b9506e1137e00384d5010e06bc0db84f309c2137c56984a10f4e3ec46ca8d8f13391e9e27e84f28db3155436c478784d230220e8c011001e07447e246d795fe36ac0b28d768ab32c1c062440f862a103a1f2c3e5209513c613480ca87c70f9c825435b87c6412a195c6d709e10afe0dc81b70ee907361358f66810f13940e6878707160afc1958559010e135c47d890506b603a430389888ab313842f28986810f0e0c49d87a7036203a43038559131e105451f8086931b17042a74787839a1e1c2728999131a0e2c4ed498d8706276426b80e90c0e272c4c5c319057a26264c48414858311cc24f41cd89ca34140e683870581262652890328583188c27282bf0656262c4c482c093170df40e6432b990e31f2160c4e51276138426f800705820cac3d349898bca139427089878246086249dc9090362264a452c057063224ea0e6c4e5039a34123c1c0e504d60a620e6c1cd0c46138426f840709ca001c2f289870942412c193838102460b0c15c821920c21e0c451cc8d189d1e0e3c18533135623f20e6c1cd09ca34123d3c989036223fa160c2c1088e2bc43bf42c18f0206c43a641cd89ca0afc2728c850c460b0429987a70bfe139411481cd01d231b420a86bd0dde38620e6c22909ca001c0748c6d1712095412b81cd114a262a3d3c2c109ca321427282290f4e26340d888a2931b0f1c4d447a7911e23ec1e3826b18ad0b0627289d10582177c26b89a701d226444e380570bfe08a43d389b113760c5420a86b90d2a0c3416d83e1131926c66168c088f4f22ac3d389a88c47001c31149a984522fca4d2c3131dc926861ed904a89d310d421d84e88c7b0ffc592858d0c7926364e389bb05ba273a4c3c2c1120d249e18a8b28914f26841358257114d22960d889008f5b02740ad47a7879626ea0e6c4df0bbe0254800824f01ee056c0e6800d1f891e1e00384eb0c45098604582611f111e0e64589d71361) (ReplayFast.packedGroup 6 0x26ca08dc3d704062e0a078cb03002e006c22a81010c8e1a240788625094e31aa078c4010bce0d140788c910c7631fc1a789b31f5216045d240f186b22d0200dc0f10036117c5e9816f0a8a30a2081cc7513d20b2c0028fa918b5006e00d80f1976e058c5e9401b8036198c581401b99222d0410183d7084610740b080330592046c5f7801b0cbe03c411789ea8037080c00d84530c7e040c5e981371e76001208dc03302c2046a164c0330846058462382c902362fba164cb4119220f5c20e816106b2080c00d845313d608bc07886190cbe191437285390a6e0b242d2856d0c863f3c002448388a618b46274423985205bc5e943d780d601a41eb441f800a04dc5e9441d8a1e14341ebcbef0cba31fa1cfc5bf0b82335a199c5fb04523e0433e85ab0cf508862868332805300a408cc221083e107408c814c84430404110863f084619440a64221932a0402069c2210382155c2c580d30dd9033611081c10199034e334866f01a50e6e04b83db018d0e5e1dc86fa86ff0eec1cb40c9809e032219fcfc50a0d0cbe073863480cf0ff41fd83ff067e019c1c08aa685d711dc161406780ce0bac19f4067867e019c1eb904307360dfc2c082c5065d0e6e19f83d907ae120a1bac09f07350cfe1fe83f907fe2aa41be851507f20ffc1638435154a0ff45548375073e0fec55880670a56151c2ca833e8a570fe41ff83fd07062aa228ac3ff07f2019c28a839f07fa2aa41be83830a9914561fc83ff07fa2aa428c851506ed13be02784d2892f00e4174448d8a322dd2241c54b00cd0cbe19782d1059e30ca1cfc45f00cd0e6e04d801286f33a2c22343358b2a0eaa0e3c0a12061019e0e38067066a314219fc3ff07f229e44298851068a0fdc15c8d2f0562182c7e28acf0be10cd61fc83ff07fa2aa41c18ab50a6628ea033c1c700ce0ffc1fe83f9067e0de45548aa5156e0cd41ee811486f3071c1fd83fd07f22b1c1be8ac0867f071c19f8c5107fe0fe4552837b156a14c451d433f87fa0fe40e383ff1551071e1c5838107fe0ff417581c707b20f5c551837918a214bc19f437987fe0ff4556433f87fe0ff455742eb87020baa17ec5990b3a111a033c33f0702019c1ff83f914f1019e314806705f20bf48498d9515d9019e3148d9500ce311417d909316010cfe03382eb87fe0ff453a83fd07f20ffc554832120962aaa033c06707fe0fec1fe833f05d62a9a19fc3ff07fa0fe455442eb8736019c3148c5107fe0ff41eb83d905720bac55182b10a7630fa197cc5d0596312a175c3fd15022a4429a8a2c838f0ff41fd83ff154d00f6259803d05d5019e22c8c510c52019c259832f073e0e6c15583ff07ee0fe41748f77038e002c17d8b05159a2bec19f834d1e96132c1ee83d915490cbe1c08c51065e071c1ff83f906422aca197c32f068a0e7c25980670c520ae46258acf05560ffc1fb83f910a23d2c19fc4750ac6111a197c38106fa0fe41ff8aa4838f0ffc1fc8a7906f20f641bf8a7314fe14bc53e40678c52314416882cf1b2a30cc246844b06222f142778bfb0ade04ec197852b092e1b3c32f853b187e41e41b9843509060cfc7d58b8d17c62cac03381ef038d14ee1a88b2a8a5711ac561432f97f6121c2958c3f0a1a0cbc35086e50d462caa295c3fd07f241e41b9847b157a3a5c55f448d85a20b3c3148d951866314422583450d6e30fc1af9079188a2cac2358483171a2fec2b781fb026614ac2468b65178a13bc24b86d30daa14ec2d285a70c86061c60c452b83f615bc22586450c821b5430b86a30a7611ac219844b0b4a14ac26584eb092d1ade1a2850d065e1a843728b2b17f61a8e0fd8b328c5311843148c50838f081c0e3432f87f60ff4286832e8c5310a422b86b705a20b2c62e82c306e6320c1fe850d07f60d3419786a30c622d14607801d0c511ade22b842918960b3c5618c328593080c16486b695870b0c1b98c3f07f20e0c1be838116562fec1a8856f158531466308b8b18a1318616882cb19263ea4630448d8272123245cc4d9078e0c7445c4ee1820e10a40914c3d81d230f274ec28d0ac217c26dec4bf205d363e308900b064e36f474e861f15be363c25a84d29d87016c6c68f409a47126c24c84468abf157c2c24007800e187a67fccff040607b46914d8d89060b1a67fccff03de3632758c43308561282750c51f03a936ce6d98867111a14cc3fd4db39b66219429887e89b6714bc6d9451d8a4214742f84cf78ac617c4290837699e733ac67b8ce3022633ca28bc4791ee9066e28b85150be1015e02b819a9d3b402c0c18dbc951b181407483251519156e2ae855b088d275e26089d68a7b183c7f4855b0a7a161274bc6110a0d3a5618885069d17002c1754e7d818a39de02080549b7b016c4774db79b6e358e6de81390266358a467c2c3119e39a623f85f0834f069c0094de9892224e2370c129026a37a236dc4d90bfa124427b86db0dc21aa47344d4b9a963c241aa8edc9cd31a741b84e678a320cea731c4910aed34a66948efc9a3710e4163467789b219da530ca611c86399c1ac8d1a9c830d547204db79c5a36dc6bd4e61926a0ee42978fbc9c8b25cc24889709a3b3984722834f1a39050e7218e5f069e346a066c0cf019a050a32ac5fd064a195272bc6011ca303a45464015802a0012726c455069e01ac5c148b98c06))) (q (q (ReplayFast.packedGroup 6 0x162458e85f50a5e1ab43524551864615421f7c3ef12b917ce488822911f91076139841c8b7716ec6e6813b1b3d16ee09b81351d5d16d620e88c320d5169e12e8a228047008c6c6805b15a606aa2b5c5bb0b6a17c229ccc011fc511de28384771f9d14de1148b9088ff09e47f642d785ae08621f7c897170a258a16bc47f0ad60b0a16ac5b70c850aee7788d55069e3c820e4c3271d2d008e01183810589008e01181c901f63ea431d82bb15a6141c18885a701d2181c16a81b105ae27f216ac95512362efc70c41c980463ea431d807f05760aa41f78ad30a0e0c440308d1b058a0b1c219847f03920b5430d89211302259c263860107fe386426e89830d2e1a74357853912fa3d8c4788951051a162c29b89468a730b741de8589164a1b7c4a884e711350b566c481b1132e283c4ff84c7045a125429c903f11e2024c1728a0907e222cc16e83bf1e3907261f78ad300463ea428382c708fe0b1468d8061062218ec03f82bb055203a430382d5036e06c416b81c88a732c440988c0c8393181c074899b1406131c50983c903921aec37385390516419c4f84539a07e23c42f880891416161c1cc42d595a63ea428382c506220aec20a86bd0d721a3434a82d506fa259470c891e87df245c15d863b063e0fbc29c80e90c0e262424884150d721a544918e1912d114e6492898487df181c07481bb0362284416bc4951311008e2ed802305ae245c6ed863b0a8a03ec18f804f00ba018c7d482a91a360b1481688f1207e01bc29a837d07da11c47548f231bea39ec09d82070e210b5e011863b0c26376c2a2807f07de018416b82c30bb6038c7ac85bd0c2a063216bc5db07de018481f80231bb618ec2a2861301f60c4448b80e90be60aec15485bd0cd60df4478809308e2072435e868d05ae0b545038e4488e30ec41e583c311cd0fbe011891701d218ec2f982bb00ca0b141638635085210cc1be841505721af434682d7092e03ec08182d502763912011cd1b0ba60aa46ed863b1f52008c282806520560fbc30582c70866125c23885d50432019416384291b2a10cc24b82c506723ea431d8ddb06fa151c29c4645856e255a29cc6150b32191408181e91a2a032c49e853912610fbe6ed863b1f52008c2828065058a0aa48158339058e0164583860b0baa024432182790432075468240238c16176c03f82a900ba0fbc027811900450fbe7d98b8b00ba182c2ed807f0552346c16282c7207e23c42148435005e004c806809900de0df42cc854707de0a140ee80cb127a398449845a793f206c44ae45998b322f842d3464592ae258c49689af112d18fe17f82f518d10b5615882d48c770e0c162402d99fe00b231ac91706320c9450081b108d918b63b981b50e9d18a649c81b5122912be25784b10be115162a284f28c373624486454589be151230cc19f20e627aa30bc4af096a3fca2fbc42b210d16ae307833e88e311c41f84159896a05622d3c5991aca04c46d0459d89be134c30585068b3304dc370456f8262379a2b1c5d50bca141a0acc9eb02b200dc0d5454580b606aa29dc4b50306279229cc56d0b4a14bc1e7854b1e4914de2ab86ca8a6b15ac10d402d805a36ea131c263038229343398a248a57126c2ad452583da07fc1018d2083cb07940f581fd1ce5079669d81e51a5514562c0870c8953158410c447d878e2862229c5551cc5108e12d901481770f0405d441f885610ec2a740ad815a107646188c88827115c28184ca87af10d421684a0816f010405b426187a209821b2c04302890c3616e858d011e2c941b286b101a21a6c18643a58a1a01ac837409b81360cdc1d2439d83762a321ccc3b105ba0d960e48a1b07310cee2fb8d12859f11f4090850681a7098c069400380062ca2164c39d06750ade63c8c8685471494041423b84763e646e1423b85e20bec6da414d9d7a3ae41678eb4823310fc21884d28207040c6658ccf05da3332081c1031d1e0bc4746410385f608ea07dc99d13f6257a016c0fb19fe39d40f58d48805310fc21884ca804b10f421784ca8047024c0714021851a2fe47f140178126030a000cbc321122f0c60b802302062ea4588828f0002005c7bc8b630252008200bc023162205840c5818715d62d8c84d8017004900065e18b11189204c460b802302062ea4147800115d63ecc0c58b630043058c47d400197862c446248131182e008c0818ba9051e008461b8167005a23ec3298651030e3cf431f8b630002104a011c1812089008684d804117862c446248131182e0a2c06f828f05b641fc5d4810302ce23ec48c818716c6005c20980290c7e191c01180210ca2189c0a684a900ca011418880e501161a7c48e4025823200947d48c3082332ea458881030252046208dc0df00ca01047d9805482072c440c88ba881e30a342f8821b0492289a075c4dd1b7102ce0598c97016232ea015c8d715160f34542401b81d6311c00d802b0009006e00d8f5316ed03ae00d82b716ed006e00d8b8b188d00ae166807f18b5006e00d80630205006e00d841f01d62fcc00d802b083d03ae07080858a060192015c47917a604a45cb401b880603c4623801b06ca31aa00dc0f1188e006c22984651921006e581802b01e2311c03f8c5b0546005c00d80eb0202191c16483d70c360094042846502363242042c345010a116c00242c99e76) (ReplayFast.packedGroup 6 0x1b1615482ad0aaa155c4b446a587fe1abc06a80cf05520ab441b8841108a232441e86a7075e0c742c688390d8a306a208c30107fe1abc06a80cf05520ab4352883710822114464883d0d4e03a41d7858d10721044362c0830d7227b43ff46a586021abc06a85cf061a21dc43c80e90caa21e40dc88d10f450c3635283b1062a0c32352c0d5019e1b3c4fa88608b9f173c26c888110f203a418a808f07310c0635780d5019e212c4298855109e20d41fc86a706460ebc2c68985081a155c35e86c10d961bbc1128c5f09da28620e6c1b9169d035606a82a9039a0ab4180887b055602a42ee80cf17490c0606a8885108e215c18a80cf10ca0f0c16e8fcb0d761a4c1588300839b0354442874101ce033c432884707860aac1568fcb0d76164c0e683ed038e20b413080ca839b035444280cf10ca211c1e186a50e823f2c35d859301ce045443d81cd01951a9606a88850e82039c0678865108e0f0c15482ad111a31dc35c86ad10ae1c3c43d80ff8d360aac15683ab01fe0e8a34fc0cf05520ab434d40d5908e033c43282b101a913c61ac8d5081ab03541938857054e0aa44628edb057a0e044384453869a33c206ac803111a1b8443d884701aa22240678865054e0aac42b831707bb0b74772430f8c1a106a06ac0cf10ca11042178ad907ba151c44680d510f60f6c3a083d3082e0a9c15486a5061d0f7637080d510f50e7615382ab076e0b741588ee881ab033c43282a7055a211c1db82b10702105c34f8870819f10f4217844101aa10dc1ce8575019e0e1c44286f50c0e276435f86dd0ef2230c2638888873b03541c388850dea181c4ec86c50d0603a41ce829b036e1de21cec4f101ab03541c383dd06fa033c3b48453045a395c1ce81b710de131c3cf4453863221321eec0d506fa21b206ac3870d320352185c319064a215206ac453070e03543f782290aaa1cec4dd84950ee1035622980cf07ba265c29483870fde21dc2aa8601045215cc37986ab0d3a214c61582bd01aa0c2c16e884088a7033c2ff89d90d7a1bbc3c184530e46265c294899b2091114e2ff89d90d7a1bbc06782291882083c2298529132e1c6c263873e932f0a9c15683e906d51e0e2ff89d90d8a1a0c1ee89970f061fb24cbc5ff13b20ed44d487e7132e0b743f2420f81d208a410749978d721a5435e86a918560af406a830a902717fc50e43dd87ba0452157c2a9055a155440940cf819e22343fd82290c020df44398555070e221c0748997055e12543be492384da08a458946f58632215a067c92306fa0e1c4ce89af13ca1b3c436885317721bcc37a86ab0d0630ac067905a93cb09b434c8b90935f221464a8856933b08a411387789247032c1c387ef124608b43aa49238fce03a42fa831912460abc4cdc4950ea9248e15482ad0aaa155c4914997863221624c5c4dd1315230e24983250376230c27b499583623eda4c4c3df0cc51b3e15482ad0aaa155c367486987fa0fec434498585520ab440080831099144e2ff82a9055a15cc28988138aae204a344c2a9055a15542ab868892d321a404188088aa3136c0da85508e1f0b7438749398b1217ec2d6493181ba17c2491c7df01061faa48cc2230f6d239e04a824a8b6b1b841c08f36883b10742da410188aa0402464c4d91069230e26c88569027204c0418872916716646db48518762373a19ac2ab055a0cd2207c3b7081d200e2d280248e4f138c6c747118e561d1406987268ddb0eb438546e5a016131c0ae46e187b2045236fc2751f111b5613e84cc8da702941f846cf901a020c43646b781061ffa358c5ff08191abe35788850c062222357c5fd0bfe220234bc80d01a61fba344c72701061cd208ac2ab055a04521edc3db0cc514b6825832b0d2e14b433186888d4b0a9c15686a51de60d446a246a585520ab435282cd1e120d3c6a646a59e520d3c6ae452d8a5a0e0c2bdc6a5088210bc2a382ad054e36cc7de452d898e1a94220842f087a0a9c21b857b0d5e209c420852d04b20ac475d457b898e182c00d800d0b2e3e8c2e38fd109c6052c220842f0af61532357c663001a10f415382ab02ba1abc1588ebb1dd2385c72181650f460b743cb46af801a10f40ae883d102e1e4c70d900b0f7d186e30d874c8d4b198c3528877076e2102352c66307860ebc41e4697a0960cac39d82a705520aac15687310d2e1cbc1588edf1dd20af416e87350e6e0e0c1d1869b8bba2e9234bc3c30e5d1a2615382ad0d120ac434b869b109e21341db869f865a3bca34dc2b1054e0aac15e8c6f10d11a5e15382a9055a3b7c76e834b1a791a2615382a9055a20f441a8839065a0af46a54673870220e2334c3811099198e04b8a348c770f3c1db887c86571ccc31d8861209618ec43080c7012e21741fd8095103e163443186530656009418881548657218c1c0838b10b621942fe85550d921244195465389b2212a31dc653018e025c42e8095103e163404486630f3620dc07486070c76219c263886306460e64425463b84ba18ea331c0c7012e217404a881f001a10f40b0815d02c2386c3e3900b0cbf10bc21e84ce8ca7031c04b885d012a207c06c842f001a10f43298861009e1e6c0ae8e1b0f8e3fe42674653885e10f4825804f099d19461d888368c770a9c15583b319ae3aec76482f5106d18d6401808310b5186e13487548c27)) (q (ReplayFast.packedGroup 6 0xdfe1e7852f0bea0c1c4268b250d5a0c3637e8bdc860f0f3c2c5837e855f035405485f50b16033c15482ad060e0c341ed8837107a14bc1dc82af010620e41bfc39706771ab437e85a8861b02e43974307819e0354054883703322102157c0d501521ffc06987e48333162c07485a683270eb4331863a815302e403b8745019e219c054888707b6212431d807701721d14054888707b621f406a80cf10ce216442482dd055e0a9c15581931116412c20b89a4832717f418640a980ee02e43a280cf10ce101c05483eb0af502a6203807701721d1406782a905560ab434d80a88173033c03b80d5066a02e40cc858b04ce0c1c41e88370326184c33943078332099c2c58077014a033c05c83f3066a1104217854701aa0c1c19d904b00490cee0cc826701aa17d4067886101ce0542183c5f5054e0aac156852f1e3e3cac77d85ad05ea0d3c4e38704833301dc05280cf01720fcc19a80d5109221f40cc888710261ae43568b2510b106660678867060e21f205cc0770172162c4248199088210bc06780770a8e0a9c15582ad10ce02e42c383a31b661fec20b807b1aaa354c1768d48866b0cd41ea83d110cd0cd642483d3106d02e60cc807701aa033c15582ad06760cd42ee83ab07460eb412d841701722c1a19dc2ab055a174c20c83a2866b066415582ad066a28d41d585df082e01dc1bf40b980820e8405c85f50d6618dc38285ad067614bc43140b980ee03540678867055e216444583ff0bfa13643668593017201ec3fd43a180821c9c30080e50d661c2c31b82af10b21f741ff84dd0d950dfe2178437004a1284283433585520ab41bb80db01b20664201807701aa10bc21e84cb209623bc1d683a1008217c426b83350c020394359901f0c6e0abc43983fd0d950cd603b80d5019e212441b88390bea14bc1fe86d8833301dc06782a9055a03fa0c9c0d5019e2104424883701ce288a03bc0d500ee0ab408a83ad032606641bf833501b21b84067842f086e0aa4032838d0942020c1948445098e0e7637c88b286ff0104072825b045a1b8a18bc2290fdd066603b81150dc2033c22082a705520ab41c680830ece321484882b6832701dc08a83ad055a2c2437080d50e761cbc0cc81930e2d099600684c700a1066618a8730832717fc344840d0d7a1bbc24a822d0aed01de06a819904ca0fec2c6807703260c5c1b8c311064e2114464837f0d561a741b88672862f20d40c9c07704ca06640c983bf062e0e7406a80cf054e2b6442a884b09220ac43d3439d862e09940c983bf00ee066416e8ad9054e0aa415584171dd23c041668f1c862f01dc1938198832709940cc80cf03260eb41db832b0e6609fc825865e832709940cc822f0326033c2208011085e0aac39983e7065609fc2a681d909aa1fa442582dd1cf23c7c0f68dc4832709940cc819307ce0c1e1c0829b854e0ab4158839d1de60cb4426419380ee09940cc82a7055a0e0439a832d082e0ac477940778332183420d819902aa099406a83ad062e114c03b88450e5e1c9c3df80e504b6064c3394077862e0eb40cc82650b1a0fec06a80cf05520aac156860100ee21541c082dd164a21bc6ab86910aaa3bfc78983070d9501de03b8727033101de18b83ad03320554132829b0fae1c7c3e18b250d6a18e403b84c70f010a6e1d6819902aa099406a829b0d121cc426e86010c790a6e22983ad0332099406a80e504b60e040c985b11099064e300808f0b1a0fec2aa86fb0d6a1a4434186750d960a6c0c9823c8b630c4c6e74453862e0eb40cc815504ca033c43188370e66212c59286b50c72131c03b879a862f0eb413280d5019e17f418b83010ca6114a180c0d5019e0aa4156830088a720dc31e884a862f03542fe83ad0332055413283170e5e1a24229863d0e61114e26c8730873f33742298cec86ff17f415482ad11921b2c2aa85570d6e20e218bc25b09d60eb40cc8265011e163406a8317073e01042d890150d021a442da837e8b633e0c799439f84b617f40a281bb0ec10c5e12d80e5075a099406a831700821acc31985930d5a19ec59286fb127608944c243178332096c06a85fd075a09942c68401019e110415382ad0b8a424418b90150d0218dc3488fd706fe0d447dc431789d60eb421e8437036a01945bd80df00b615ac3e18553061b136431e426584ca21e40cc830d107a05543068737019e217420d884f062e110415382ad0b8a424412d8ecd1d720d34769430d907a099443c80cf10ba066406a82a7055a105c56c82b109223bd477c834b0b610996067885d0332035426383270f46213c15482ab02aa1cdc132883d0b920f44021839f19ca14cc3f64199819e0664186885d10ee173c26387a28b9f20f41e1822f001a10f40b0815d2016213c3e7831504b206bc3fa430d83320c3406786351f961ae43568651164a173a328c0cf0c6a035415482ad106e1a9c41c80830ffe08945c784c704b21e4a31ac3af0ca1173e06a80cf10961a9c4c28225098e2e3c12c8796861b066442080d50c0208bc006843d10a60c3426e86e50fa50c062aa85570c69066635780cf06021a940cc85cf061a217443b88790e6e3f6c0dd876c88230c54428419986021a94208819909b213743eb419987fe1abc06a80cf061a217443b88790f9e0f0c18a8c1b0d721b0432c86c50d9606d47db82330331) (ReplayFast.packedGroup 6 0x3c6a13ec2ab055a0d342784115854e0aac776852f06262162012c1cd019e02a401280b9088210bc2a3827d20960fcc06a843d054e0bb417881150a5e13bc67141cd8172073434c426585f60aea0e6c29b017202a4067844105560ab4157826505f60734673909105770d3467541cd839a0a6a132c2ab054e0abc1568ee7053602a4067844121220992157c0b90dc20a6c05482a705520ab417682f1039a336c66f8305109e0cb4334429b804a412c13ec6990171064e1a78d52817302e405480cf088210bc15382ab055a15340c98ee704cb3bb41a88d3e83270ac405440ff85563c6420b8f1e81730094054807701aa033c220842f054e0aac15680b901fe071c3708547106214bc19382b11de103fe05c8025015203540678441085e03fc2a381150a5e412c15382ad082e0aea08ac87d05ba216207fc025017202a4067844101fe0f9c0e68193098e424416e8737022a1e8a0e6c3e704ca00920c9c02507ce1cc405480cf0882131c8488797022b010c20b82ae81ff412c01240b98152033c05c83ad060e04540c940b9815201dc15582ad0172071c41380ff05620ab403b8b0901aa17fc20686bb0d2607342638024839b0ab415581c70e561e3c021830281ff0ab405c80cf055203fa0dec1cd03ad02e601280a900ee03540678441085e02e42ff840d0d761a4c0de881b05360fb41f5854d04f90c062ab82250ae509f613e84c7060214cc3f343018f2e0a9c15682b106063afc0b9870c853702a406a80cf088210bc15382ad0a9a1f9c2998fbc837b035405482dd0d8a06f43f640b990ee0b744294025815201dc15582ad017220ac0e38879004a220419482a70556215418a83dc804b0c0414d815500490a6e15682ab00ee02e441581c7070202a443c83b7082e0a6a180c0b9055a0aac03b882b038e21e406782a90602220442a82dd0702355c43782bd1dfd0c0605c82ad055601dc41581c710f21cfc05483b701aa26a43f942af854e0ab41cf4193866a0f3c0c98744853f078c66841cd81060e3205cc0cf088210bc2a682ad017202a4153870c817300940e682ad0aa6033c15480b91749073603b82ab055a07340e381bb0eb908be03b80d504aa2fc411741cd80ee00940dc81cd061a0c8c06a80a9037a08bc217843d099e073434f829e837b08a40de429f81aa17f40e6802500ee06e4186832301520c1c20686bd0dde06d435c83f90b4a0a7c15582ad060215c42b9848f09da122414886c9055e3b5476483950a2212ac3898b80855f033c22082ab055a0fb484882af1d963b5c58b83950f9d0c0606a81cd004a06e405481b5019e14cc19583ed06020aba195c529039a009406782a9055a171c2ea8ba4861b06ec3b8430787860edc43b4301962e1eca157c0770f1e23443dd422f8fc609ec3c441cd804a02e603b86e10172208c054807701aa0a9c1558ad91a32206a0cccef919c20bdc77540b98172165c30680cf088210bc0cc854d0b8d06660dd80a901aa033c22082a7055a424415b82290ea902e6217843d04f6133a054c07701aa033c180881f0152219c0cc88630bfa073439982af10c202e413d822f03721e6a05cc0b903761d9a05cc321055a0aac0e3885d039a1ccc1df80b90f360c1c26b84db20aa1f1a183c307082e0fec15582ad1ca639641ca84a4860f0fec15382ab055a395472f8e43072a0bb425242af819e01dc40f80a910ce066443180d50bfa073415682ab038e217439983bf13521fa20e6c0a504fa0abc19587c707ce2c5c430884b0f3603a426c81cc855f09f4052832b07ce21841d68323081a1ae434a82ad0556071c42e8b29109508be15682ab038e217413d80b90f35066606780a910ce131c06a8601019e0ab41558077103e071c42e879b03321ccc04683bf04de010c05c832f035e137c4308d8f0f8d0666067879b0152219c15682ab00ee207c0e3885d04fa212c16e8199036e1d9a0ccc0cf055638d413487e8817302341df826f06c902a606a80cf00ee207c05483010bea200c42582ad0556071c42e858907f61c9c3e384dd0d961a741898b288153033c03b881f01aa17d42d282ad0556071c42e83bd10c20fac05488130d761b9c1398a528153110421780cf0b4a151c15682ab00ee207c0e3885d077a36cc1174077855e02a40cc80cf01721ccc18383db10ba0ef418080d50bea162c03b8db30fd216a438186ef045215ca183c199019e0abc06a80a90bea01dc6d988610792162c2d48f5b0e0908be399842f087a0a9c15582ad1e3e3bec195866305ea33cc0c584d2833308bc18680a901aa066434b422f81aa01dc05c80a9055e0c3411783db060e0f3c29785f50b1615542ab833a860f0f3c29785f517ba1c0c37785cd044a20241c08307100908be11787110e450c3615780a9079e03542978441085e033c03b8547054e0dfc18682af0152035429780b9088210bc06780770a8e0e841ed82a705520aac20b873105623e9a1d0c2a9055a020c1cbc0cf07190c3610282af01520f3c06a852f0bea162c186855506771b140478397067619fa1cbc2dd13090dfe1588efa861b0ab415780a9079e03542978441085e033c03b8547087a0a9c155830d1e3e3bec17a8cf309a6062c12e8e6e861b0aa415680830152035415780cf00ee0fac0128869079e17d42c5837f109e0c3436484dd0e4e1f3a186c5f50619))))) (q (q (q (ReplayFast.packedGroup 6 0x13c33541bf84ae1ec20dec0f51bad068e1e587bc83270e143e8417d81f203cc0f28db080ef028403b414f8e9e1dcc3ad871504b62cba09ec00d002640b4525412d8bfe2dc208ac24f049612e453640ff89fa14140cd40d5825a2e1a067c55d090902e605c8d6b1caa0bb472140b99ca6396c1798e3e815300342cd859f1a4501de07c80f70b42094a02bc05704da09ac4764057948a09cc45f402592de22645c289748023115c265400d804a0e2c00680570fdd003600880770376003203bc0570ea90036008800d1519015e012805707161a6202bc057001a009415382a9159216047a9904e80af00941c5801109d60ca2016c02d1356274a008c0110172015c03b84371eea10bc24f81070b3101de01284371eea3f640d887b70f8601dc3e980e90c0e0c6420a86bd0d520e0c81487ca80af033c05c8011086e3dd47ec807700ae2034054880080af0354086805681ab1f4c3e180a9863202a202bc0d500ae1f4a06ac00d054e0aa40548f690cfa193c56d813c80af0034012885300ae196c3368211070621b2067c025019e0e2c44040cf861602a205cc011086e3dd43ba87591fb21d443b184dd004a0e0c1c58769114a1dc2059c4dd114902a600680898c0e3942041c60713150046041802509523f941c4838b0ac23f8c085805b09c600342208011054e0ab40ec808920460adc006886110961e6c3c387e881130094220842f0b0200540a5854e81070aa415680830112003401282a705520ab41c488631aae0adc74d8e910b020b347574089804a3f8c220801105560ab40e381d8801b022430380a9004a0e0c006830b13b21afc36e80b310de213426c84f709261da2059c0250712003415382a9055a02cc42580b90a2a2e5205cc0a9176a0092059c00d01520c2c012838b05520af41948e4a815300941c4838b055a0e0c00682a7055202a45ca85810e1a2184425885b057a0c6472540a9804a0e241c58383001a0a9c15480a910da21844298841057a0ac471d40a980c60c4430389d90d7a1a34074800d14d609540128389055a0e0c15380a9090e1604386884b2006216a054c02501520e241c580b3098e2fb2059c0250712003415382a91c8e02cc29640a98152022603b80888153033c05c80a8819f03a400689b114d502e6137826904b202e4111861a81731f8c05c82ad0556071c145800d004a0e0c3ef87eb0e461fb42548fa3012a0e247f2819f01c61fa41968bd0817302a405c877d044e1fea05cc0e9001a09c45358fb706320f141e683b30e62212c4c4884e81531d34113878881131dc411387ee8007136c00184f480ef0e2c012400d852a0a4c012800d07060e2c03b87690ec61dc44c5875080ef00347f28025095206c448c400d804a0e2c34c8077004a0ab41c482910882004421782a7055600348058ff3034a17942eb85eb0bbe11142c281a31fc60764120854f038e16fc1948a42801b01dc012838301520e2402d828f052a0a4c148813f017200343b487630ee21d9c3ae841511ca1af435c876d0d5219bc20190290eb23f8c0df80e3011208e2006c00d087a05740be802508820044459844503b23f8a05cc2ab055a071c0a787a31fce1d343cd879f065a16ea054c05b051e0094006843d02c20afc3078fd92016042c222815d0ac214e400a858480ef1a64012842f086e127c7ec84451fc6402c02d828f052201dc032853b0a7208fc6104077885e10dc281849e804b02a4012807701aa033c15482ab055a02e440b88371082073439781c7011a18d440980e707da1aec07f859301061ffc1bb85570baa045436f87e4817302e40128077102e375405480cf0882004415482ad037904560e6808d0172009403b88170b2e02a442080cf106e03543c9822f0b8e14a42638fc30922211207fc39701530e04012842f054e10dc15482ad01fe20e40548835057a3b7478282d109423c2a07fc025106a03fc054c025019e02a441b40ff804a03fc15e883881ff02e43708869004a035415482ab055a3bfc20b8f09039a0e4c1b840b9804a212405c81930772073205cc2af0536110421780cf0a8e02e40c980d50a5e045407f827d05760c242fa83ff004a0aa415685ad0dfa1b242aa85570d6e009441c42bb85523c3c20b8f06822b064c06a852f0bea045403b82ab055a209c36781c710ee16242d687030dde0c5c2e642af804a09b43f2429b8b12073208ac2a9055a04540418407072d045606a80b9032604541e286b10d7a1bbc14d8557044a173214dc0250ffd045608a8193017201dc06a82ab055a20c40e3887d075e1ac435e86ef0a2608a43fd411581aa04540c941cd804a01dc15582ad102e071c41e40a981523cda0c9c025019e20da05cc025019e02e441b41158a5e009442440b98172064c220842f019e151c15482ad039a045413e83051e1a0d1c787427d804a20d20e6c0a90172110421780cf0a8e009406a884907d620f429781cd065a19ca0e6c2a9055a0b2c78640b9804a035405c8311088210bc0678547004a0a9c15482ab1f4e20d20c9c441085e033c2a3802501aa0a9c155819301723bb20c9c441085e033c2a382ab022a0aa41658f02822b009406a80b98a5e2122054c02500ee0aac15681c7102d009603b82ab055a02e401281c70626206a012c0a90172110421780cf039a151c06a82ab055a009408a827d0326) (q (ReplayFast.packedGroup 6 0x10c07c80f501ee381470f81911bbd02d605a80bb008603cc21f80f5016e06c4086866b009e20bc50684131c6e3cec7d48e311c660bb41828832821b010c05b81b10176110c07c80f3086210fc07a843901ee1ebc3c681930bf6375c5e08d7d1bf204340cb812b0f160a5c29a86790f3a41642aa84a90ae902de05d877b0e921d6c33580410bf6013c3af871501ca407a05ac0bb016a02dc106821f001610fc1748e34816f02dc05a80bb0f5e1c643c6825d01f203d4021874904c204343c585350f3a2bc40798431087209c413ec49f141909c60068443001e10c421f84390c220c9c1f290050f320d041bc87a1065a3b1a05bc0bb008602dc57887af0e921e343d285fb04ba0fe47c38679008603e407a80f71bae37e408681970f164164125c553043502de05d820d016d08fe3bd825d0eb508360e6882e816f02d405b81cd0e8502de05a821f0bf6083433d86e7016e19ac027873907921cb210fc043036219ac0278714841b03e407a82971f0e08343b740b78bf602d405d80b70b5d0716191872c816f03cc07b858b0e52013c0c640b58176010c052882f043e071405a808b0eb620941e68994816b02ec052882f043e071412580b50d02010c2fd80e5162a06c4335875b0ede010480e40b581760294417821f038a18dc12580f901e602dc58a867b0dce08fc41283cd11b20e3c29487e10a4a02d46c5423f8c6e08fc05bc043036219ac05b876e847f08fc1e683d5107d092e0218af10f1a1e942fd8b150b16022c1e686810cf219ec31b866f0dce23641388b1a838b087c05d80a5105e010c0e28af10f1a17ec58a858b0cf219bc125904684e316b40f7878484971d2402180f901ea092c3d58261021a065c3c585350f3a0ff42aa86c884c3010c57881bc84971d240218af101ea375c02180f5021a12a43c541c5843e02ec01480a5105e010c12581c50eb5092e2fd80e50cd6412c02086ec847f2c5433d86e70bf6419a10fc0bb014a20bc3d7877b008607160d8843f0cd63ddc71a40bb81761dec11f881101f203dc12580950e86010c08681b101ea375c13587f8817703e407b824b012a02ec0e2826d0e41071613980bb8086087c0e2810d01761d2210fc0f901ee092c04a824d0b0e08fc03b8043100e1d5c39281b101ca0f0481e41c581ea03e407b824b012a01dc0e280bb04c2087c6f040bb81f203dc125809500ee1dac38a85fb01ca02ea130c0f901ee092c04a872101ee03e41268587008609840d880e52079098603b83d5078220ea0e2c04315e21e8438c83c101ca071211fc0f901ea03dc12685dd0435083611182151015010e1b78042841708543ab40d7846e082c10680d683cb36446ce81e11a0506fe39c825b1049064e12e878c811b023438c825b0f19023612c826f0e51010e046804302fb10fc21884ce808705f40468043047e1f42021c04304c21ef40c9800b087e1fd41e583c9076209c438e404383ca1ef40be808d0efe03cc07b81190b8a412c3e881bf0e3a010c1e58cb702c632a20dfc08d02fa04642e2904b0fa209843de8193001610fc3d882e9037e0f8461e83b10f990796130817d032602345af80c120961f4413e81e5187909f60be808d16be030482587d10f7a002c21f83c9076209c63ed87cd05d20f82130c7bd04c20c7c3e8426182fa023411fc1190b8a412a0bec193011a1dfc0be81a381e603dc0d1822f0473327c0b38d70845f058c0b88cae834703cc07b8ff082fb0234218843f02fa133a0c9c08d0efe09a43d8417d811a03e4005843f02fa1c743de81190f5a0f8c3dc87d10f820ba430380e9062a0f843e6808f0b1a0e620bec08d014a2d7a046c0f301ee05f438e80e5011a064c3ed85fb04e6063405d80410f9a1ef403b901f0f7102ee07980f7031a010405d408d82fa064c3ed871d0f620a1404680770f99064e263819282fb068c11787d10f7a08e413f87db079e05f211cc193045e1f440d187bd098e1f6c1de839b0f9908be0d181930f7a0f2426387da834708bc3dc8193039a095413f87db0f6217ec0df87c120ce1ef438385cb0d061f3458989a10fa1064e3ea8193005208fc3dc81a30e3a09fc3de82390f62079412b826107ce1f441918c3c84c303e40798ed91b5a07b47384239832600a40d1871d04fe1ef411c87c504c20e1c3e842618052068c38e827f0f7a0eb41d887cd012e032211cc3c3076e1f443e6860d1fbd068e07287d50c0a1ec413581bf05321a04360823900f61f141c387d11fc21ec411c807b0f8a0e1c0d187d0847300a411f82390f7108fe07c80f704f63ed211cc7b104d603943ea8605037e0a6434086371fae068c3e887b104d603943ea8605037e0a6434086370f7a09840bec3870f8902d60f7817c811b039411c867b0dce1a0431b867d0cda06fc13980f5011a0f042c4823f1f4202d43ec81ef09520e0c3da8a250f9107963d881bf81ea08a410e87d909521ed20c9c7d5037e110c21885490a9e07940c9423f878224e20f2c7db0f6209b429480e903ca1c7411787b90b1608e433d86e71f3a0f243de423984da03e407a8f81043a08543da422f81f203dc13c88e683cb1f6c3d8826d079a29543de41bf8faa06fc0f2871d0f6208bc3e880f5064a14dc3ec84a90af21ed2117c44308620e2c81b42118646195a0f2c27f039906fe07c80f704aa3ed40df87b8839b) (ReplayFast.packedGroup 6 0x315428184b305ba00142158d95059a30e216ec50305ee018c5c583a68593100420182c911d223741db88f485931004201864b00ce2a1215fc425021d0aee1ec841a855f0f2461e42ad808603e407980f5055a0abc0c88d651bd607b46ee420b81f203d410542af81f203cc07b8e031ade07b470442ad81f203cc7178d7b03da3872155c5c100050aa606d8e7c854f117c4c6429d88ae133214dc093018900fe01f84bb02b50a5e12c8a70837306e41694295821629bc23c8014833b13740ce42938bb2042c58880e284fb17942eb858484e311e424f426588f639a2006c00d0b550986006852a849700344eb4237801a0bf211ac00d06e9005e00680168463003419f41a7801a069a10fc00d0a790846006855a841b00346914209801a36f20e7c00d11e1024e0068092839b003481541c5801a2cda0dfc00d205902460068090837b00347f441af801a1bda0d1c00d1efd065e0068590802700340094193801a111a0aac15502c632d20aacd7702ce329a0a8c5df0a0d053e06d8930828b10c421c84a0821b039c0a24101821a18b205ac4430169007e00f8100828f14841644031863200c20a2c5f902a1035e11489ba81772be456840b78a32051a05ac565039d019e1e88d248007010c07b80b70006019c0a08df9008606bc033c145016a131c05a8067087e002c17483e1016e010c07a80f70f221e543d082dd1c1e37b40c88e348007019c07c80f7016a3ed406b80030622055405d4003808603e407b80b51f6a035c41481b5102a019c005843f05d220641f080031041035e07c80f7016a3ed440a80b700ce010c005843f07c6073441282e9029e1e341f081af10420ec43fa40b780ce03e407b80b51f6a02dc188815501ae09640a7c82510320c5440a40d781ae1e4403380b5016e0c440aa80d70f4a0c543ca40b7816e13ac0a2c0d702f902de03380f901ee02d47da814f02aa02dc0a2825901d220920a2c0b700ce02d40a7815501f203dc7da8043001610fc17483e104b2209440c881510423c542078144829f018c05b806701f203dc05a8fb5008603cc218800b087e36541748c8d04b220540d782b1038605161f4881c816f035c03380f901ee02d47da8043001610fc3c687a907c61e943ca82e90f220f8442880b681af073403340bb905220541918824816f09c43d0408d995a05a464d408b81e603d445940678116023403380b6811b022c05d406780ce03e439080f7016a3ed4394808b011a010c0a0871904e21cf40da80f303d635f2046c0f901e603dc702820d1ae1022e07c80f7016a3ed4033872904ae1c82033c0d70326023413880b500ce183407c80f71f6a010c0c7866b00821d6c3168773029e022c3028311028a0eb420d40d7816a03e407b8fb501ad064e04680b501f203dc7da80d7032506562188439093d064e138810d01e610c407a843904f904360d88042811b019c07c80f7016a3ed40218443001e10c4005843f16be068c3c68791011a1e54174817d06b6412c3cc82b9075a0f643d083410b7e0b746e78eb704ca3b1a06bc25b04d61f82033c0f901ee02d47da8067037e064c06b825b04c1035e07c80f7016a3ed403381bf0c0e03a41fc80d7032a043402180f50e521cf40e282310466136c0da8dd3094a082414e419580ce043407c80f7016a3ed402180f5037e0fe4074860701ae065439487250e7a08cc26d81c51846087c35c419581f203dc05a8fb500ce06fc06b860701d2010c12d882909b606d427c83231029035e138819280cf064c05a823700ce035c39284c70086203c0da82110ff9035e0c9806701f203dc05a8fb501ae1ca407c80f7016a3ed40218271105206d4108881481af03e407a80d71bbe07040c981bd008606d413887f081af04340c9806701d202dc0218195032e0fe405a82350382035c26386030fe1019e11b8193021a03e407b80b51f6a010c07a88250e72202c04580b704e221fc59780e50c0a136c0da80671bae065406b42378326043407c80f7016a3ed402180f30496209439c827110fe136c0da860508461a0c51f883f01f203d429a886b07fa03dc05a8fb5104a2dac1d683d1077e217c43a85950d0a220c2aa85d1046e02da125c24b032604341498235016d0a4e07c80f7016a3ed4149424b832603e407b80b51f6a092c149c2610e51092e0c980b5098e092c0c982930c0e19ac020832e852703a414980428497064c05a84c7021a010c074824b05271cf439684db036a0a4a125c04301f20f2c42184db036a092c11b8e1e85270c8c1694271898e02d20c9c10d01f203dc05a8fb5008603d40c981a30f1a1e9413880b71bae08dc0cb829304961e2a149c1c10f0909c607c80f7016a3ed4046424b87f203e407a86071f0e19e410fc24b0d91068e07c80f7016a3ed40468b5f0345064e5788042821b03e407b80b51f6a010c0c98af10219064e05a80f301ee131c33580410326010c07a829304e203a412d873d0e5a087c38a84db064635b46e8812b05390a4e0c98043031e03dc39c891704b637e2138c607008603dc6fc81b50e7a210c04583cb065d064e0c980f901ee02d47da878d0e522094130c0e701f203dc05a8fb50086131c40a882907961542106c1eb1a15064e0b080f901ee02d47da8043035e04360468df8816b02d40b081188177010c07a80f71a1e342c0c88d08816f))) (q (q (ReplayFast.packedGroup 6 0x334018801b01ae170c7c983670b0226cc0fb81e116b2146c5ba40d781ae2dfc0fd8b0e81af07dc0fc8b4a81a30e247e3406980d202ba066c0cd01a22c8c0f88b2681a307dc0fe8bf6819b2d7458781f316c10326219812281631244249889e815f3d3400e89e0815708b452f408f8b023f22023c5090a1a143c7d78bea806300c405585e1011e17641d684c7080611642e3804705ba100405880af056606b41b083291672308463282ef18e502c60a080af875a037404780c68157023c02382dd075a037420180c705f9023e018808f04aa011c01882dd0bd6038420182b3060e03a42638181035a199405583b511be22c426c81b505a502ae54a88db165e27da023c0ab008e00c4047c3ad01ba389a023c2dd0802023c2018a93006217ac07083070156131c0c08a9b0cca27e40da8459008e0e445e84047979602ac20082dd011e100c5498031098e17040c5818703022a6c6388af501622eb40dd80468157100416e8a31015629a412b808f08062a4c612839108b2307a055c40105ba023c5188403152600c406e80ab060e237413d8fa504d623cc6128391183d02ae01883ad01ba09e4064408f8802100c16e8a930cba02bc534858d1462101454785e70156095c0688a9d0aaa180404786790532033410b8a5a811f10042018a93011e163453c80e107ee19bc364823d09b2137409f8a9b1ff227e2068c65d01560b7420080af14d228c41d685e10bb2101420180d1153e035c2e386851ccd035e20082dd006228c432e80af14d202ac0688a9f04fe05042a1818703d9034620084031526101454782631fc6296a057c0310bc20374127827b04f20c1a055c2dd0802179c10b8a5b043a28c2018c2dd080202bc51882dd015e02ac22f80d10062044c20080fd01ae296a089c5e101ba3754127811104a503f62f3821681af10044e08a6904be07045a68bde80630344055840105ba02bc41f89c1006217bc2f085d901ba179c0a0830711ba15042e081bd04ea2f7c127829514d2086c4c340d18806101430e80d10156100c22c840105ba02bc4e0830711ba170413a8b270466307a068c403080a187422c840105ba02bc54989c1075a22b406880b196da0e445b940ab88060eb420280b1060e02ac45681ed0c3a0b22068c0fd12b902c605782dd0062130c20089c112ba135407e81b716a902be05783ad01ba031c12a80b117220eb406e80c7018a1024205825500820b7420080d11392353c0db817681a310044e48d4f01fa0c6451440b185ba100c05880d101ae0ebc113895681af100c113895a81a328bc1d78a2a816300c416e83ad01ba031403183890bd617642f38a5d0a0e187c7e38218815f02bc16e8141071223840588229022502c605782dd115202c413481128163302415940af80620b7420180a5076a10940a080af07122a5a057c4030aaa28bc20189bf0bd6176411480d71882121c74a40ab85ba100420180ab15262a7c1dc8a84815702ac1e283af153102ae54583b3150500c616e83ad01ba100c05580c5056602c40d680af1152237c2f083070bb20eb415984d90c06083c2e3825503720b7415f814105660344018838911c100c62aa8030841f0b7415f8307028214a42a18113041e2382057c3ad01ba02ac06280b108060b7415981ad05fe1004057832915ed02c61d680dd0156031418382ff05ba10042018a9311ba02c40578ae908b2170457a8b0b07222bf432e8ae103de28c2183c2dd0802100c17e8a9f15260f0446e42fd85fa238c1d988da85ff0eb406e80ab018a0acc16e840108060bfc0558ad513660b7420089c108ae133c25a864885ff06b450f42fd876a0f3454c411385ba100420184208157100c01a82dd075a17842ec840509a202ac2e382551f660bf40f6861d05fe0ad40898307060631c41018b6c860f32241018b7286070e441a58a828227100c59a8b3d02262cb20f6c30316962c3c0f68b1e85fb10045198a31134628a417e84d901d206e2181c44f17ea07ac5bf42ff875a02ac16442fd94660c7451442c997160daa0d6c31d11be0ed454a414185ba100c164810f821e0f1c5c4410f91b60ebc46b40ab89a2100c01a82dd075a17ac2f080e1080a037422f85c1099e031c219843b096a01b412883431efa02ac4d98015021606b40878c1f175a02c40a0410f821e178406e825105ba08cc1c883b51766050646688a9028222c2087c5e101ba094416e840311b626fc53389f7016205045d340ab875a03740638403006a0b74243810f01562cc460e8c5905df02c483d40ab875a037406382b3060a02aa159c2dd0802100c53b8a79076a2352055c401143e0eb406e80c7015608ce16e840108062a4c46e839101623092055c48708020acc16e840307222a5446d8a7709b202ac5a4410f8bc2037412883ad018e0b7420083f7166a307c5d68c6718aa02c408788cd11ba22a446a88df06da08cc3018165063a136433042dd894e0b7420082fd05de0bcc5c58a0485fb0b742008b8b18720be44f742f788c2133a16ec2fd0bd6176428382f708060b7417282ff171630e217fc2f708060b7417282ff00c62bd217ec2f708060b741728f3b18720be42818c6485ef0bcc17b82ef17162bbc0318c3a85bb17ac2ec82dd06060bbc17982fd18750c0e25982dd18ca0be461c85eb0bb20bf679d850685bb12cc21982dd1efa) (ReplayFast.packedGroup 6 0xdc0018161056612d411784e302de14ec01984570a02067c7a080d90101067e28184570a76138c25a828f000606e2019c03300c605ba019c037045e3f64117803709c6141c159816f0a76067c01942939d12080c69641af94a20b62019c0330006004c04c829282df00dc1178fd9006e08bc15984b5051e000c0b0816f08ae11e40c984d3035e01242b2851685bb140422b84b508f2064c06685171fc612820b7c22f056612d40b8816f006e058466c8ec319aa0b7426182cd1b2a334a16ec2dd059a334a093c4c30c1603fc2d9812685bb1184269422f856612d401b816100b608bc16e42d385a61332117c22f03430acc01b81a100660a3c0b0819b034d08be15984b502c2358411742d3851e068423c82d285bb0b840d542d99d9e0bcc76242d3893a01a61088068856700dc80580370473058430b82e11fe50206040819308ea03442694165847205940b98c98854b36bc0b98caa845f05bc0b88cd902de05c416c403f824612040688642806f0584117803f054a0b4c6d482b3006e29b403184331b560b1c1718da6806f05841178fd1006e0b7416982a51b5e0b4c15282e58046369c1668b8b1b490b4e1178b0d05a50b8e1828c2c85bb02145e442d9804633541668b8b19a50b4e0b082a5045e05c45738fd1059300dc15fc03b0039055e0fd8db0822b29b40198433022a055a117c2a5179208bc6b882bf0a0636ac5c58da50596008c6d342bf854a059c64f8daf171636941688b46845f2f241528163045e140c36b8b8b1c160b2c0118e0c845f0a940b1822f1c262e2c70582d100c63842152c29105490af61668ca0824f01fc0c941158006004c093809903960452152c2a502de05940b98d6f161a3272159c2a5026a04bc09d8d67203236ba152cd9702c605c47038b0d19910a860fb81fb1b0d06a65d781a9133d035e2db80d68533037c0324295846e0e8a13dc1f703f6372a13ac5e3075109966cd8de502523892131c90d11fe241448480b311f5097e6ce8e290252379a12bc12f026a35a20aad027008205546c0816b1bf908f610c84a908ea1282119c233063611ba119ca3d064a28ea078c4a903ce128423a80f081530a2c054803083bf08cc0fb81df1a4d08ce69881eb1cd508860328b07043701d40e6420f813a02640094207997a38fc1788e3c83df2b4c5ca41ed8126007402e80c483cf0a3400e409f8012027c7a483aa83c30ad477c41c580b600720e0c46d064a0c6c4b341bd837a07046ad83531a8507061a383491a9106f657f8d5e837311e428b8501038a064c2b28030836f01847f1801d039e00840bb80930076028a0d6c1e9125206a611280ca800b001413240ff800a03fa0d1c0051d41066e0028618830b00142574179800a15aa0bbc0051801052e002858281e300140784021800a00820a0c0050679044e0028cf6805f001401740ef800a1472076c0050335038e00288ce81c3001474e40d7800a2b8a068c00502950336002851e815f0014273408f800a4032040c005035101fe0028a6e80d700143804069800a068a024c0051e95011e0028f64806300142f8401d800a038a00dc0050a3a2df200ac8f705f9001603f8005003626cc7d482cb1661001603f801d00360054202840305960b4401882c5000a023c63183591e9a01a43458be50c6218748508c5880631014162801b00fe0b2c20182ed08b2315200dc0af0062006c59c4031809202bc04081611ef22dbc6038135179d006e018801b008e0d7c0578c7300d60d1403f801d009202040b08f7916de023c63d80150906169406640af81c20122023c04901c2011a024c405058a01fc00a8031003617642f389b3000a00744f482cd00c6129c5798c55015e3f242c28a4718b20d3c03589e1009102be03f800513d2018c20282c5059a2bcc2538c5505ea26cc00a803100360d141b3835f18c6035c62c408181c22ce4018801b008e0d7c639806b011e31ec286807f06b2114400e82a1002a100c1c486f1015e02045b7862b08ba1a840688eb1094208845c982e508d603b41718c64808f01fc59c808f18f60d64228801d180e00542f38fc90ada0e94639865d17ce085c02386670a2e081c5c940cd80fe115400a80310036100420186d30dd501fe5c5807f186a033415e80ef18a62ff40a08f5316ce00544978135178d03360778c5317fa050403f8c35022603320a0c0150bb2179c84680048227101400a8a390632121c16c868f0d7e410207ec435085a127a077c0310d86006a070c4010a060ca206ec50f040e295c36886a281af01ac05740cd802a10042028a3b057a2922024c44d0dd1005606b8015182a01245fb82011645012606b8015182a03347a980d7080610140708bdb0c3a302c00a8c150a1a0a9400283690896037407e804916ba26cc0c2835115ca044c5d180ef08b2061c6018469095a2ff436386870c49044e0bc86708093035c00a8049182903f601885c50035037623180d7002a3054066cb5d0093080c591401581ae03845ed80310036005406685c308be146c018801b06ce153a00ac0d701c22f6c28d85e7011e0054085821903aa119c26a80490bc2037427240e181fa079c07040fd81ae2fdc07080d703de3054024c0310036170c02440e19646035e06b8f5301ae26cc0fd80e103e630bc0c386f881c3419406b408f8062006c1b3808e81af)) (q (ReplayFast.packedGroup 6 0x2be14480af0505059e79d8fa91c460b2c71241618016141c043828682b7089c0ad414f858a0ad4564409581b6053c04a816682bb023c1a04159845a088c4da40d98516076a034cddb05ad00fe588807e8017058437c8159098612f4305803f0016000c019816100c603645c5815d02d205d40b684fb212601a423a8179209602e412c80d114d20c64532406980d23f3a0b6cb8b0c1600cc0f7850682bb00fc5c580d900c6002c0198e3702ba38c41688be8806f00dc009415982b2057406c816909f6115c0b0864309a6064c7e7415d9e76140c00580331c6238dc7d482cb1c65056601f806302d9036601f800b02c22c3406c8fd8807f002c04684b504f6000c0b0815d0c16130c0ac815d0986182c005808d096a09ec0b0823b09fa01840dc82390b2e063c01f4239857e27aa0dcc00b011a09ec0ae860b0476018425a81611fb206e20aec00b011a12d413d800302c20574281845704710576005808d096a09ec001816102da018415f81db02b905662818158847712d40b08ff5061508e6280815989f60b747ec815901520c32117ca270109076e107801c8233036c13a40f7849201bc0ed40d784b209bc45d408b84760b8c650405f85da33a200dc003002d0036045876480170584005801b001a2e2c73b805e80370584005800d04f60464030822e801b035c00d816100162aec08c860f0ac6003422f85848017002c06b801b0b82183c2c280630ac5038615a80548017170400d860f01ae002c2b1858480172e2c2db84c3097a006c30780d70066058427e827b01c200c416a806b042203dc00588b3062e285411c875e80bf017c1444335821e2a4c54283bb11b9043e238810e865f251c490897712ce0c4c075432d92fa0efc44d432b81da151a191c92d125624bc49b8915082224d2171c23b19490b362718c7c8037058400d805d17560b3400d805d02c2018c5d580d70a0e176c00e42cd8bda007200dc0d70066006c27e828795a62e2c5ca401b81ae006c283860b02d9006e13d816100c2006c21884c3045f0a1c00e401b84f60c441938505171601840b082d505c600c406b803302c2370400e801b02320a1a00dc161003a08bc80580d704aa00cc2e085c5059a10e42b381cf00360e32166c1231ac60b34102820b05ed0b365388c8e84732da41668cbf05ea3922054c2110151035e11c80d71716010427d845702c20b8c02a814a863b36046ec812b1c5108e6281829901ae13ec22b816105c6052a06bc0d702c201042808f3b047107a628b8fd8834f07a40d34317806632f46bf816b1bf5035e28182990a02035a18ac89f044a2252143c093041e0a1a186ceb1061738540324177851605da184c9331252245449b80b3125d06b64a0895d12aa246c059895882df29c44ae40e382de157c07141a7835a056e11680ca80bf02f402f4115807605740ad809909c6069a06cc0d9022905a60198b9f02d22d4a0bac0331b0205a46fe416d806605845c58643058e2e52046c033061202340ba816d1ad90236019808c84f70584822827a861300cc7f842f7897a130c0cb82f685c716dc25884d284f700cc5cf8ff715b9091610382fb05da3302040c08104f607e46aa4085854a085a03ccf7900a900ce03c816100660c245e4403385c601e4019805b0109055601d815c80670b8c03c803302c2115c28184d500463cec12281548613185c6b040d782c2035a183c75b0ef61dbc086871485c7058403c8f7900823cec02a816100662eac02e801c8473015406b41938962052a06bc4571d62128406b84d28037006c1b5416380aa023a023c28b0062011c0c9415582c60b8c165815482e30174177407984722f240b8806302c201e4308838b09be141a03cc1610df205c45c58239161a008c03c417182c21be40118239006605c4122cfd1045e411402c801c82e32e2c0b84185811e0d0a0b8c24505c60b340b14167830a168a0b1c16702c605c465940bb8176310c4bc8dbe800b2b240028305980a3034168800081ff117c07f854e85ff117c2fb84cc80a300bc02842fd81da3d1a172c43f08621332171c2e302c605c46584245848a058c0b88cb885ab001416a82c682a3174c0a8405f80be007211cc2e520160b9411c42f7854a00c2177c0930039071e1fa83f106be071a0d5c0bd035d038630480e0831f063c021828f006206ac15284811ee90b960b08033045e06ba171cb431ae5059e65181671ae90b861aa81bc85b306f41ac8fbc8327166c0c942d3948a29041578a2a857b00545c742b3811e3eaa002c005058d0a962b48565032509166bc8167195508be122803b13d5084e2db85bd006106e615f815a806700cc0b086f8835f0a3c0e2414d829a34cc76882cd1d8106861088584833f39fc74182ed1d0905e60c2817909a5066e0858b11019a084c0c2819282e729440d78eb8806f026400e4033806e058401981659fb20592019c1a1006505be2ee85d30b09059602d819e81b3138c56f81a7051e066a040c27b1a0500ce01980d90102140c152803702ca3b0c6518b8b057905965c5803301b2020428182a5006e3b0c0b98da7059a3692040c03302c2059425a82f702de3284001803700b6067c04082a5059a008c651416f82c200cc0b28003006e016c0cf808102de0a920cfc623035505be019817305c903667c180368103115c25a82d28067) (ReplayFast.packedGroup 6 0x3fec08f8b8b0122009a015c007098a12fc00c800b1ff6047c459828b04aa09e404a831100c213f42828d9505fa026c052809d00550296145801c81370ab43a94095800e1314088800b04f200647fd811f05160544583825301f22e2c013805903b50066003800b1ff6047c145860f0032000c25f84c50422068403b84fd00fa056203bc00302a22c1c118851b049d006600580071ff6047c459800b000e09e412a8ffb023e0a2c25f84c50222006427e807d019e011c03b82bd0edd011e3078211008d01f630780e3058a0dec07f4019800e131400bc60f0ac6054458385070b0a094c7cd81d103ad002e0038017009e006400584eb00c613140c581890306402c08f88b3083a01f452e8c8f1b2a053418f80231c6d01f67038de11c4201f40118e80802f00640d38016805b069c5c880d2802f001c26284bf002e0a140018b8b005a0a3c271805b1fb23e2c7ba8ac90a0a063c0e78f8c805b005c142802c802f001c00b811f059a3dd48059017086a120404a40178032185445980d3013608fc12a801681372e3c5c883ad0622156204ac1810a0a0254061402d800e2e2c25f8019015a0c4427e850500c2026c20e802c81372e2c08f84c5013603440528dc081a3008c1628bbd1c5a0df41b9849506561c3447540ad823e006414c8b07003a125c0568103003d02b6035809b04ee234c0528e2305f2277a052c1930321026e6f08e2102623a1a035ceab0ade38a2022c93f044a254a016c01f17160c1c012837d065e034461e4025804a00b415884590002073a015c01f05d2004c016837d065e00ac61e402d87ea00940f182b11995009e00384bf1166007c1748102803f29741f740198c1e001c25f84c50032013c026818b0312060c001900b0342018c29480030c1e0b3c28382311166138425b85190a7e10741fa82b502e60a544ae8963129a0cd40748a4e8033185400384bf0c1e13140cb8019050a000c0d08465031a3cfc1c483f501fe02b408c806b066900660528007098a12fc307800b17160e0c1c4801b058a044408a811f116600b407f8b75091a036c588800101360154221851b00ea3cf400c8013004e01143138647003e2d6c5bc8b5116a6045c5ab402d834203e40168752832f183c0038ff50ac6054414c85850c2a065c1429099059206320cbcb07000e12fc7cf8497018a0d9c1b18a20832706c4139825b13e506460d888af04ba22da072c0e5032105b60b689608323272c4608555128905b64a5897b1b2625aa0b0c2cb1be1034e4a38983126e2604069895082bf074c19c81d482b3033c023413f865e257208ac115000d015e02b82d2815b01546138b3f051602b208ac1812015026e3108641003e045456b402b875a005404d802a825b00ec0af41279f7a0b647ea81bc8057101c804802b078a0f1c47140d187920f2c45b80d1114101ae000863f00a9001e003806b001604b4035800b000e181c093412d921a0e2c2f94127824e17cc146800b00d603a43a4860f09523f8c03f8905070624244c588fb036e402a03fc07f09c6047430f819a824f01ac005800711fe087447e4007825a140c09f860b001601ac0968127120a001c4868387120e240c5c5831305623a3a003c911090e03a418c8e29173a001c2ab8fc7047a23fa09fc06b001604fc486832700d6002c4898127122204fc4868387120e14bc1c08611025a2e841758e2517fe3a7c0438007065504fe005806b1226049c488812d090e058447e412d824e01ac0058749122218040ac8311064e2414481890d172203a40dc8e57082a182c04386b9098612f432c8695025a0a3415282f7027e0862096c00b00d6049c488860101d2105435e86ef0d72182c5c889030e9223fc2ab8301025a112c245816d11f60a3c0c9416d8a521a542d2825507fe1d2c3a384dd165240e4364890b05be142c7ef8227084d056609381590c16130c25e85070b3a0a1a0acc06b00160564093c06b0016049c24d84990e9205b427f81b9032e0e0c5d082eb17fe052a0b6c00b00d6049c1c5890d120a3ea418c838317423a62093c38b00d6002c486860701d205b448281b9024e23ec4c581ee82db002c035819102d904fe085811d027e23ea0c8c60b0322141a093cfd906de182c7fa810b1622182c26184bd024e06820c8c4e104fa0aac10f407d832201f20cec061003904fe12a819d2072249c09f82db12160cc4480825d04b6244c1f0888e80ff042c58881232032054403f4227989a163a0f7c383121106e6193806b001623f4489890d04da06e20b0c53106ba248a0acc8fd122624440ac816112190566074815882c318440b0416d91fa244c136816c837301ac0058311055e240a0b6c00b00d60e2c4868c0912090436133810c82b309b4199411596a2006484240d183620222035c16d0c1601ac0ac80f520be0b3423c82f70a2d01ae0b6860b073a03d482f82cd0a0e018426184bd00d6034400e822f022901ae07a85dd054a01aa0b6c15920be03d40b68193a016016c0e2803b01b227aa0b6c1590c86048a08ad05f1eea047c219900b022a0712094cbbd02522d6a0acc39d02da3ea47bc800b0326056413281670a0605a20c9c39d08ae08f20b3cf3b02ce0b2c0bccd990252378a0bac24303a905b60b68503073905b61ce8f790716002c4e4816984be095c18e404b8096004a04ac0970129)))) (q (q (ReplayFast.packedGroup 6 0x17ca093c92b04b6224a053cd291fa635641a68d468013002405384d48157049c18a401581560052093c22d0446232a092c2a50431048669c8dab1d723934766411d94e2243208cc9df12dd045e4ab895d08fa225a08ac49313b9044e152811d04310446486890f120a223c45c89068147091c051410d8526365a080c01703b103fe1f8818506d503de80d898080cf019c474403d846a00f202fc2fb00bd02fe05f801c808700cc02140f1800a059427940bd817a0072077c28d002e0852021c0430e9206cc3d4401f824e06f41ab801e81db0ac407d4097812e03b2066c92b019a24da058c0b10c5102a60f1829f01520bcc66640ed87be0312071cd351b4207ac73640dd80fe069205cc0b91af634341018e2e81af032c24a8de881a7273c4af849112c102c60dd80b081a313a407640cf80623fcc27940cd927a043444940b9854233e40fc8d1e816704ec09a8dc8816306c44f3409f9dde027c78b40ad883e263a02bc0571b3902a60f18cca8023027400840a5836a2f5a04fc2f519dd021e04381bb11210276219842b093d026e5038c8a812b388c686834f1c5502461b78100811702c447c84951139021e44881b1116901fe82f811f00b6049203ec1fb01b901de453826901ad01ce019829680df0c6c36d404d80663f72023c077008d01262918174807f183415d4035821600fa018c033010d00ae12282071ca60bd4661401983fa07fc69b400b8102413a003ce8f1a620d647564005800e131c0058007064e0064002818b009e07245698b8b005610740a6400580160e2c00583270032072462b8b8b02a2158c3088219034e001200cc00b0716002c0038b8b2096051400c80310082013c7d9805d070e0fcc02a81ce8063001c26284a108ea0514005904b064e0a640248381070e051c1104019800e1314250847507ae002c3939019171613ec3088019008201740a4804901e203dc00e4019800e1314250847500160c9c27d861108ee1c9c80c84bf2096025410c8f5307ae2e2c0eb8073070e424400c81a70205006652e80910c89002e00384c5097e002c00c8027810a03d410a4025804a08a40ad8960804b056c496401f86960b8477b40198016001c00c828d01f2017400f801c8033002c037800b000e131407c84bf054a131c14680270c1e12a4012801900fd009e0058007098a03e425f82a5098e0a3403e80350a0a13f406680310412009c10c811d009a09240ce403581f20a34583813d038a00240e5803480fb002c146807d0a0a13f40668241033901f600381812016061c26388bd001612fc07c8b07027a054404a8b8b00e6072c1d5806900fa056c564407d86462b2405d81f9114501be00384c501f212fc152828d09f61404066820908f2086202bc1371d55013638485a3013e00d60839098804f285422c80091e91007e03781be802b250c4b9400b800e131c00581e9002a13ec0054015806a069c00a401780de007200ac0170016140c00380270306062c01a804f21263cec00f807d0662071c00a8ea31d260bb47544017804e001c00585030312048401a8169002e022c52e40178016140c01380070312048428080351e7611dc00b4035800e009c01a900b1ff614ea01ac00b000e12fc24d860f09f6009c0c580030152140c0c48f3b009a013c020805d00ae16041c1838900260fd402a87f7034600d40ee809b1452285c51889e3016628b204dc173052202e202bc02700ba002c00384bf0936183c27d818b000602a40c48f3b009a013c02085810712004c02a816303460adc0ee8a3700ad01f620e819e804f01f401381a681170c7c4a440278016009c0018007097e13ec281850100fa0a6479d84c50a2e3f6424c809b041a02a40a58581019a08dc7a9808b03ba0c8a03ec00b0a062c1c0038f3b0a0213ec25f80270a2e027423b8095020601f406183ee813b002c2818299000e3cec28084fb097e009c00185171fb2026c130820d020603bc7d48377035a01f67a9801680ef2c44095812f16a5011e0948b10802f05a40238016804f01dc0d380770016140c14c80071e76061c28084fb0a2e3f6424c809b1f52022c03e8007001612fc26284fb0a0201dc28b8503030e3cec04d808b004e0a6404e8284804f009c054409d9f52126400381870a02140c27d84c5097e145c7ec8279004e082413080ed0226012411b8323027e0c7c040408b82d2022c1118a5b0632296204dc503000e12fc04a408b811604d412240778016140c0038f3b030e140427d84bf04aa01dc23b8091012a040c4ae8c0912a9025624b80648123145c0b4816704c901de00580071e76140428184fb098a12fc28b849900ee024414280a90ede1c543af8753063e26b2048c299000e12fc7ec8f9f058e125c081807d8ebe06b4089820880ef002c28b80070a06061c79d8499002e05a416380478596099200bc1791c45005600a832c8017002c00b802b800e018c0c5818302a2000c126825100de04f200cc38901fd005e00580190c2a069c0038ffb023e22cc26284bf0c1e009c0d0802b00ee044400b402b800e131425f8211051613f403e8485008d009e3a9821d0ead006630a8018804b183c2c240198032001c0058ffb023e22cc14584c50056000c0c68153004e018427e85051b2a0bf40bb81dd125a0c241be80910049009e0058007005606340a980030032) (q (ReplayFast.packedGroup 6 0xc945cc4013800a128c459803300120e34005801300de0ad45ca82c706e610a43868d1b0012073419c854c8027001425188b30066004c0a8820b0ede1ddc013c2251519004e00e8005094622cc0058065005e0024007803301b2004c038805108ca009c68e8095011601340a64027894618bc013405181720a0403b40379a623a3c1a78ea680171be400540318012073c0ae402780660054018810d1c59002e030831100120014013845b0946160407e8383071600dc02880f520be145c06c81b7056601cc386800a80a30c4400480f100a20a2c58c800117b20d6400540518172018400482b30e1a269a01bc00501fa128c004845b00c2018c188803304f602e4159870d006e12a422b8270806f04140a2402780c20c44004802707060e2c028805f01ea417c06c81cf027206dc039800b056a00da039c005019d017e03088b301e21d24483888f121a03646404051804e018c13d819d00a203d41078139036e0a04046405180c609ec5c58027000a22cc0be819d00660e2c1c180610622002410781cf006200de1f6806700bd00c64b78073129d009e002802707020b1401b811500a203d482f80050012018c15a841707020674107803d010200c42798ff3059227aa040c1c3027d014645980f11742393a01bc00900c2018c01382b507020b1420b8005006609ec0ce8051116603d40e7803d0282070c63680d3006e043c7324051806601447238a61016e347408780d305623442013c0270102417c01d4081800a009c08a8009071a00ec0ce8061001203d410781cf02720fb4033807d0046399201dc005022a002400780f1035238b2013c06304f606740198009071a018401380f5041e073c09c83ed00ce3d3c6628d83007605ac6ff40278012018c13d819d171600cc03080051166003c04083ed00ce399472180270562034a040c009039e0284550407d85463d3a037c96f12ca25cc44c897101ce136432a405f94c202dc0a1405192da25cc4b8806f12c9012e60882c0808725544a080eb12b100de5398a87150201bc5444027802a0462005c9b70015003e6f984a90719002e53889d080130024005804f0036025c1be8b8b000a0e1c1c484a302ae2c1c7cf9017018a0b1402c8a7b05ce059c1b3805f0206035c0c380808017002c02080091716003c001809302e2012c0638149004d003e00283890946002c02e804100122e2c1a280c1035602f458882a9029213cc8328bbb16322ef45ea807d17b1002e0048005001e2c1c00580c4801f0184004801b012e0df45c58345000a0e24251803701e6003c07c8443008603541a180bf06d6170417240378012006c0028f550535009e1af807480170fa42684009800a002c013828d005e01741c484a300a203cc0098037002e002403fc217024a05d2004c17b00110146005805d004e0a34017805101ea004c01b8017042e05d42f2853b0cc9014610280ef1166082c0094027800a056c005838906fa018c5c582c500fd006602a805080172e2c002800b0006006402c805b00c2004c1be8389058a02140ba81cb0c2a42640134085800a00641c4837d058a01845c584a300ff069c5644027894613cc5ca4019804e002c00180d907120e1c1be8b8b000a1854032818d062212d400c828d03ce073c164812d016a044c7a380fe8033069c03f801920da128c4ed815901c501fe25180cb01ae38b474380cd03761932013c6f90016000c06c8389070e0df400280650622022414680770032117c17f85410202021430b802680ef128c06b807700fe38e40198128811300142518139034e1514459808880ff128c06b80771d0d002e1c3816301ca018402d8059030e2e2c002837d07120b14251807f016a05d407c80b3039a072c7ca836b0b8a002c02b8ab9046608ac564400b800a002a0bac215042e120409140a381f2264c0e6407f800a128c0c0818700fe22cc12a8a7b014503960b1818701ca00140f38065062209541be8389003a011c051417383be07920b3c4a301f62e520b1c0e5171600140b1828d035e067427980690712128c5ca416381ca09545c5800506fa0e2425181af023e13cc37c88b302c605961628b9482c71be4188819d04f60472072c38701c9045659d84490229056e1c484a281cb00141948b06819b24dc449815b1265032607a8043116602e43a9400b8382002c0664027842a0324013403b851a079c00b803a8147069c072403b8076028a0adc55517350566135808a82af0e1c0aac0050651022607280891a01043624a8493021903965c88981113625fc24880e481ef022407b413f937a27144e1806f137102ce83a80b281ab2c445a98bbb163203545ea4139823e3dd403f81af08660552059c0f90c3a0cdc37f8012813f1714530405f80be027a02bc1390166015a09cce5d1b0204e471441258bca199201ac5b90b66130422f8085024a146c01a405f80be04fa0a9c04f08fd05460028772806f0a2c01b414d9292323a0a2c8bf04de0512086c0891595006600c814d021a055c67e410d83ea07cc6834019821a00646d1820119f5044e26084c90226092a0a6c1f703e207e469d4131869e38fa087c34b1c81019e087813100cd05165c88a40807300e450a4035806a092a09fceeb05e23382033c10f00ce0cd209bcef919ea0bd478e4131866a0edc1e888f4825702244b7412982b6) (ReplayFast.packedGroup 5 0xd60e58034807f0014251811f172a2b2409d812f02c237ba01ec1750396028c01ac615213100ce2518b9515922e6418d81b5123900c62518023058a0b1c1b98d171cba10a472c803b057204c2017c173024d00ae4b78965123e25b40748082804b03ec01f401f800a2ed40058009000a128c015828d00c6018415a801d005e0e0420b8029039e00f40a08043003e128c01281c3027604dc4cc8198805300a4006401f87020a341028009000a082c0e781410062007c01a854a806325cc4b2896d0cee25c2017c06100560a34004838d001e03d40e7802e8057002415a806100c6001425181550702105c0198031051e0dbc06e81cf1e7e0504021801514ba00ac15881988087128c05480d31d663a9469a83031d5d00c60198009056a00142518051023e00a401888b28067055420b838100120ad4030806306220014019828f06de03740e78f3f034e128c05480d3112e255c4ad83bb1d6500ce251803300a200a41588001003a00f40e180a900be0662014c003012200a42e0809e80330014251800901b2073c1f68067003229740a680ab17320114158804303c1006603383ed003203b4749405f814a2e62028c4a30076005404d8e2c808712444928fda806301840048005034e4194083842d1ea2370404d8087016201ec15b8b21006100fe0b7889704d624b200cc4a30032045c293812a8067010c48d402b892a124c1118a628033043407b401380f602c2005c6f90032004c1c5800b00120014037805b09e600ac24385812032044405c823302d100ae002806f00b6004c2798383058a00641c5800b001200ac091842905722e52015c4a91166098a00cc6f9002600641c180df058a017402d80330016002400282b5172a15f404e8e15011a11cc109829c803300cc0098383001600647bc80708033002c0328041001200ac22d80188057002c0098b8b00660e0c0b24013800a128c01581150026016c27981291c59004e00284a3005600fc08a80130702002c004806501b201bc02f810908d21354053842d00da3eaa01fc0f500a100ae009800b00e6017437c805b00b200cc00284a3005636146638fd11c0100ae00482b500b200cc002802b0a9602e406b402b800a00fc06982e7005501ce019801307020014251800b00de01c623484d508520b0c5ca406f801601940208b8b0031017e4ea89b7120e22ac60989cc80772b147224013800a128c004838d009a004c01d405181e622cc3a4404d81ea013402d81cd1b1a047c4c88174809b417c07a81cf009a3dd47c58435090200c41bb404d801200be6c6807c80271be400284a31166002400780330016004c5e68bbd029a))) (q (q (ReplayFast.packedGroup 4 0x2972003c01f0016002400280070716004c02d836f1f060ad409e801d0132008400b87f7011e29ec06e83ed00ce05ec0078e5b1d5204d46e34013800e002415a838b0706007c0028a7b0026010c80c8f5302d1004e53d802500560ac471f8d410026021a003c01f0016001c02d836f1f0604f400b818300b601fc06e400f82f605fc0b9802f0241001e002801f001600a4003805d001e05d407c8018801f128c08f8fb31165001e0048029056a002c00284a3003e01740078381058a009c00380311591009e10281750416006600b813c800f00a402e801f001e0e0400482b5000a01440d38006801f00140e0800500120e34026800f0052017415a805100321ddc10581510ede0244013403194ba0c845cc4029800a128c00f800b001200cc15a8031070200a4162813d006e00fc01d8035061d00de00284a3008500ce00284a3003e002c004803107020ad40328029058a014c09e8037029e00ec01980388077019402c803c8073128c0288a5d17320ac45ca8eef09da12440b640378702002415a800509460c3c0a781a7006b001400484a3005204f4032805902ea171401a4007806e02dc0034031800a007c004838d171601340078a7b006201940028167034e00e4081401589460a3401d80151819010e02b8ee100d637dc72e81331bb1) (ReplayFast.packedGroup 3 0x24c00484a3003a0e0c2be81ed035e231c80c81cd0432012c0a58147009201d2005c0070016000e02e8171017a000a005c009056a0034003800b160e019400d805b000e00142798b95058e003c21484330da90036003800b160e0314032805b00360024002800d1f2615fc0688bb0801b002c0328b07000e054c007805b000a00345ca400f80b60b140348d1b06e6057c10d400d804602c456488a303f2185405d400b9716001c00d80610012001400586f905de110c15380c88017001c00d800704fe01840048005003a02fc0498431088602442a78a610019001e00f80071716046a000c00109460c1414680150562)) (q (ReplayFast.packedGroup 2 0x1612007c0070006036c06282551622042c06f800f01e21be40578299008e09ec1f383110239003e003827f00120014056800704fe000c06d80c504aa1854001828b0bb60a342f480050532011c1888417005a00442c2400b8012002a006c10920860152005c0411f660382001c0070006001c002800b032a) (ReplayFast.packedGroup 1 0xe000c06d80010016030a000c0030bb617a40038009000a003c020804f00c6003415a800100f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24454 : (runProg 6 (evenMask 217) (s24454,get4 s24454 0) p24454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h36 h68 h72 h76 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4440 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R Z5485 u103 103),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6460 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7408 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4712,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5796 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6662,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7634 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z887,(R Z5196 u84 84),Z887,Z887⟩,⟨(R Z1945 u54 54),Z6087,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2896 118),(R Z7044 u74 74),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3875,Z7772,Z3875,Z3875⟩⟩,⟨⟨(R u118 Z1111 118),(R Z5308 u84 84),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6238 u88 88),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3111 108),(R Z7208 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4494,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1398,(R Z5528 u90 90),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6508,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3373,(R (R Z7501 u88 88) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z660 79),(R Z5072 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5814 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6907,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3697,(R Z7660 u92 92),Z3697,Z3697⟩⟩,⟨⟨(R Z965 u84 84),(R Z5218 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z2042 36),(R (R Z6122 u74 74) u92 92),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2955 113),(R Z7096 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4134 u90 90),Z7822,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩,⟨⟨Z1168,(R Z5328 u90 90),Z1168,Z1168⟩,⟨Z2331,Z6298,Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z7235 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4294⟩⟩,⟨⟨⟨Z247,(R Z4608 u102 102),Z247,Z247⟩,⟨Z1479,(R Z5568 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7525 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z717,(R Z5109 u90 90),Z717,Z717⟩,⟨(R u36 Z1772 36),Z5843,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u118 Z2788 118),(R Z6951 u88 88),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3762,Z7698,Z3762,Z3762⟩⟩,⟨⟨Z1025,(R (R Z5238 u84 84) u102 102),Z1025,Z1025⟩,⟨Z2134,(R Z6156 u74 74),Z2134,Z2134⟩,⟨Z2997,(R Z7130 u74 74),Z2997,Z2997⟩,Z4184⟩,⟨⟨Z1236,(R Z5386 u102 102),Z1236,Z1236⟩,⟨Z2358,(R Z6359 u88 88),Z2358,Z2358⟩,⟨(R u118 Z3221 118),Z7264,(R u118 Z3221 118),(R u118 Z3221 118)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z4660,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1506,Z5648,Z1506,Z1506⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6599,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3555,(R Z7554 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z755 79),(R Z5163 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1875,Z6052,Z1875,Z1875⟩,⟨(R u127 Z2837 127),Z6998,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3831,Z7738,Z3831,Z3831⟩⟩,⟨⟨Z1076,(R (R Z5283 u84 84) u102 102),Z1076,Z1076⟩,⟨(R u108 Z2165 108),Z6192,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),(R Z7171 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4220 u84 84) u102 102)⟩,⟨⟨Z1291,(R Z5419 u90 90),Z1291,Z1291⟩,⟨Z2384,Z6410,Z2384,Z2384⟩,⟨(R u127 Z3255 127),(R Z7332 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1350,Z5499,Z1350,Z1350⟩,⟨Z2468,(R Z6470 u92 92),Z2468,Z2468⟩,⟨(R u127 Z3291 127),(R Z7433 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5800 u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,⟨Z3639,(R Z7642 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5202 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1989,Z6098,Z1989,Z1989⟩,⟨Z2912,(R Z7057 u74 74),Z2912,Z2912⟩,⟨Z3880,Z7783,Z3880,Z3880⟩⟩,⟨⟨(R u118 Z1121 118),Z5314,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6248 u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u63 Z3127 63),(R Z7215 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4502,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1407 32),(R (R (R Z5551 u90 90) u102 102) u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2525 113),Z6520,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z7505 u88 88) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z683,(R Z5079 u102 102),Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5824 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6913,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,(R Z7669 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z971,(R (R Z5222 u84 84) u90 90),Z971,Z971⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6130 u74 74),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2965,(R Z7104 u74 74),Z2965,Z2965⟩,⟨Z4142,Z7837,Z4142,Z4142⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5334 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨(R Z3198 u54 54),Z7240,(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4302⟩⟩,⟨⟨⟨Z272,(R Z4620 u102 102),Z272,Z272⟩,⟨Z1492,(R Z5573 u90 90),Z1492,Z1492⟩,⟨Z2541,Z6558,Z2541,Z2541⟩,⟨Z3498,(R Z7531 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z721 u80 80),(R Z5114 u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5856,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u118 Z2797 118),(R Z6971 u92 92),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3769,Z7708,Z3769,Z3769⟩⟩,⟨⟨Z1038,(R Z5244 u84 84),Z1038,Z1038⟩,⟨Z2142,(R Z6166 u74 74),Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R Z7136 u74 74),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4190 u84 84)⟩,⟨⟨Z1260,(R Z5393 u103 103),Z1260,Z1260⟩,⟨Z2362,(R Z6368 u88 88),Z2362,Z2362⟩,⟨(R u63 Z3233 63),Z7275,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1511 32),(R Z5676 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2577 113),Z6614,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,(R Z7567 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5174,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6060,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2855 u103 103),Z7013,(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3848,Z7744,Z3848,Z3848⟩⟩,⟨⟨Z1081,(R (R Z5289 u84 84) u103 103),Z1081,Z1081⟩,⟨(R u108 Z2176 108),Z6200,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),Z7181,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4232 u84 84)⟩,⟨⟨Z1295,(R Z5429 u90 90),Z1295,Z1295⟩,⟨Z2393,Z6426,Z2393,Z2393⟩,⟨(R u127 Z3259 127),(R Z7340 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4396 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4466,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1366 u31 31),Z5506,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2477 u44 44),(R Z6484 u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),Z7437,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5058 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1617 32),(R Z5806 u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u36 Z2664 36),Z6700,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3658,(R Z7646 u92 92),Z3658,Z3658⟩⟩,⟨⟨Z926,(R Z5206 u84 84),Z926,Z926⟩,⟨Z2030,(R Z6106 u74 74),Z2030,Z2030⟩,⟨(R u49 Z2929 49),(R (R Z7085 u74 74) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3886,Z7795,Z3886,Z3886⟩⟩,⟨⟨Z1130,Z5320,Z1130,Z1130⟩,⟨Z2300,Z6260,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7220,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4278 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4512,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1452,(R (R Z5555 u90 90) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z7512 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z690,(R Z5093 u102 102),Z690,Z690⟩,⟨(R u36 Z1723 36),(R Z5828 u103 103),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6936,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3738,(R Z7677 u92 92),Z3738,Z3738⟩⟩,⟨⟨Z977,(R (R Z5228 u84 84) u90 90),Z977,Z977⟩,⟨Z2107,(R Z6136 u74 74),Z2107,Z2107⟩,⟨Z2978,(R (R Z7111 u74 74) u92 92),Z2978,Z2978⟩,(R Z4160 u103 103)⟩,⟨⟨(R u32 Z1187 32),(R Z5339 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2350,Z6326,Z2350,Z2350⟩,⟨(R Z3203 u54 54),Z7247,(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4634 u103 103),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1497,(R Z5582 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6567,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7538 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),Z5135,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1830 36),Z5951,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6978 u92 92),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3794,Z7715,Z3794,Z3794⟩⟩,⟨⟨Z1052,(R Z5254 u84 84),Z1052,Z1052⟩,⟨Z2146,Z6174,Z2146,Z2146⟩,⟨(R Z3017 u90 90),(R Z7146 u74 74),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4196 u84 84)⟩,⟨⟨Z1280,Z5399,Z1280,Z1280⟩,⟨Z2366,(R Z6380 u88 88),Z2366,Z2366⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7293 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4688,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1515 32),Z5704,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,Z7584,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5179,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,Z6066,Z1928,Z1928⟩,⟨(R Z2880 u54 54),Z7021,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3861,Z7753,Z3861,Z3861⟩⟩,⟨⟨Z1088,(R Z5295 u84 84),Z1088,Z1088⟩,⟨(R Z2214 u44 44),Z6210,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),Z7191,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4240 u84 84)⟩,⟨⟨Z1299,Z5452,Z1299,Z1299⟩,⟨(R Z2398 u102 102),Z6440,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),Z7367,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4482 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5514 u90 90),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u108 Z2492 108),Z6495,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3324,Z7454,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z5066 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5810 u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2678,Z6902,Z2678,Z2678⟩,⟨Z3683,(R Z7653 u92 92),Z3683,Z3683⟩⟩,⟨⟨Z940,(R Z5210 u84 84),Z940,Z940⟩,⟨(R u36 Z2035 36),(R (R Z6114 u74 74) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),(R (R Z7089 u74 74) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4126,Z7802,Z4126,Z4126⟩⟩,⟨⟨(R Z1153 u31 31),Z5324,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z7228 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4600 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1468 u31 31),(R (R Z5560 u90 90) u103 103),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7519 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z696,(R Z5102 u90 90),Z696,Z696⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5835 u103 103),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u113 Z2744 113),Z6943,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,Z7690,Z3758,Z3758⟩⟩,⟨⟨Z985,(R (R Z5232 u84 84) u90 90),Z985,Z985⟩,⟨Z2125,(R Z6144 u74 74),Z2125,Z2125⟩,⟨Z2990,(R Z7121 u74 74),Z2990,Z2990⟩,Z4174⟩,⟨⟨(R u32 Z1197 32),(R (R Z5382 u102 102) u103 103),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2354,Z6346,Z2354,Z2354⟩,⟨(R u118 Z3214 118),Z7254,(R u118 Z3214 118),(R u118 Z3214 118)⟩,Z4322⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4648 u103 103),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u32 Z1502 32),(R (R Z5617 u102 102) u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2569 113),Z6580,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7546 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R Z5159 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z6040,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u63 Z2814 63),Z6989,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3827,Z7729,Z3827,Z3827⟩⟩,⟨⟨Z1071,(R (R Z5279 u84 84) u102 102),Z1071,Z1071⟩,⟨Z2156,Z6184,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z7160 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4204 u84 84)⟩,⟨⟨(R Z1286 u90 90),Z5405,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2377,(R Z6398 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z7313 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4362⟩⟩,⟨⟨⟨Z477,Z4700,Z477,Z477⟩,⟨Z1534,(R (R Z5792 u102 102) u103 103),Z1534,Z1534⟩,⟨(R u113 Z2624 113),Z6650,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z7608,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5190,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨(R Z2885 u54 54),(R (R Z7039 u74 74) u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3868,Z7763,Z3868,Z3868⟩⟩,⟨⟨Z1107,(R Z5300 u84 84),Z1107,Z1107⟩,⟨(R u108 Z2269 108),Z6222,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3097 u44 44),Z7199,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4248 u84 84)⟩,⟨⟨Z1303,(R Z5477 u102 102),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6454 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7400 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4418 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4444,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1308,(R Z5486 u103 103),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6464 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7411 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z484,Z4714,Z484,Z484⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5797 u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7635 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z888,(R (R Z5199 u84 84) u102 102),Z888,Z888⟩,⟨(R Z1950 u54 54),Z6088,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2897 118),(R Z7046 u74 74),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3876,Z7775,Z3876,Z3876⟩⟩,⟨⟨(R u118 Z1112 118),(R Z5309 u84 84),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6242,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3114 108),(R Z7211 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4257 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1399 32),(R Z5529 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2514 49),Z6510,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R (R Z7502 u88 88) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z669,Z5073,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6908,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3706,(R Z7663 u92 92),Z3706,Z3706⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5219 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2044,(R (R Z6124 u74 74) u92 92),Z2044,Z2044⟩,⟨(R u113 Z2956 113),(R Z7097 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4136 u90 90),Z7827,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩,⟨⟨Z1174,(R (R Z5331 u90 90) u102 102),Z1174,Z1174⟩,⟨Z2342,(R Z6304 u92 92),Z2342,Z2342⟩,⟨Z3175,(R Z7237 u92 92),Z3175,Z3175⟩,Z4296⟩⟩,⟨⟨⟨Z267,(R Z4610 u102 102),Z267,Z267⟩,⟨Z1480,(R Z5570 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6554,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7527 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5111 u90 90),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5848,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u118 Z2790 118),(R Z6952 u88 88),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3763,Z7702,Z3763,Z3763⟩⟩,⟨⟨Z1031,(R Z5240 u84 84),Z1031,Z1031⟩,⟨Z2135,(R Z6158 u74 74),Z2135,Z2135⟩,⟨Z3003,(R Z7131 u74 74),Z3003,Z3003⟩,Z4186⟩,⟨⟨Z1247,(R Z5387 u102 102),Z1247,Z1247⟩,⟨Z2359,(R Z6362 u88 88),Z2359,Z2359⟩,⟨Z3222,Z7265,Z3222,Z3222⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4664,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1507,Z5650,Z1507,Z1507⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6600,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3557,(R Z7556 u88 88),Z3557,Z3557⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R Z5164 u102 102),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1879,(R Z6054 u92 92),Z1879,Z1879⟩,⟨(R u127 Z2841 127),Z7000,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3832,Z7740,Z3832,Z3832⟩⟩,⟨⟨Z1077,(R (R Z5284 u84 84) u102 102),Z1077,Z1077⟩,⟨Z2168,Z6194,Z2168,Z2168⟩,⟨(R u127 Z3056 127),(R Z7174 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4224 u84 84) u103 103)⟩,⟨⟨Z1292,(R (R Z5422 u90 90) u102 102),Z1292,Z1292⟩,⟨Z2386,Z6411,Z2386,Z2386⟩,⟨(R u127 Z3256 127),(R Z7333 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4376 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,Z5501,Z1355,Z1355⟩,⟨Z2469,(R Z6472 u92 92),Z2469,Z2469⟩,⟨(R u127 Z3292 127),Z7434,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),Z6690,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3641,(R Z7643 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5203 u84 84),Z917,Z917⟩,⟨Z1999,Z6100,Z1999,Z1999⟩,⟨(R u49 Z2917 49),(R Z7071 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3881,Z7784,Z3881,Z3881⟩⟩,⟨⟨(R u118 Z1122 118),Z5315,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6254,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3128 63),Z7216,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4504,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1409,(R (R Z5552 u90 90) u102 102),Z1409,Z1409⟩,⟨(R u113 Z2526 113),Z6524,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R Z7506 u88 88) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z684,Z5081,Z684,Z684⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5825 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),Z6914,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3722,(R Z7670 u92 92),Z3722,Z3722⟩⟩,⟨⟨Z972,(R (R Z5223 u84 84) u90 90),Z972,Z972⟩,⟨Z2083,(R Z6131 u74 74),Z2083,Z2083⟩,⟨Z2966,(R Z7106 u74 74),Z2966,Z2966⟩,⟨Z4144,Z7839,Z4144,Z4144⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5335 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨(R Z3199 u54 54),Z7241,(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4306⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4624 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1494,(R Z5575 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6559,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7532 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5125,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u36 Z1819 36),Z5869,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6972 u92 92),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3773,Z7711,Z3773,Z3773⟩⟩,⟨⟨Z1045,(R Z5245 u84 84),Z1045,Z1045⟩,⟨Z2143,(R Z6168 u74 74),Z2143,Z2143⟩,⟨(R Z3014 u90 90),(R Z7139 u74 74),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4191 u84 84)⟩,⟨⟨Z1273,(R Z5394 u103 103),Z1273,Z1273⟩,⟨Z2363,(R Z6372 u88 88),Z2363,Z2363⟩,⟨(R u63 Z3234 63),Z7277,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4678,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1512 32),(R Z5679 u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3574,(R Z7571 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5176,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z6062,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z7015,Z2859,Z2859⟩,⟨Z3854,Z7745,Z3854,Z3854⟩⟩,⟨⟨Z1082,(R (R Z5290 u84 84) u103 103),Z1082,Z1082⟩,⟨(R Z2187 u74 74),Z6202,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u127 Z3063 127),Z7185,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4234 u84 84)⟩,⟨⟨Z1296,(R Z5430 u90 90),Z1296,Z1296⟩,⟨(R Z2395 u102 102),Z6428,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7342 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4468,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1382,Z5508,Z1382,Z1382⟩,⟨Z2478,(R Z6490 u92 92),Z2478,Z2478⟩,⟨(R Z3316 u96 96),Z7441,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5059 u84 84) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1623 32),(R Z5807 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u36 Z2666 36),Z6707,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3672,(R Z7648 u92 92),Z3672,Z3672⟩⟩,⟨⟨Z934,(R Z5207 u84 84),Z934,Z934⟩,⟨(R u36 Z2031 36),(R Z6108 u74 74),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2932 49),(R (R Z7086 u74 74) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3954,Z7797,Z3954,Z3954⟩⟩,⟨⟨Z1133,Z5321,Z1133,Z1133⟩,⟨Z2303,Z6268,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z7224,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4590 u102 102) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1456,(R (R Z5556 u90 90) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z6535,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z7513 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z691,Z5098,Z691,Z691⟩,⟨Z1737,(R Z5832 u103 103),Z1737,Z1737⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6937,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3739,(R Z7682 u92 92),Z3739,Z3739⟩⟩,⟨⟨Z979,(R (R Z5229 u84 84) u90 90),Z979,Z979⟩,⟨Z2108,(R Z6138 u74 74),Z2108,Z2108⟩,⟨Z2981,(R (R Z7112 u74 74) u92 92),Z2981,Z2981⟩,Z4164⟩,⟨⟨Z1189,Z5345,Z1189,Z1189⟩,⟨Z2351,Z6328,Z2351,Z2351⟩,⟨(R u118 Z3208 118),Z7248,(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R Z4316 u90 90)⟩⟩,⟨⟨⟨Z300,(R Z4636 u103 103),Z300,Z300⟩,⟨Z1499,(R Z5584 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3519,(R Z7539 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z731 15),Z5137,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6030 u74 74),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6982,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3797,Z7717,Z3797,Z3797⟩⟩,⟨⟨Z1057,(R Z5256 u84 84),Z1057,Z1057⟩,⟨Z2153,(R Z6178 u88 88),Z2153,Z2153⟩,⟨Z3018,(R Z7151 u74 74),Z3018,Z3018⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R Z1282 u90 90),Z5400,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,(R Z6388 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7307 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1516 32),(R (R Z5789 u102 102) u103 103),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2621 113),Z6632,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3593,Z7587,Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5182,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1929,Z6068,Z1929,Z1929⟩,⟨(R Z2882 u54 54),Z7026,(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3863,Z7755,Z3863,Z3863⟩⟩,⟨⟨Z1090,(R Z5296 u84 84),Z1090,Z1090⟩,⟨(R u108 Z2217 108),Z6212,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),Z7192,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4242 u84 84)⟩,⟨⟨Z1300,Z5453,Z1300,Z1300⟩,⟨(R Z2399 u102 102),Z6446,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3264,Z7370,Z3264,Z3264⟩,(R Z4412 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4484 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1393 u75 75),(R Z5519 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2504 u80 80),Z6496,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3325,Z7471,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R Z5069 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5811 u102 102),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2684,(R Z6903 u88 88),Z2684,Z2684⟩,⟨Z3684,(R Z7654 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z941,(R (R Z5213 u84 84) u102 102),Z941,Z941⟩,⟨(R u36 Z2036 36),(R (R Z6116 u74 74) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),(R (R Z7091 u74 74) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4128,Z7807,Z4128,Z4128⟩⟩,⟨⟨(R Z1154 u31 31),Z5325,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2326,Z6290,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z7229 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4602 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1470 u31 31),(R (R Z5562 u90 90) u103 103),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2534 113),Z6544,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7522 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z697,(R Z5103 u90 90),Z697,Z697⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6948 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,Z7693,Z3759,Z3759⟩⟩,⟨⟨Z988,(R (R Z5233 u84 84) u90 90),Z988,Z988⟩,⟨Z2130,(R Z6146 u74 74),Z2130,Z2130⟩,⟨Z2991,(R Z7127 u74 74),Z2991,Z2991⟩,Z4176⟩,⟨⟨(R u32 Z1200 32),(R Z5383 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2355,(R Z6350 u88 88),Z2355,Z2355⟩,⟨(R u118 Z3217 118),Z7256,(R u118 Z3217 118),(R u118 Z3217 118)⟩,Z4324⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4652,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u32 Z1503 32),(R Z5621 u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2570 113),Z6588,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3539,(R Z7548 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z749 79),(R Z5160 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6992,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3828,Z7734,Z3828,Z3828⟩⟩,⟨⟨Z1072,(R (R Z5280 u84 84) u102 102),Z1072,Z1072⟩,⟨(R Z2157 u44 44),(R Z6186 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3045 127),(R Z7162 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4206 u84 84)⟩,⟨⟨Z1287,Z5412,Z1287,Z1287⟩,⟨Z2378,(R Z6404 u92 92),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z7317 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4366⟩⟩,⟨⟨⟨Z478,Z4704,Z478,Z478⟩,⟨Z1535,(R (R Z5793 u102 102) u103 103),Z1535,Z1535⟩,⟨(R u113 Z2632 113),Z6652,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7614,Z3615,Z3615⟩⟩,⟨⟨Z864,(R Z5193 u84 84),Z864,Z864⟩,⟨Z1937,Z6079,Z1937,Z1937⟩,⟨(R u118 Z2886 118),(R (R Z7041 u74 74) u92 92),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3869,Z7765,Z3869,Z3869⟩⟩,⟨⟨Z1108,(R Z5301 u84 84),Z1108,Z1108⟩,⟨(R u108 Z2271 108),Z6224,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3100 108),(R (R Z7203 u88 88) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4250 u84 84)⟩,⟨⟨Z1304,(R Z5478 u102 102),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6455 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7401 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩,(R Z4420 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4448,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6466 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7412,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4716,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5798 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,⟨Z3620,(R Z7636 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z889,(R (R Z5200 u84 84) u103 103),Z889,Z889⟩,⟨Z1978,Z6091,Z1978,Z1978⟩,⟨(R u118 Z2899 118),(R Z7050 u74 74),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3878,Z7776,Z3878,Z3878⟩⟩,⟨⟨Z1119,(R Z5310 u84 84),Z1119,Z1119⟩,⟨(R u108 Z2280 108),Z6244,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3119 u92 92),(R Z7212 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1401 32),(R Z5530 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3376,(R (R Z7503 u88 88) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z671,(R Z5074 u90 90),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5819 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6909,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3710,(R Z7664 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5220 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u36 Z2047 36),(R Z6126 u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2958 113),(R Z7098 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4138,Z7829,Z4138,Z4138⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z5332 u90 90) u103 103),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6306,Z2343,Z2343⟩,⟨Z3177,Z7238,Z3177,Z3177⟩,Z4298⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4612 u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1481,(R Z5571 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2539 113),Z6555,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,(R Z7528 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5112 u90 90),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5850,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u118 Z2792 118),(R Z6955 u88 88),(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3764,Z7705,Z3764,Z3764⟩⟩,⟨⟨Z1032,(R Z5241 u84 84),Z1032,Z1032⟩,⟨Z2136,(R Z6159 u74 74),Z2136,Z2136⟩,⟨Z3008,(R Z7133 u74 74),Z3008,Z3008⟩,Z4188⟩,⟨⟨Z1248,(R Z5388 u102 102),Z1248,Z1248⟩,⟨Z2360,(R Z6363 u88 88),Z2360,Z2360⟩,⟨(R u118 Z3223 118),Z7268,(R u118 Z3223 118),(R u118 Z3223 118)⟩,Z4342⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4668,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1508,(R (R Z5672 u102 102) u103 103),Z1508,Z1508⟩,⟨(R u113 Z2575 113),Z6604,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3559,(R Z7561 u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5167 u103 103),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6056 u92 92),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z2847 127),Z7008,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,Z7741,Z3842,Z3842⟩⟩,⟨⟨Z1078,(R (R Z5285 u84 84) u103 103),Z1078,Z1078⟩,⟨(R u108 Z2173 108),Z6195,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3057 127),(R Z7176 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4226 u84 84)⟩,⟨⟨Z1293,(R Z5424 u90 90),Z1293,Z1293⟩,⟨Z2387,Z6416,Z2387,Z2387⟩,⟨(R u127 Z3257 127),(R Z7334 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4388 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4456,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1356,Z5503,Z1356,Z1356⟩,⟨(R Z2475 u44 44),(R Z6482 u92 92),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3293 127),Z7435,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4732,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2657 36),Z6692,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3654,(R Z7644 u92 92),Z3654,Z3654⟩⟩,⟨⟨Z922,(R Z5204 u84 84),Z922,Z922⟩,⟨Z2001,(R Z6102 u74 74),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R (R (R Z7083 u74 74) u88 88) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3882,Z7786,Z3882,Z3882⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5318 u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6255,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3140 63),Z7217,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4508,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1412 32),(R (R Z5553 u90 90) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2527 113),Z6530,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R Z7509 u88 88) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5088 u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5826 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6932 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,(R Z7672 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z974,(R (R (R Z5226 u84 84) u90 90) u102 102),Z974,Z974⟩,⟨Z2084,(R Z6132 u74 74),Z2084,Z2084⟩,⟨Z2968,(R (R Z7107 u74 74) u92 92),Z2968,Z2968⟩,⟨(R Z4154 u102 102),Z7841,(R Z4154 u102 102),(R Z4154 u102 102)⟩⟩,⟨⟨Z1181,(R Z5336 u90 90),Z1181,Z1181⟩,⟨Z2348,Z6320,Z2348,Z2348⟩,⟨Z3200,Z7244,Z3200,Z3200⟩,Z4308⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4628 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1495,(R Z5579 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6560,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,(R Z7535 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z726 15),(R Z5129 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1821 36),Z5879,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 Z2801 118),(R Z6974 u92 92),(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3774,Z7712,Z3774,Z3774⟩⟩,⟨⟨Z1046,(R (R Z5249 u84 84) u102 102),Z1046,Z1046⟩,⟨Z2144,Z6170,Z2144,Z2144⟩,⟨(R Z3015 u90 90),(R Z7141 u74 74),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4192 u84 84)⟩,⟨⟨Z1274,Z5397,Z1274,Z1274⟩,⟨Z2364,(R Z6374 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7280,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4680,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1513 32),Z5688,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2597 49),Z6620,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7575 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5177,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1925,Z6063,Z1925,Z1925⟩,⟨Z2866,Z7016,Z2866,Z2866⟩,⟨Z3858,Z7747,Z3858,Z3858⟩⟩,⟨⟨Z1084,(R Z5292 u84 84),Z1084,Z1084⟩,⟨Z2203,Z6204,Z2203,Z2203⟩,⟨Z3071,(R Z7188 u88 88),Z3071,Z3071⟩,(R Z4236 u84 84)⟩,⟨⟨Z1297,Z5436,Z1297,Z1297⟩,⟨(R Z2396 u102 102),Z6434,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3261 127),Z7345,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4478 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5509 u90 90),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2479 u44 44),(R Z6492 u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,Z7446,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R Z5060 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1624 32),(R Z5808 u102 102),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u36 Z2667 36),Z6708,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3680,(R Z7649 u92 92),Z3680,Z3680⟩⟩,⟨⟨Z935,(R (R Z5208 u84 84) u90 90),Z935,Z935⟩,⟨Z2032,(R Z6110 u74 74),Z2032,Z2032⟩,⟨(R u113 Z2940 113),(R (R Z7087 u74 74) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z4122 u84 84),Z7799,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z1141,Z5322,Z1141,Z1141⟩,⟨Z2312,Z6272,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z7226,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4282 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4592 u102 102) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1464,(R (R Z5557 u90 90) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6536,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7514 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z694,Z5099,Z694,Z694⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R Z5833 u103 103),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6939,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3741,Z7688,Z3741,Z3741⟩⟩,⟨⟨Z981,(R (R Z5230 u84 84) u90 90),Z981,Z981⟩,⟨Z2110,(R Z6140 u74 74),Z2110,Z2110⟩,⟨Z2984,(R (R Z7115 u74 74) u92 92),Z2984,Z2984⟩,Z4168⟩,⟨⟨(R u32 Z1191 32),Z5350,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2352,Z6334,Z2352,Z2352⟩,⟨(R u118 Z3211 118),Z7249,(R u118 Z3211 118),(R u118 Z3211 118)⟩,Z4318⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z4640 u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1500,(R Z5586 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,(R Z7542 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5157 u102 102) u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),(R Z6032 u74 74),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6983,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3823,Z7719,Z3823,Z3823⟩⟩,⟨⟨Z1063,(R (R (R Z5277 u84 84) u102 102) u103 103),Z1063,Z1063⟩,⟨Z2154,(R Z6180 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z7157 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R Z1283 u90 90),Z5401,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2368,(R Z6390 u88 88),Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R (R Z7308 u88 88) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4358⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u75 75),Z4694,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1517,(R (R Z5790 u102 102) u103 103),Z1517,Z1517⟩,⟨(R u113 Z2622 113),Z6640,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,Z7596,Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5183,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨(R Z2883 u54 54),Z7031,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3864,Z7756,Z3864,Z3864⟩⟩,⟨⟨Z1093,(R Z5297 u84 84),Z1093,Z1093⟩,⟨(R u108 Z2223 108),Z6218,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),Z7193,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4244 u84 84)⟩,⟨⟨Z1301,(R (R Z5473 u102 102) u103 103),Z1301,Z1301⟩,⟨(R Z2400 u102 102),Z6448,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3265 63),Z7379,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4414 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4486,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1395 32),(R (R Z5523 u90 90) u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2509 49),Z6500,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R (R Z7489 u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z5070 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5812 u102 102),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2694 u100 100),(R Z6905 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3686,(R Z7657 u92 92),Z3686,Z3686⟩⟩,⟨⟨Z961,(R (R Z5214 u84 84) u103 103),Z961,Z961⟩,⟨Z2038,(R Z6118 u74 74),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R Z7092 u74 74) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4130,Z7812,Z4130,Z4130⟩⟩,⟨⟨(R Z1155 u31 31),Z5326,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2327,Z6292,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z7231 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4604 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1471 u31 31),(R (R Z5563 u90 90) u103 103),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2535 113),Z6546,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z7523 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z705,(R (R Z5106 u90 90) u102 102),Z705,Z705⟩,⟨(R u36 Z1770 36),Z5839,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 Z2781 118),(R Z6949 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3760,Z7694,Z3760,Z3760⟩⟩,⟨⟨(R Z995 u4 4),(R (R Z5234 u84 84) u90 90),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2131,(R Z6148 u74 74),Z2131,Z2131⟩,⟨Z2992,(R Z7128 u74 74),Z2992,Z2992⟩,Z4178⟩,⟨⟨(R Z1205 u8 8),(R Z5384 u102 102),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2356,(R (R Z6354 u88 88) u92 92),Z2356,Z2356⟩,⟨(R u118 Z3218 118),Z7258,(R u118 Z3218 118),(R u118 Z3218 118)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4656,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u32 Z1504 32),(R Z5623 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2571 113),Z6591,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3547,(R Z7549 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),(R Z5161 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z6046 u88 88),Z1873,Z1873⟩,⟨(R u63 Z2826 63),Z6994,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3829,Z7735,Z3829,Z3829⟩⟩,⟨⟨Z1074,(R (R Z5281 u84 84) u102 102),Z1074,Z1074⟩,⟨(R Z2158 u44 44),(R Z6188 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3049 127),(R Z7167 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4208 u84 84)⟩,⟨⟨Z1289,Z5415,Z1289,Z1289⟩,⟨Z2380,Z6406,Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7320 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4368⟩⟩,⟨⟨⟨(R Z480 u12 12),Z4708,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1536,(R (R Z5794 u102 102) u103 103),Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z6658,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7631,Z3616,Z3616⟩⟩,⟨⟨Z875,(R (R Z5194 u84 84) u90 90),Z875,Z875⟩,⟨Z1939,Z6080,Z1939,Z1939⟩,⟨(R u118 Z2888 118),(R Z7042 u74 74),(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3873,Z7767,Z3873,Z3873⟩⟩,⟨⟨(R u118 Z1109 118),(R Z5303 u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6230,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3105 108),(R Z7204 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4252 u84 84)⟩,⟨⟨Z1305,(R Z5479 u102 102),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6456 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7404 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4434 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1343,Z5491,Z1343,Z1343⟩,⟨Z2454,(R Z6468 u92 92),Z2454,Z2454⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7423 u92 92),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4720,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1550 u96 96),(R Z5799 u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2647,Z6670,Z2647,Z2647⟩,⟨Z3632,(R Z7640 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5201 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1983,Z6092,Z1983,Z1983⟩,⟨(R Z2910 u88 88),(R Z7052 u74 74),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3879,Z7781,Z3879,Z3879⟩⟩,⟨⟨(R u118 Z1120 118),(R Z5313 u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6246 u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3124,(R Z7214 u88 88),Z3124,Z3124⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z194,Z4500,Z194,Z194⟩,⟨(R u32 Z1405 32),(R Z5531 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7504 u88 88) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z677,Z5076,Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6910,Z2700,Z2700⟩,⟨Z3718,(R Z7667 u92 92),Z3718,Z3718⟩⟩,⟨⟨(R Z969 u67 67),(R Z5221 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u72 Z2076 72),(R Z6128 u74 74),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2961,(R Z7100 u74 74),Z2961,Z2961⟩,⟨Z4140,Z7831,Z4140,Z4140⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5333 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6308,Z2344,Z2344⟩,⟨Z3196,Z7239,Z3196,Z3196⟩,Z4300⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4616 u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1490,(R Z5572 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6556,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z7530 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5113 u90 90),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5853,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u118 Z2794 118),(R Z6956 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3765,Z7706,Z3765,Z3765⟩⟩,⟨⟨Z1037,(R Z5243 u84 84),Z1037,Z1037⟩,⟨Z2141,(R Z6160 u74 74),Z2141,Z2141⟩,⟨Z3012,(R Z7134 u74 74),Z3012,Z3012⟩,(R Z4189 u84 84)⟩,⟨⟨Z1259,(R Z5390 u103 103),Z1259,Z1259⟩,⟨Z2361,(R Z6364 u88 88),Z2361,Z2361⟩,⟨Z3226,Z7274,Z3226,Z3226⟩,Z4344⟩⟩,⟨⟨⟨Z406,Z4672,Z406,Z406⟩,⟨Z1510,(R Z5675 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z6608,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3560,(R Z7563 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z762 15),Z5173,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6058,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 Z2850 127),Z7010,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3847,Z7742,Z3847,Z3847⟩⟩,⟨⟨Z1079,(R (R Z5288 u84 84) u103 103),Z1079,Z1079⟩,⟨(R u108 Z2174 108),Z6196,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3061 127),Z7177,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4228 u84 84)⟩,⟨⟨Z1294,(R Z5428 u90 90),Z1294,Z1294⟩,⟨Z2390,Z6424,Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R Z7336 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4392 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u31 31),Z5504,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2476 u44 44),(R Z6483 u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3295 127),Z7436,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5057 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6698,Z2658,Z2658⟩,⟨Z3656,(R Z7645 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z925,(R Z5205 u84 84),Z925,Z925⟩,⟨Z2002,(R Z6104 u74 74),Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R (R Z7084 u74 74) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3885,Z7793,Z3885,Z3885⟩⟩,⟨⟨Z1129,(R Z5319 u103 103),Z1129,Z1129⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨Z3149,Z7218,Z3149,Z3149⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4510,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R (R Z5554 u90 90) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6532,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z7511 u88 88) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z689,Z5090,Z689,Z689⟩,⟨Z1712,(R Z5827 u103 103),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6935,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3735,(R Z7675 u92 92),Z3735,Z3735⟩⟩,⟨⟨Z975,(R (R (R Z5227 u84 84) u90 90) u103 103),Z975,Z975⟩,⟨Z2104,(R Z6134 u74 74),Z2104,Z2104⟩,⟨Z2977,(R (R Z7108 u74 74) u92 92),Z2977,Z2977⟩,⟨(R Z4156 u102 102),Z7850,(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩,⟨⟨(R u32 Z1184 32),(R Z5338 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2349,Z6322,Z2349,Z2349⟩,⟨(R Z3201 u54 54),Z7245,(R Z3201 u54 54),(R Z3201 u54 54)⟩,Z4310⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4632 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1496,(R Z5581 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2545 49),Z6566,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3510,(R Z7536 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z727 15),Z5134,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1824 36),Z5915,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R Z2802 u102 102) 118),(R Z6975 u92 92),(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3793,Z7714,Z3793,Z3793⟩⟩,⟨⟨Z1051,(R Z5251 u84 84),Z1051,Z1051⟩,⟨Z2145,Z6172,Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R Z7144 u74 74),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4194 u84 84)⟩,⟨⟨Z1277,Z5398,Z1277,Z1277⟩,⟨Z2365,(R Z6376 u88 88),Z2365,Z2365⟩,⟨(R u63 Z3238 63),Z7291,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4684,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1514 32),Z5691,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2598 49),Z6626,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7577 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5178,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1926,Z6064,Z1926,Z1926⟩,⟨Z2878,Z7019,Z2878,Z2878⟩,⟨Z3860,Z7751,Z3860,Z3860⟩⟩,⟨⟨Z1087,(R Z5294 u84 84),Z1087,Z1087⟩,⟨(R Z2212 u44 44),Z6208,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R Z7190 u92 92),Z3086,Z3086⟩,(R Z4238 u84 84)⟩,⟨⟨Z1298,Z5447,Z1298,Z1298⟩,⟨Z2397,Z6436,Z2397,Z2397⟩,⟨(R u127 Z3262 127),Z7359,(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4408 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4480 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5512 u90 90) u102 102),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u108 Z2491 108),Z6494,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3320,Z7449,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5064 u84 84) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5809 u102 102),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2669,(R (R Z6887 u74 74) u88 88),Z2669,Z2669⟩,⟨Z3682,(R Z7651 u92 92),Z3682,Z3682⟩⟩,⟨⟨Z939,(R Z5209 u84 84),Z939,Z939⟩,⟨Z2033,(R Z6112 u74 74),Z2033,Z2033⟩,⟨(R u113 Z2943 113),(R (R Z7088 u74 74) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4124 u84 84),Z7800,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z1142,Z5323,Z1142,Z1142⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7227 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4596 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1465,(R (R Z5559 u90 90) u103 103),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6538,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7515 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z695,Z5101,Z695,Z695⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R Z5834 u103 103),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6942,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,Z7689,Z3756,Z3756⟩⟩,⟨⟨Z983,(R (R Z5231 u84 84) u90 90),Z983,Z983⟩,⟨Z2116,(R Z6142 u74 74),Z2116,Z2116⟩,⟨Z2989,(R (R Z7117 u74 74) u92 92),Z2989,Z2989⟩,Z4172⟩,⟨⟨(R u32 Z1193 32),Z5356,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2353,Z6336,Z2353,Z2353⟩,⟨(R u118 Z3212 118),Z7250,(R u118 Z3212 118),(R u118 Z3212 118)⟩,Z4320⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4644 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1501 32),Z5591,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6576,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3531,(R Z7543 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5158 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z6034,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨Z2806,Z6988,Z2806,Z2806⟩,⟨Z3826,Z7722,Z3826,Z3826⟩⟩,⟨⟨Z1070,(R (R Z5278 u84 84) u102 102),Z1070,Z1070⟩,⟨Z2155,Z6182,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7159 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4202 u84 84)⟩,⟨⟨(R Z1285 u90 90),Z5402,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2375,(R Z6392 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3250 127),(R Z7309 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4360⟩⟩,⟨⟨⟨Z466,Z4696,Z466,Z466⟩,⟨Z1519,(R (R Z5791 u102 102) u103 103),Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z6644,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z7604,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,Z6076,Z1933,Z1933⟩,⟨Z2884,Z7033,Z2884,Z2884⟩,⟨Z3866,Z7758,Z3866,Z3866⟩⟩,⟨⟨(R Z1102 u54 54),(R Z5299 u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2241 u75 75),Z6220,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3096 u44 44),Z7195,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4246 u84 84)⟩,⟨⟨Z1302,(R Z5476 u102 102),Z1302,Z1302⟩,⟨Z2401,(R Z6452 u92 92),Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z7380,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4416 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1396,(R Z5525 u90 90),Z1396,Z1396⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3335,(R Z7490 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z659 79),(R Z5071 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5813 u102 102),Z1659,Z1659⟩,⟨(R (R Z2696 u84 84) u100 100),Z6906,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3688,(R Z7659 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5215 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u36 Z2041 36),(R Z6120 u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2953 113),(R (R Z7094 u74 74) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4132,Z7814,Z4132,Z4132⟩⟩,⟨⟨Z1167,(R Z5327 u90 90),Z1167,Z1167⟩,⟨Z2329,(R Z6294 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z7232 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4606 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1478,(R (R Z5564 u90 90) u103 103),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z6547,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7524 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z707,(R Z5108 u90 90),Z707,Z707⟩,⟨(R u36 Z1771 36),Z5840,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u118 Z2783 118),(R Z6950 u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3761,Z7696,Z3761,Z3761⟩⟩,⟨⟨Z1023,(R Z5235 u84 84),Z1023,Z1023⟩,⟨Z2133,(R Z6154 u74 74),Z2133,Z2133⟩,⟨Z2994,(R Z7129 u74 74),Z2994,Z2994⟩,Z4180⟩,⟨⟨Z1235,(R Z5385 u102 102),Z1235,Z1235⟩,⟨Z2357,(R Z6358 u88 88),Z2357,Z2357⟩,⟨(R u118 Z3220 118),Z7262,(R u118 Z3220 118),(R u118 Z3220 118)⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4658,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1505,Z5636,Z1505,Z1505⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6592,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3553,(R Z7553 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z754 79),(R Z5162 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1874,Z6050,Z1874,Z1874⟩,⟨(R u127 Z2834 127),Z6995,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3830,Z7737,Z3830,Z3830⟩⟩,⟨⟨Z1075,(R (R Z5282 u84 84) u102 102),Z1075,Z1075⟩,⟨(R u108 Z2163 108),Z6190,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R Z7169 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨Z1290,(R Z5418 u90 90),Z1290,Z1290⟩,⟨Z2381,Z6408,Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z7321,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R Z481 u12 12),Z4710,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1546,(R (R Z5795 u102 102) u103 103),Z1546,Z1546⟩,⟨(R u113 Z2634 113),Z6660,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,(R Z7633 u92 92),Z3617,Z3617⟩⟩,⟨⟨Z885,(R Z5195 u84 84),Z885,Z885⟩,⟨Z1942,Z6086,Z1942,Z1942⟩,⟨Z2891,(R Z7043 u74 74),Z2891,Z2891⟩,⟨Z3874,Z7770,Z3874,Z3874⟩⟩,⟨⟨Z1110,(R Z5307 u84 84),Z1110,Z1110⟩,⟨(R u108 Z2274 108),Z6232,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3109 108),(R Z7205 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4254⟩,⟨⟨Z1306,(R Z5484 u103 103),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6458 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7407 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4436 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24454 ok24454)
