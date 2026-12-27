import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s31929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 120952453529648) (lf 57349)) (node (lf 6509830173) (lf 981901280086278228) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 954863182198407222) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 122609506746448) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3408241) (lf 936859786321461322) (lf 5033517067)) (node (lf 11342758024) (lf 9150404794865009737744) (lf 11342758024) (lf 11342758024)) (node (lf 62127843385361) (lf 117655261069384) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 1098953083654012936) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 837759151358033948) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443138197) (lf 927827290380369948) (lf 16443138197) (lf 16443138197)) (node (lf 1843415) (lf 666609717040283660) (lf 1843415) (lf 1843415)) (node (lf 16846315739) (lf 990868890009927692) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 107214598111286) (lf 10537361555) (lf 10537361555)) (node (lf 1581245) (lf 1134999473396187176) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 105014500917286) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 3758489636) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3490121) (lf 1044949469739221040) (lf 1597579)) (node (lf 352291) (lf 1008926174237950042) (lf 352291) (lf 352291)) (node (lf 6241787979) (lf 102262098165818) (lf 6241787979) (lf 6241787979)) (node (lf 1117020816129425576) (lf 1004423676470984774) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1946296333) (lf 3539321) (lf 8117513257211776352326) (lf 1946296333)) (node (lf 12684976269) (lf 1116971880478736400) (lf 12684976269) (lf 12684976269)) (node (lf 102158438002440724053245970) (lf 9298122896727891165262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 107761266786312) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 909832137485139980) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598973) (lf 9002947933666353479692) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569869) (lf 927848738104918074) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 9298140890235679752232) (lf 1564855) (lf 1564855)) (node (lf 15101304993) (lf 107764958707754) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 936859778536783908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 115461874925624) (lf 882786900221427845)) (node (lf 127005338443943) (lf 6198808649475800924176) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 1135012667535720512) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 1098993765584724050) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 9298275985030361579536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 8560226073697495678984) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220741) (lf 1008898686447255592) (lf 1220741) (lf 1220741)) (node (lf 33539064487979) (lf 6863008542915004121128) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 122608701046804) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 891794094777892884) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 963875884313002048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 7600923345159537033262) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 114355585286192) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 891803990382477350) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 990899682778251324) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 9150341744470226436112) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 1116998268758130752) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 666607514057605128) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 963877532305375248) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124835161333678120) (lf 7822203199355556839452) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134704470204565) (lf 74773166424072) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130805) (lf 945832893064970252) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 864783492264230952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 103360468844580) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105473) (lf 9002902902068126203924) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 123156241842248) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 954858786031042606) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443580645) (lf 122608834625592) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 936842186350526506) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 111063828348976) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 116559172206676) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 1135007169977581622) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 120959433171036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3506545) (lf 945870284111102032) (lf 13624254603)) (node (lf 127554691580040) (lf 864770298124697616) (lf 127554691580040) (lf 127554691580040)) (node (lf 15034097870) (lf 119854284357704) (lf 15034097870) (lf 15034097870)) (node (lf 16309182643) (lf 7674593206973476683784) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 89620667236380) (lf 1204243) (lf 1204243)) (node (lf 134153036513428) (lf 1008892084880998428) (lf 134153036513428) (lf 134153036513428)) (node (lf 2040021) (lf 747674510333100044) (lf 2040021) (lf 2040021)) (node (lf 16846119099) (lf 7674692288364302270476) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472861) (lf 7896161319033439420456) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 1004406082137194534) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 120952453464100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3391821) (lf 1098999263142838320) (lf 872488965)) (node (lf 1466531) (lf 1117012567442522202) (lf 1466531) (lf 1466531)) (node (lf 182525104881738) (lf 9150539925943575281722) (lf 182525104881738) (lf 182525104881738)) (node (lf 136355080077480) (lf 1004417079669555274) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10537246859) (lf 3375485) (lf 8560226109981379395658) (lf 10537246859)) (node (lf 12617859212) (lf 9150512881256066826256) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 8265123246295321624660) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 882808890184925192) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 878301994170105896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974220161190) (lf 1116978477548830748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003407790235) (lf 1004423672578670604) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050813) (lf 81367618846740) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35737953509409) (lf 1116985074618597416) (lf 35737953509409) (lf 35737953509409)) (node (lf 843877) (lf 1044940128319766570) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1044949469739221028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 990900775847247928) (lf 2617368583)) (node (lf 127005875298439) (lf 702640711539064848) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532717255) (lf 9150512907644345892928) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913350884) (lf 1044957723861254236) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 7084306414808068325404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 9298167939321234718810) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 9003001974662858768392) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 1116985077504344104) (lf 14295474325) (lf 14295474325)) (node (lf 94902964506261946789871642) (lf 7896026211044618059816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 1044916484390191124) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 1008913531800387648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 864786793483468846) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 127550328922160) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 107763280052262) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 8117477222917199183932) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 7084333429808762830864) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 981897974504865864) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323012656) (lf 7453151213295266594824) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429028706310520840) (lf 1008913528579162128) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12550856883) (lf 819740898920677404) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 107761267105800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 76969572433932) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237141) (lf 981880387217866798) (lf 1237141) (lf 1237141)) (node (lf 68723570860061) (lf 8043645199630836695080) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 108864469516324) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067521) (lf 8117504222524730900500) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 136352529055816) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 1008901981559586862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 122608701374524) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 891820489767960618) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 127556503011376) (lf 1335429)) (node (lf 1319057) (lf 1135023667417153620) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 9298113876334496874550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129453998121) (lf 127558315704424) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624369291) (lf 3309941) (lf 990907379896516690) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 864770300809052176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751184) (lf 1135030259721961544) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724936103172250681444) (lf 9002776794681489833992) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 927827292662120476) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 76972189679628) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619420) (lf 936856484028481548) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 107214598438966) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 9150539916047970631720) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 891817740720455718) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 120952453529636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 1044942877635706930) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 1117015865977405536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 1135009369001164858) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 1044957722653294666) (lf 8255266859) (lf 8255266859))) (node (node (lf 702640716170477700) (lf 3539325) (lf 9002956978249003581520) (lf 702640716170477700)) (node (lf 25841409253391) (lf 8265105194513416765456) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 9150593983432754987092) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 936856483760046088) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521843716) (lf 878307491728326696) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35737953558569) (lf 7084333443002902364200) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 1098955282677751820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980353213) (lf 1044916484390027284) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386186381) (lf 1116999922454822970) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 7084369475098456277038) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942183) (lf 105015977410608) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 1044956066809085988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 990907372917112888) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 9150539929242110165056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 5460866824533992112136) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 13892968591) (lf 13892968591)) (node (lf 35737416622097) (lf 7895963154052764991516) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832804037) (lf 13154902111) (lf 14832804037) (lf 14832804037)) (node (lf 66528440295481) (lf 6936642381429482881036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838659591) (lf 819750800632234030) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124557991190806554) (lf 9297978760649094119464) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 1004423673115541524) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 8117414150532183326740) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1116999922857476160) (lf 778273) (lf 778273)) (node (lf 116561454579844) (lf 1008901980485648430) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 7674692302657953431590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342520455) (lf 3162467) (lf 8117513251714218213436) (lf 11342520455)) (node (lf 31338833158153) (lf 8264925050528321617936) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223433) (lf 1135020364117164104) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 74770012209160) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 1134996725959720976) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 837755297430192156) (lf 16308986035) (lf 16308986035)) (node (lf 14430134423) (lf 1004418174752014344) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 936825693676109836) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220745) (lf 95668451278894) (lf 1220745) (lf 1220745)) (node (lf 12953559227) (lf 9298023796645367906344) (lf 12953559227) (lf 12953559227)) (node (lf 139103053717661) (lf 114355585286180) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 9003056024455457079316) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564823) (lf 981897981551394894) (lf 1564823) (lf 1564823)) (node (lf 127007486173319) (lf 837769591081353270) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 108864806051910) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 8117504234619358806058) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 936859778536783920) (lf 1335431)) (node (lf 15100813457) (lf 117658683834454) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 1116992771199991862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751456828358694338600) (lf 1004413780866187334) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 15944059559947) (lf 3408249) (lf 1098999268511744092) (lf 15944059559947)) (node (lf 12550758539) (lf 954842291477479440) (lf 12550758539) (lf 12550758539)) (node (lf 47834460741651) (lf 7896161339924160348238) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936103172250566740) (lf 936823494652854280) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 89620667564060) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 9150539909450900865052) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 122608700981260) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675216444) (lf 8117459182130410602508) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18143888187405) (lf 878307492936286266) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 9150548923247225389096) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1004423674323501094) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 108864805060644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 990895278289027128) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 136352529055856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465358) (lf 981890277923422272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925323) (lf 1098992666073096272) (lf 1925323) (lf 1925323))) (node (node (lf 3154255887) (lf 3441023) (lf 9003056064037875679324) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 8265123208911926280208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 8265123247394833252438) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1098986070345678856) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 954855490918711336) (lf 10537312403) (lf 10537312403)) (node (lf 11511308769138242404392) (lf 7895990182247599030312) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321755) (lf 1004393986301149204) (lf 6510321755) (lf 6510321755)) (node (lf 1056863) (lf 936830091722620948) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 107215269199936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 7084387489496965791790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 108858027065392) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 801731996492890150) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 891820490975920188) (lf 13355835527)) (node (lf 31338833174565) (lf 7822176171160722800656) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 9150548936441364922432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 882782501905465352) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 107212047974416) (lf 44531361898509) (lf 44531361898509)) (node (lf 62126769446953) (lf 9150341751067296202780) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295802005) (lf 860268901815189512) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 9002677717688710758412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1499287) (lf 864786796906020910) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 8264979106917989695528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 93464864047140) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 990899680093896724) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 116559171977288) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 927837188266770478) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1004423675128807474) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1044942876830400550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342585993) (lf 3211625) (lf 945864786552963142) (lf 11342585993)) (node (lf 57728186064937) (lf 7084369458605781860368) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223377) (lf 116555749425224) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 936823494652755976) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213598867) (lf 7822284264148849655836) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101255893) (lf 1098953083654234120) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 6936777489418304241676) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 1135002774548742190) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 981877083783888936) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 122610311200804) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 936839987327189028) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627507527822) (lf 113262784806990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 111063828521034) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 103358120001584) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 127550328602672) (lf 155653)) (node (lf 4362346513) (lf 1008922875703066708) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874249) (lf 1008906378532159542) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 115461875818578) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3441009) (lf 945866985576218698) (lf 9597722763)) (node (lf 15570641062) (lf 7084387473004291375120) (lf 15570641062) (lf 15570641062)) (node (lf 62128917192721) (lf 1117010363385823304) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 747672308155727880) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 878304192388087836) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443220117) (lf 954848888547246108) (lf 16443220117) (lf 16443220117)) (node (lf 2040023) (lf 1004384090159480844) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 1044912086343680012) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 927848737836482614) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 7822347321140702724136) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 1157563659344150720) (lf 103358119936036) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1098992666072973360) (lf 1597587)) (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 5436432397) (lf 1116994970222919738) (lf 5436432397) (lf 5436432397)) (node (lf 128108541542568) (lf 1044943978019749958) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9003002008747719229510) (lf 9887580933094851559428)) (node (lf 1548459) (lf 1134986279256653840) (lf 1548459) (lf 1548459)) (node (lf 102158438020455122562727954) (lf 1008919573745631310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662549) (lf 936823494652919816) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1008892085954936860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003407855819) (lf 1004413776973873164) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 8117513225325939146764) (lf 17249050869) (lf 17249050869))) (node (node (lf 85835946946058649289785356) (lf 954870335869190202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 1008898683024703528) (lf 1564847) (lf 1564847)) (node (lf 17248821457) (lf 107763548807210) (lf 17248821457) (lf 17248821457)) (node (lf 3408145) (lf 1044946171204288548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3227987) (lf 120959433146424) (lf 1105927)) (node (lf 100616656707719) (lf 6420169578360718196752) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 7822347334334842257472) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1099000918718709842) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 1117010363386036310) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 8117513223126915891208) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408773) (lf 1008913530189774888) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232299) (lf 7084369471799921393704) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 909808493555810324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 963877535526600768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 120952655151152) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 936839987327270950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1044942878306795580) (lf 1122313)) (node (lf 57727649128487) (lf 9297915697060171284496) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 1135012667536048192) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323209296) (lf 666607515399782408) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44533509398537) (lf 981874338628845584) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 860285394489851912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 990868890009763852) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642887) (lf 954858789453594670) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 7600923341861002149928) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 13154902052) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 7674755343157132083220) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 123158389325896) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 9150539919346505515054) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 114362027737144) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 6936777505910978658346) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 114362363281456) (lf 1106053)) (node (lf 10805813393) (lf 116555749425219) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 8265096208204882935862) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 122610312052828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3539313) (lf 990906280384888912) (lf 11476787339)) (node (lf 15570641032) (lf 7822284257551779889168) (lf 15570641032) (lf 15570641032)) (node (lf 123159329751184) (lf 1135026961187029064) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 8117315064743311228936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 107212853280796) (lf 3422724115) (lf 3422724115)) (node (lf 16376021140) (lf 85769423749148) (lf 16376021140) (lf 16376021140)) (node (lf 2040033) (lf 1004393985764278284) (lf 2040033) (lf 2040033)) (node (lf 9298289549712696230074) (lf 8117414146134136815628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1008906383028650038) (lf 14698111123) (lf 14698111123)) (node (lf 1548445) (lf 8043735271623384268840) (lf 1548445) (lf 1548445)) (node (lf 1827035) (lf 107764958674982) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 127550328537124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 7674692309255023198258) (lf 1409359877)) (node (lf 1315073083908046852) (lf 1135026965952036954) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1495245659191197708) (lf 9298113878533520130106) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3391869) (lf 8117513259410799607882) (lf 9731940485)) (node (lf 1433647) (lf 7896161305839299887120) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 981901274516242516) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 7674692286165279014920) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243039678521843730) (lf 837761900606865448) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1107989974220161174) (lf 1134992876326748188) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 1044940126306500620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 936830091722522644) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663780156267462668) (lf 1008913531397734458) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 70922862534705) (lf 1134999473396514856) (lf 70922862534705) (lf 70922862534705)) (node (lf 876645) (lf 1098971775352168490) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 1098992666072973348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 945870276460675128) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 702640714223419408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813078204559) (lf 8043735284817523802176) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1098999263142862940) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 13892706443) (lf 13892706443)) (node (lf 35737416622121) (lf 756690504137375772) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 1117015860944175200) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 9003056017858387312648) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 8264961092519480180776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 1004413777510744084) (lf 6510321749) (lf 6510321749)) (node (lf 2105567) (lf 882808890990231572) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 105564055928896) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 107764958773298) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 936839987327336486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 9002920938456868274236) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 783705504831881232) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 1008919572671742024) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 8117233999950018412552) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072140) (lf 89619862257680) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 7822239228152575868956) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 1004411577682149384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 846753699786522636) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237129) (lf 981891932828155950) (lf 1237129) (lf 1237129)) (node (lf 68723839311901) (lf 8265006128515753967656) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 122608834625572) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 9002947938064399990804) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 138551552344136) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1116988373153480750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 936856486041747498) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 134153572876336) (lf 1597573)) (node (lf 1581217) (lf 981902379597906006) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 8265105215404137693238) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 134153573490804) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3342709) (lf 1044950575425060946) (lf 13624500363)) (node (lf 12550791339) (lf 9150449830861283524624) (lf 12550791339) (lf 12550791339)) (node (lf 15034097808) (lf 136347495825480) (lf 15034097808) (lf 15034097808)) (node (lf 13724936103172250681428) (lf 74770549178376) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 8043735265026314502172) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 860285394758287372) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619388) (lf 945863683283238924) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8043618171440365453450) (lf 1116999922186387510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695248) (lf 1004411579695415334) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3350935) (lf 127550328602660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 107764756480056) (lf 2483200005)) (node (lf 1315106069256880132) (lf 1135030262339436640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 927847081589669952) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1098989367538212938) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3359103) (lf 8560280156475442823248) (lf 1171471)) (node (lf 61026049810471) (lf 963849492611383312) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 1117009263874408532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 945863683014803464) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 92369916067880) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 783718698971414568) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 105013292859412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 1098959680723779604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 105557948629027) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 819750794525327406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942187) (lf 13154902064) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 1098999263142838308) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 1044950569250865208) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7084306408210998558736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 9298113881832055013440) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 630578717038575624) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 878304191582781456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 8043537106642709839900) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 127556167467103) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 882786900220477452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 7084387486198430908456) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 1044940126843371540) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 891820488291565588) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 1135012670153392192) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 95665028399150) (lf 125357547602052) (lf 125357547602052)) (node (lf 1597603) (lf 909832140035276850) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 8117414160427787976742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907717) (lf 3228003) (lf 9002956967253887303740) (lf 9731907717)) (node (lf 57728185999397) (lf 783705507516235792) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965257) (lf 963886874261880904) (lf 7583965257) (lf 7583965257)) (node (lf 7852679219) (lf 74770549080072) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 1135014318145765392) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 7822257242551085383708) (lf 16308920467) (lf 16308920467)) (node (lf 16577650887) (lf 990896930509520904) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 945832893065068556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319049) (lf 107214061568046) (lf 1319049) (lf 1319049)) (node (lf 106115557187741) (lf 927833887450136616) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135030266232520916) (lf 122609640030244) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657969217) (lf 91262686642212) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826967) (lf 1008919577168183374) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 7822257256844736544822) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 108864805265478) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8560226092389193351210) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1044946171204288560) (lf 1597575)) (node (lf 15101075617) (lf 117660831318102) (lf 15101075617) (lf 15101075617)) (node (lf 1053955576127045770) (lf 864793387868880954) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835915945) (lf 1004417079401119814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140957195) (lf 3424633) (lf 1099005865581510760) (lf 1140957195)) (node (lf 15772115115) (lf 981863889644355600) (lf 15772115115) (lf 15772115115)) (node (lf 63228026216531) (lf 954876378217087054) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 990866690986606600) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 107212853608476) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 9298113862040845713436) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 891817738975625228) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 7674755338759085572108) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 33537050976269) (lf 102265520717882) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 8265123222106065813544) (lf 516143) (lf 516143)) (node (lf 12987084341976450596896) (lf 1044940128051331110) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326217) (lf 114362363281444) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 108864805060664) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 138549404860528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1008911876090298432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925291) (lf 990907373118521426) (lf 1925291) (lf 1925291))) (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 1008885488885170192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 981902374027870294) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 9002902895471056437256) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 954870334661230632) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058262908968) (lf 8264925063722461151272) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057755) (lf 81370236190740) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 990873288056373268) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 927847087293972544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 7822257252446690033710) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 111057050353712) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 91263223595046) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 909834889485434940) (lf 11208417415)) (node (lf 22542605918217) (lf 7895963147455695224848) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1008911877164236864) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 7674476113383164837896) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854089) (lf 927831143100301328) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695639569) (lf 9297915703657241051164) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443416725) (lf 105012487553032) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 76969572335628) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1761431) (lf 878307492130979886) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 837761897184313384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 12818186276) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 1044942875622440980) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 116561319460936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 7896161322331974303790) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 13154902072) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 8560226090190170095654) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756683911430455428) (lf 3309929) (lf 990900782826750022) (lf 756683911430455428)) (node (lf 57727649128457) (lf 819734301850910736) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 1117009263874179144) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 945830694041714696) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817677) (lf 878297595318222876) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 8265006121918684200988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 1098953083654496264) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 846753699786588172) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 1008898681950765096) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 127556167467044) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050817) (lf 990883183660941348) (lf 17249050817) (lf 17249050817))) (node (node (lf 1318945) (lf 1117005970372755534) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 864791191529979958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 122609104093258) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 13153796144) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 936852081955274800) (lf 286725)) (node (lf 6509830161) (lf 1008922877850550356) (lf 6509830161) (lf 6509830161)) (node (lf 1477224663142154248) (lf 100063074910262) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9076870068535266164902) (lf 115461875032146) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3457393) (lf 990902981850005578) (lf 10403029131)) (node (lf 127554691580040) (lf 837748700360425488) (lf 127554691580040) (lf 127554691580040)) (node (lf 101553901350691461298454544) (lf 1135024762163740744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16846315731) (lf 747672308692598792) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 864780749122306076) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12617924756) (lf 963856087936204828) (lf 12617924756) (lf 12617924756)) (node (lf 16711950549) (lf 105012755988492) (lf 16711950549) (lf 16711950549)) (node (lf 16846250203) (lf 1098955282677432332) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 954870335600754742) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 927833889731887144) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 13153730596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 990907372917112880) (lf 7158066364012550996100)) (node (lf 1368227) (lf 119857707090010) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 1135009369000837178) (lf 6241738765) (lf 6241738765)) (node (lf 1117020816129425576) (lf 1098987168514957382) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3219847) (lf 7748569370736682729546) (lf 86321394720907)) (node (lf 1400973) (lf 8265069165716397735952) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222074355730) (lf 1117005965339525198) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 945830694041878536) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 878297596123529256) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9150593952646429409308) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1004417075508805644) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 9003001976861882023948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 963877535123947578) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 1004411579963850794) (lf 15101206689) (lf 15101206689)) (node (lf 3440913) (lf 945870276460675108) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 127556503011384) (lf 2617319431)) (node (lf 127005875314855) (lf 6862891436130552741904) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 8265069192104676802624) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072811) (lf 1044956072647655516) (lf 2072811) (lf 2072811))) (node (node (lf 11745239183) (lf 756694357259911184) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 6715371533333206204444) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832804051) (lf 1135024762163953750) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 8560235080896750436360) (lf 16577880247) (lf 16577880247))) (node (node (lf 1745045) (lf 92369916395560) (lf 1745045) (lf 1745045)) (node (lf 32439015923739) (lf 819747495990444072) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 1004411578487455764) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 936830091722686484) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 981891934036115520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 122610311200816) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 1044926379994775590) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 1098986073835339836) (lf 40133315338245)) (node (lf 31338833174537) (lf 6715398548333900709904) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412361) (lf 9298276011418640646208) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323209264) (lf 882786899952041992) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 82208726765350394861289480) (lf 981891930814890000) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11289920813158002606098) (lf 783712104586002460) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 105012487716872) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044912086343516172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 954870335063883822) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 13154115620) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 9002920916466635718676) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 10939662408) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 9298113871936450363438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 107764958855228) (lf 2007269) (lf 2007269)) (node (lf 3260715) (lf 107763548487722) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 115461874925616) (lf 1138821)) (node (lf 12953329821) (lf 116561319690324) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 954863184077553718) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 127556503724136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3178869) (lf 1044949475913433168) (lf 13624270987)) (node (lf 1400875) (lf 7896071233846752313360) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 123152819290184) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 134153036513428) (lf 1116978477548503068) (lf 134153036513428) (lf 134153036513428)) (node (lf 136354475983060) (lf 860280996711710732) (lf 136354475983060) (lf 136354475983060)) (node (lf 2072701) (lf 891820487754694668) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 8265096200508301541416) (lf 2072765) (lf 2072765)) (node (lf 1827031) (lf 107763280371750) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 13153796132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 891820490304831538) (lf 2483101701)) (node (lf 1315106069458231330) (lf 123156241973344) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1495245659191197708) (lf 8265105217603160948794) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7449960491) (lf 1004423676739420234) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537279629) (lf 3416479) (lf 8117513262709334491216) (lf 10537279629)) (node (lf 26941189349415) (lf 954842293356625936) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 9298140914424935563348) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549845) (lf 9002857859474782650376) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243039678052057092) (lf 878304193193394216) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974220062870) (lf 6715398561528040243240) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549821) (lf 945837291111481364) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 102265521045562) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241712) (lf 9298275998224501112872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 105015306240048) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 990907372917112868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 990906273405468728) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717199) (lf 8265096213702441074752) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 1099000919389798492) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 11745222791) (lf 11745222791)) (node (lf 26941189333009) (lf 7600815248872875294748) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330785989) (lf 1135030259722092640) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 666609713080860684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 819747498674798632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 936853735786283028) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 7453331363877431509012) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 107215269527616) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 107764085678130) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 990883183661088806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 8117504244514963456060) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 7822203192758487072784) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 113257214492744) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161131920359472) (lf 9002677715489687502856) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849072136) (lf 107212048302096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 14430134471) (lf 909832137216704520) (lf 14430134471) (lf 14430134471)) (node (lf 1153058410315284712) (lf 107761535156236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805747849) (lf 1008901984982138926) (lf 10805747849) (lf 10805747849)) (node (lf 1423205656265465884) (lf 864783494948585512) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103322218709) (lf 111063492804644) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 8560280123490093989908) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 954876383787122766) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 1135002771931398190) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 990895278490615868) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 1044942877098836010) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 936857579513495600) (lf 1138823)) (node (lf 1843361) (lf 1008923975214694486) (lf 1843361) (lf 1843361)) (node (lf 120410416439435) (lf 1008906379606097974) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 134153572876383) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1098993770953605202) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 9298023783451228373008) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 138546787516488) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 846751500763267080) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 8265096193911231774748) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 107764958461964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 990899679557025804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 8265105207707556298792) (lf 532543) (lf 532543)) (node (lf 12986944728738600452128) (lf 945860936248999974) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3482023) (lf 936852081955274788) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 891816085010481208) (lf 9463472261)) (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 954868679756546112) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958123) (lf 945870277333106768) (lf 1958123) (lf 1958123))) (node (node (lf 1140973579) (lf 3383707) (lf 9003002014245277368400) (lf 1140973579)) (node (lf 91276186993368266130636814) (lf 9150548910053085855760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929188018558074372242) (lf 1135023662652325972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 990899679288590344) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 107213658587176) (lf 1220755) (lf 1220755)) (node (lf 66524279136297) (lf 7600842277067709333544) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 81370236092436) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 81367618945044) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 105564055601216) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728417) (lf 7822239238048180518958) (lf 141300197728417) (lf 141300197728417)) (node (lf 106994141370981130044981282) (lf 13154115632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 1099005860212703268) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 1044956066809086008) (lf 13355786375)) (node (lf 1384489) (lf 756683907067609104) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 8265105220901695832128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 630578718380752904) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 864780748316999696) (lf 1187857) (lf 1187857)) (node (lf 62125695688721) (lf 8264898035527627112476) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832803989) (lf 860264503768612872) (lf 14832803989) (lf 14832803989)) (node (lf 70926621024313) (lf 7674512144379207122956) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1237139) (lf 837765199141748782) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 837761894499958824) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 105014500835364) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 936856484565352468) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 1135014321366990912) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 1116988373153153070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 936853737799548978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 891820489499525158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 909835989533933638) (lf 92918464454789)) (node (lf 57727112224777) (lf 9150368766067990708240) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 981901273039798344) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 107761266622472) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697059465) (lf 756694358065217564) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 837755300114546716) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430036119) (lf 990866691188293640) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 990868890009862156) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970997764232) (lf 1116988376039227438) (lf 87970997764232) (lf 87970997764232)) (node (lf 1548475) (lf 954855485617012776) (lf 1548475) (lf 1548475)) (node (lf 1008927827197329564) (lf 120959097602084) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657838145) (lf 91263223513124) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564815) (lf 1008919579315667022) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 864791188845625398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 122608835657798) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 846774590507466800) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 945870276460675120) (lf 1204363)) (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 7822284280641524072506) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899561) (lf 1004418178912763974) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1946263563) (lf 3449251) (lf 7748542346939895201862) (lf 1946263563)) (node (lf 102816082649227) (lf 1008885487811231760) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 963883577471844430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 1044909887320358920) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 8265105201110486532124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 891789698409218060) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599029) (lf 7748569336651822268428) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129237020685) (lf 107214866546746) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 981877085260431400) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 1098983323579875366) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 127556503011364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 111063828348984) (lf 13221601413)) (node (lf 100617059377319) (lf 138551552344176) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 105560633049152) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 1004423677276291154) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3506559) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 1116971880479064080) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1008923971792142422) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 9002920909869565952008) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286293) (lf 963877533915988008) (lf 1286293) (lf 1286293)) (node (lf 1405189058732695592) (lf 783718701655769128) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555816989) (lf 107764958527508) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1098959680723877908) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 927848738507571264) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441922720) (lf 837765195719196718) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876163) (lf 122609103093808) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 846767993437683750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 936856487249707068) (lf 13355901063)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 9150593972437638709312) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 8117197971152999383048) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 26939175837705) (lf 927848735286345744) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 6862972507520915324956) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206597) (lf 860278797419986952) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 846753699786424332) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 95668450951214) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 9150422822457658785832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369885) (lf 6375735332) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 1098986071150985236) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 117660831105096) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 8043735274921919152174) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 13154115640) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 8560280133385698639910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885787659) (lf 3285391) (lf 1044943978355294278) (lf 2885787659)) (node (lf 57728185999369) (lf 7822239221555506102288) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 981902372551442504) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 990866690986508296) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 819744752848519196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041813) (lf 864776897878818844) (lf 12685041813) (lf 12685041813)) (node (lf 1761493) (lf 1099000913752653832) (lf 1761493) (lf 1761493)) (node (lf 16980599003) (lf 107761535221772) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 92366493515816) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232471708) (lf 134148203995172) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018081) (lf 1044926379994693668) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 9150449851752004452406) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 114362364190800) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 108856349229104) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 108864805060656) (lf 155655)) (node (lf 6510092321) (lf 116555749425187) (lf 6510092321) (lf 6510092321)) (node (lf 12101532530700077023240) (lf 1116992771199664182) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 120959433957468) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3482023) (lf 1044946177378549834) (lf 11476770955)) (node (lf 127554691580040) (lf 837748703044780048) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573265) (lf 1008926169741606984) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 882796795556839432) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155217544) (lf 878307490923020316) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16376103090) (lf 981870486714122268) (lf 16376103090) (lf 16376103090)) (node (lf 1843413) (lf 76972189581324) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 882808890453360652) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 9150512894450206359592) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 122606687027238) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 114354578391076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1044956066809086000) (lf 1089541)) (node (lf 1400995) (lf 119859854573658) (lf 1400995) (lf 1400995)) (node (lf 6241787917) (lf 954865383100809274) (lf 6241787917) (lf 6241787917)) (node (lf 136355080093864) (lf 1099000917913403462) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9731940491) (lf 3244411) (lf 8117504252211544850506) (lf 9731940491)) (node (lf 1548429) (lf 927820695592353808) (lf 1548429) (lf 1548429)) (node (lf 120410953392339) (lf 963886876006727764) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 1044909887320424456) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190509587) (lf 819747502097350696) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 9298167905236374257692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003407855771) (lf 945832893937762316) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050845) (lf 81367081975828) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 981891933633462330) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222010417) (lf 9298167911833444024360) (lf 35738222010417) (lf 35738222010417)) (node (lf 9445746397716005126304) (lf 909832139498405930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457297) (lf 990906273405468708) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 134153572876344) (lf 4764803079)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967695) (lf 927847083871420480) (lf 131405666967695) (lf 131405666967695)) (node (lf 2072805) (lf 1044956066809110620) (lf 2072805) (lf 2072805))) (node (node (lf 13892722831) (lf 878294295977984016) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 6862945485923151052828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 1008926170815397978) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 8560280116893024223240) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 107213658914856) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 7822239234749645635624) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 909832138022010900) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 990873288056438804) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 1008911880586788928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 127556167467056) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 6936777503711955402790) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 7674755365147364638780) (lf 40134926016521)) (node (lf 57728185999399) (lf 6862972500923845558288) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434569) (lf 963883575726948424) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 7305577260705321746440) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82209907356971112272592904) (lf 1008895936393117712) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 7084369465202851627036) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672326) (lf 107764958429192) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018101) (lf 747674507715854348) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659209) (lf 963877534318641198) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311931) (lf 7896071247040891846696) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 14966882340) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 7748569341049868779540) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 13087146056) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 963865985285799982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 107764756766780) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 7674692304856976687146) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 120959433146416) (lf 1204357)) (node (lf 15100813469) (lf 1117009268907638868) (lf 15100813469) (lf 15100813469)) (node (lf 58829979607051) (lf 9150539923744552026166) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 127556503011423) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3277173) (lf 1098992671441977424) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 8265006115321614434320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159329751184) (lf 1117015860944044104) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 954870333855924252) (lf 5570453523) (lf 5570453523)) (node (lf 16376103060) (lf 1134992876326420508) (lf 16376103060) (lf 16376103060)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 909834886264209420) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 100066497790006) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 954855487496159272) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 122608701194278) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 114354578456612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 936856486578618418) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 123158389456992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 182525104881676) (lf 1008908578629353530) (lf 182525104881676) (lf 182525104881676)) (node (lf 8255266891) (lf 1044946177043005514) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537246853) (lf 3506557) (lf 8560235120479169036368) (lf 10537246853)) (node (lf 61026184060971) (lf 9150539902853831098384) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361344659) (lf 1008922872280514644) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 891820487486259208) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 864783498371137576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 6862972514117985091624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 990873288056274964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 107214866874426) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 6863008546213539004462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 12818251824) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 1044950569250865188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1044949469739221048) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532684431) (lf 954868681635692608) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 1099005860212703327) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688745) (lf 7822176177757792567324) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 1135043453861691504) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 666609714423037964) (lf 2039929) (lf 2039929))) (node (node (lf 3691175943) (lf 1135014319756378152) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550600218) (lf 9150404808059149271080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 990873288258060308) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 7674692292762348781588) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1116998271643877440) (lf 270351) (lf 270351)) (node (lf 125358554259650) (lf 954858784151896110) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1044926379994841126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9731907719) (lf 3539297) (lf 8560226102284798001212) (lf 9731907719)) (node (lf 57727649128485) (lf 7895990169053459496976) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 1117005965339246664) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 747672307484622856) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 1116999919636250640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 9150404801462079504412) (lf 12550824083) (lf 12550824083)) (node (lf 16577650899) (lf 945830694914506760) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 909804095509233676) (lf 2056315) (lf 2056315))) (node (node (lf 1319061) (lf 1008913530592428078) (lf 1319061) (lf 1319061)) (node (lf 12953559227) (lf 9150449844055423057960) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218653) (lf 111057050353700) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 9003001981259928535060) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 7084387493895012302902) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1098981670956818492) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 7748569353144496685098) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 990900775847247920) (lf 1204359)) (node (lf 12953329809) (lf 1008923977362178134) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 9150593966940080570422) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807456308923179341512744) (lf 909835989198389318) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3375481) (lf 1044956072983199836) (lf 1155085)) (node (lf 15772016811) (lf 927820693310603280) (lf 15772016811) (lf 15772016811)) (node (lf 50033618231379) (lf 1135043453861691464) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 107761266720776) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 954848890426392604) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 107761535541260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227422780) (lf 1044942875085570060) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 15944730714125) (lf 864793393975787578) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 963862686750916648) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 1004418176765280294) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 1044938474622779428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 936852081955274808) (lf 10000343173)) (node (lf 30239724216359) (lf 136350381572208) (lf 30239724216359) (lf 30239724216359)) (node (lf 100948774286038799349235726) (lf 963875879145504832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056427) (lf 1004423677142073424) (lf 2056427) (lf 2056427))) (node (node (lf 1140973575) (lf 3408255) (lf 8560280157574954451026) (lf 1140973575)) (node (lf 91277957943850287122169870) (lf 9298122862643030704144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 9298276022413756923988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 1044942874817134600) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 927848736896958504) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 7822203205952626606120) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 107762072027156) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 105557948653632) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624304800) (lf 819750797209681966) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892581) (lf 14966882352) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 765703199339659302) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 1098999263142838328) (lf 11208351879)) (node (lf 26940786663461) (lf 7600815242275805528080) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 963875880890449984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 6936606350433440595976) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 756690506821730332) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443416773) (lf 630578720997998600) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515496) (lf 8117234002149041668108) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237127) (lf 878304193596047406) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 7822257249148155150376) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 122606686879780) (lf 8389369941) (lf 8389369941)) (node (lf 2023647) (lf 945863683820109844) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 113262784528456) (lf 778267) (lf 778267)) (node (lf 1026937276495052932) (lf 7822347324439237607470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 945860937054306354) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 936856485773312038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520453) (lf 3178857) (lf 936857587298205766) (lf 11342520453)) (node (lf 31339370061833) (lf 9297942718657935556624) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096337) (lf 1008922871206674504) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 909801896485879816) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 878294296783290396) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 864776895194464284) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114248065300118170422165562) (lf 1044912086343614476) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 963862685005971496) (lf 12685107357) (lf 12685107357)) (node (lf 9298167940976811344028) (lf 120952655151140) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 107763279904804) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 113260637323342) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 7822284278442500816950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 111063829307466) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 936846584397054000) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 990906273405468720) (lf 1335435)) (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 864793390553235514) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 990900782491205702) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 15944059559941) (lf 3473785) (lf 8560226107782356140102) (lf 15944059559941)) (node (lf 8633913991695749628042) (lf 79172353982480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 9150548944137946316878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 882803392626704392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8265123215508996046876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1004411577950584844) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 8117504218126684389388) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384569877) (lf 927843788759089210) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 9150566937645734903848) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 1099000915765919782) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 945864778902454308) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 114362363281464) (lf 13221666949)) (node (lf 96218610196615) (lf 1135043458626453624) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 1116998268757803072) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 119859854393379) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 1134986279256981520) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 9150593984532266614870) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 7748569334452799012872) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 981891932425502760) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 9150368779262130241576) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 107762072412180) (lf 6241869909) (lf 6241869909)) (node (lf 1007711) (lf 107762072092692) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 954870336271843392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 864786790799114286) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 114362027737136) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 107763279986726) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 945863686504464444) (lf 13356032135)) (node (lf 31339370061863) (lf 756683909751963664) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223439) (lf 9298167925027583557696) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 8559919828922833928200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681310224) (lf 7084333436405832597532) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134705007206549) (lf 1004393985495842824) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554793) (lf 936825693676011532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 107214061240366) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 9297996775047603634216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726983196) (lf 12818251812) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445859000902036996286) (lf 8117459186528457113620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 119859854393416) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 8265096203806836424750) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908965) (lf 14966882360) (lf 1908965) (lf 1908965)) (node (lf 3326247) (lf 846770192460939306) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 1098987173883838534) (lf 5033271307)) (node (lf 128104447402121) (lf 819734304535265296) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750363153) (lf 1008923970718318664) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1044909887320260616) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674566190327676371080) (lf 878301993364799516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443220147) (lf 9150449837458353291292) (lf 16443220147) (lf 16443220147)) (node (lf 16711950551) (lf 860268902083624972) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 945832893065134092) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 878307492667850806) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 1116985074618269736) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 134155384815652) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 93461709930532) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 963886881576763476) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 9298023804341949300790) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 114362363404368) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 114354578456624) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p31929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6a1acc39f06b109461128250849b08941264253844a094a25cc3cd097112ce1e684b28497089412543f987920fe227bc58d09ed0c9e1d0832686570e8419542fb84520bea14fc227053d0fee1e483fa87ef0f241fb43f387920fca1fac3c907e9106e1e5841a883b0f2c20e44b7879a12da1dbc39d076d14ce2c585328a5f162c297452d8b1614b2298c58b0a6143361e590cc8b4f16242d3519b879247528c6c3cd2319174e2e9919a871308341c4510f8742443a8f2c03d21dd138601f84e0a3c704148f0c057049d0b1612582510bfa0b12429c86d10a51fce44e87f2a3bf0a4c1ac51dd842204128edc213077547663d98890a3af063c87f51d580be180c1fd51d3819a032401251d18b8a006c12751cf87421b040ac832aa39b16043ba8596a3930d948e451cb8dfa15ac39944b5879a12d28e4c54f2339471e0ff836502f6069a8e2c4c12121470e2609092a383063c8dec0c103f121363b68585236a125c42a8857116a22b4431884d237a165a8dfc17b0b0a46d424b885510ae22d445687b7109a069c8dec1cd09d146ee2ef8624a3731db42a791a5236f080443781a70f83203c3e0519d840e46728dac17f0dea125c28a51b3842205d28d8c6ff06b5166e2c0859a87ab00e41ea51af8b1a162428651ad8bf218928d5c3a102b20c9a8d4c6d7234f219c44dc89d113546962c082010a9e165a8d1c0ad038d12d634484b4a343274448e519f830602a40df44b5824212d28cec5810eea165c89383b093a327441b289b0a337171400d825086bb0e7c1ae519983ba079c0ba519783ca07cc0ba5195a30e464e10481e7038546468c5918f80a609428c6c58b0b1a12c28c5c6010bfa1d7a8c4c29306b50b9611182e4a30f08240ba518585aa2f2a614cb1918520d946285183879a045c25a51818dfe0d728bfc3cd09691e664308798a2fb0564196517b879217dc1fb4811844a17e412643b9873a084c1c283b88fcf20443f3517981720ae21afc39f06bd45de1cf86ff06bd45d60c281c4a2e7082c0568102858f0e8c1635171873a08341db516f8586195632c86550ba945b6110807d05210ef63c083bca2d7109c2119084a2d308840408290a2cf043401984c12216448e881812c8f6721843d947b590021ed2385c5c10b861c2a3dcc36503fe05fc1cb886310ca22d445687f90f72448c0d382e3024a0c2286bc60321ad45962ef85f90df511562c48487018e11528b1c4830ee2193c3ca51618f02086c1dd515f8c9e0e6c16a80b9056d4576062810287130e248adc77b077545663b483aea2af16043b884830b3106d605680a9036a015c01251558df61ddc3af51538792163c2c683faa273086489c515181020a3a3f5c295052e1072083c8a30fd5040608381e10201453e16782d914d1453606380fe9eef09b41308f76a2973e1412d8fbea293175434d8648a28f048425c431f87320c7a892c395224945160c381830831450e45a87e6a283078c0fa80fea27f16042cc81a5227b219489dc8ad0f711bee37d86f90ba944e60628104a26f3e1c7e1825b1d31093e112824ea26b022420d50d7844a435a899c39d077944c60ea80eaa25f05f428b512d8c9e0b3c33550fd8b1e034487e512b81121072894c581040e44942cc9127901621ae436886aa24b081c1d951238dea05fc1a651218b160e7c384875e87a700fc1e941c98d4a1cca0e3c1c703ba0722118c5db0461447e2f8804d07d14476117911b80d644663e68797914a1e5a88bc04700d9445613a822ea22709bc1174233843a00c41195111843a08ca887c6cb02ca0caa886c4c1021a04ba885c5dd0465442610081db0b2e1f0c45a8862a20f0f14338810d0945441609791038fa21ec643e87b08dbf1b7c372875ea2031c3432286910cde175287fc6fd0a5d43d637190f18dd61d7a793c0890c72106c2c784570e921d44399864882270f2c321809308350446089811103f1036e06d802d00563c9c87a90f0a1fb196c22a50fb87460b1285ec58f0cb611620dac1af036a02a40fc8111044a02c401281af036a42f287cc15902e91f7e2c784548f271e4c3ef50f78fba205e4308816a1eb009c87948238e8619ac4598811916a21fa3c3c8a3104500163c388108003001400085ef047520b6443882c89c30f1c27047e191461f82422c15b03f11e3e3c7884490f317b41f3478b8f1621e23f6c78f0fd9204e3c58812a1e70f1c26c83d0a1e300b47c247d9914a1f62270c5e909c143be1e385e307a5138627083d485830e8c16050ed8fb222943f150eb89b243a61e383d48faf228c3eb50e7878e0f4a872c0ef21c721a43d3c8870f4d43860af81630049437e0b0815d004943760ab815500490eee1ce83baa1b71bf40c3852ea1b302e416880eca1af017c12850d58ff222d445443b1872a0ec2869c64f08ee1dc42c182050b321e564348795110a19a2868c1df03ce0712867d043084a40f2866c183030e1072865c2250036171412950c983c207a40e2422f843a08ba863d0c1139a235c16a895aa18343044b982d111d9299e16982dd14cd2a968618aa5218b323423c8a9e954b11c423a845d1549430e239847708c231aa860c2d305ba232a85fc057217b016c0fc4ecd85a60b7453a43d7807a0f5a728d0bd1ca200a40168ecc9ca342f473080311ca142f6015802f0066394a85dc207075d) (ReplayFast.packedGroup 6 0x45948f352a583d20412951c03907a147ce10391f2a5430304081529f909e219a744cec11cf20974744529d90ae219294dc8210a2d4a661d881a9252f1efc405512f8c9a02ec897520d8ef24832931d26305260eec0ee81e124bd48863a89220a52b48e442588630b354a4e1499176a4bb05ec92e52918302060c012525d86d24972947c21722b51f163d387c4a51b215c418528b90fe19a2944c61100ce45ba943c18522ed4a16361875ea507102c32884388d071a0c3af52818ca20ada93fc61924fb1e2c3e6527b8e920b1a930c18524c149e68078425201149de3e59110a4eb02e4327912ea4e70a4c91081e922ed49c60bd8365035149be1b58769076149b640e8406a4d707f4932923586d248d2934c7a710d21652933c0b905a203aa932c5550ece1662931c2930e8a1d241af81e92441458e16a9162a4c30a4c92fd2210ea20d7a92ec6f3069d21162c68844a4b70ec492cc717111e201292bc81f10d1495609d81330049494e42784ea8cdb02cc0ea866ca4a300f41e8521f8ee6487a927c1d5244d49360d4924ba27621942ca5249a2861e82923c079042248cc922c1ef02e9490e37a840b0a2d01d603a80ab0201490686f832ca47f02fc21d523d8e1214ca91dc0ab014e009291cc3db0d7248de0a984eaa46b05ec2aa820110ca44ec05081a8a46701e4918c21101f948be24182dd23e548b60ac832aa3df19348f7522b817610ec200866aa4530b4405c9227876247ec07552258c9e0b4c90f5223818a488614990faa43f480490ed1df0cd1486e38b92198f8222c290bc17f0dea0d3a8b9c0c522e54856029824ea427459c2cc5131a26206a2908c5f9049d483e2f383cea41b083c2b785a6a417061c29852098c9a10e2903c4c12111481630183f8a3834704334466d869e0a3487d46678cda1cdc333520384021662900c1ff23f947de8fb91ff901621ac2cd51fd8ee60ec28fdc7a9101547e606290faa3ef1dd41d851f5a27a06a28f9c775076247c68938598a3df02ec21c51ed910a19aa8f5c1a9227a16628f4c64d07b610ea8efc80d111547068c4859aa37f0f6c20351b580a201ea8c8c17d0de2125c28a518990d622223d5c7ab01d945f632d90faa2f3178c1e7516f81da1eac33551678e2e45964478864a2b3438c07643bd873a0ef28a8c80b10d647328a7c0cb03f10836106913280a3013c02881f8a297084c8995149824a05d2872c48321ca455a89fc1db10e944be07586690f571eac44548798de221e2894c7670aaa479a793c5df1e4d44063239100836b00ec0da51138a8646fa3dcc53d0f71442e2f29148a213160488450d38a72434a162c2250589213635a884ca1b30e848be50bb874645ba7bbc225232122f6100913e91773ddc8a545978eda165a45cc395225122de1cf91de916b162c8e048b38b0646d2456c39b22f122ae1d19188914b0b6c8a748a3844a459244ec39522b1225610e9166910f18cc8a847eb87961faa43cc583225d21b61e0887890c300cc8854231843a08c20e4c777039110462ed91128457087411543b3872a0eca15bc39b056d0a461108290851f088414743c38786104242dc20321b116662c0859887c70f041f143e987820fa2190c399064108e610f82388477087c11d42b987360ae215ac39b05690c8e1cc8322863b0e6418e434b872e0d2a116c21d04590b9e11182e6901f0e5485d43af872a0eba1d6c395075912861e284a087cb0f041f243e787820f9a1f5c3c107d512761e2849c894b0f14252449f878a127a28bc5830a2d10e62c384388f87203c3e1480d901e20323d5c80f0f55076e43681da8f7f21b43df483790da20da410c86d10b51ea643687a8900321b441047d590021f523cdc8010f350026430800890bb218442e483b90c220ea3cfc8610f3d211e4308846910b221c4424835910e20d240fc887103d213e44e884e903b227440e488f915a22aa42bc8ad10ad20a645688288ff722b43fd4871916a21c23c8c8b50f21215645a8854909722d4425482f916a20ba3fcc8b50ff11fc645a87f090fb21f444747ff90fa1ffa3fbc87d0fed1bde44a86f6904b225441247e9912a1fa23cec8950f391fd645287f48f93228c3e4478591461e1241fc8a3107d1d0e45d8742914f22dc3a14875917a1d0a439c8b90e8521c645987428def229c37b45b590e616d23e4c8710b691f1e43a85b483b71f1c0ed47c58f8a076a3e1c7c903b51e463e181da80131e44004478d8f1a00223c4c78900111e163c2800886a30e5c1a84349872e0d221a6c39706990d3e1cb834e8a2b160c28a44e78b0a139a274c58509d113ae2c284ea886f161c21b443b8b0e10ea251c3c50945479e2c085968b2716042c945958b0216528ebc58b23ad473610391cca3630e7c8d843d5878e0f5287fc58b21fd0ef610d83bca31f08948c743d7878e0f5a8c0c39f2301455e1029156a24b1dd489251698c6645a28a2c3cb2289451e3449146a2570f2c8955135879644d288fc3c1223d0f4e1e383d2a3ab00f487350eb8bc643aa86dc56b21b543ce01f90f285870e8c16142c987460b2222cc58f08b114ae2c5852a87a30f1c1e843cf878e0f3a20fc3cb083d10661e58418882f0f2c20b44538b1e114a228c58f08a1115e2c7845686530e84194432d87420cb2197c3a1065d12c61e684b086c30e7c1b0435b873e)) (q (ReplayFast.packedGroup 6 0x385e3ea822c99cb09541398275266a33926b4c2231ac6384c6ba872b0e5a379411687d10ffe381c386839d1b66376c1d3836d033e35a461a4d758bca35d26b4c2231c2633746b18d3d060635a46ed8de51c0e385c0168e1f82e2339a70bc2231c26179466e934b1be20e841d1822f0fa61f443cc87ff222e339c0298db304a60e9c2e086490e1a15641b64dd7873e0e846e9c11505f51f9e16a92cf0fce22b26e7c2dd05aa2f0a6d3c5e50e5635d635785c90c91303e1988c0e9adb18e489a4d698bca0e841d1872b0d5e170c126825300a60a2a6a9c5e51a9b1cac3574d478b8219226a1c3a706d934ce01982712231133e33e8117099e45fa690d27d0c29346e043829e9a1b03e4682c59d092533fe01983e899c710040168ce299e70e7c1d18ced8c86024c14f4ce3808e446266dc02d0461088e2f3822299b3003c8744cd58b82106a111ccdd19fe0f3c11190e690db176c93f823087d3042c881422389764d2c1cf83a10746002c006800f004e00fc01c803d0496094c12a85c10b8617ac2fc82fb04460fa47118d431ad2373c2ed810b045e1f4c3d9812f033a134470f43e987d2354c6a68cd91a66176c2008047045e1f2c3e980050f320f9c035843101aa12321f4c39f07420bec25d83e919b6338c085822b0fa61ecc097819d09a233ca1f4c39f07420bec1d1829f26ae1074676842500fe21b41f4840109a239121f4c21d008e0f041cf83a105f63434002878507d2043408584e50972375a436c4d11ae9088e1cf83a3053e34ac68d8cd51a0a088c2008047083608c421887cb000a21b2689c8470fa534363e5932699ff45041e74ced9a8e385c6d38ced1ada374c1e0822100fa011c0859365264d088e6958cff1a36344c6908cd51a0a34341e082230216011c040823126cb00243e9514188b607d43ae934b08ae1d340f190e7007200f48a08aa509a2169a9abc75303d6131c268852ea6970e841d18d9d8c06017c1294d9b8066440a6c5c639225534de25d90e899bb362c66e90f31a6d36563ea91109b234a5c0d34d81887a044a1f1c5ed07c53556395830699bb355425d93651b3a13046c58d951b021f2c00293571b364d2c2dd83d12546003c66e8d9122fd4d962f2934aa6c713b49b0c05507f14d2e6c5934b1aa9360e2f483ce9aab360c6aa8033224636066aa80332222175c6c5933b19ba35546c09326a6b317a49ac46918fa221f4348535f83e2078c0ba535d8b3a15d29adc67d0d5d4d6626e83d69b0704340858d9526aa360a9abc4bb22f2362a9aac39f07424d4e090868905f54d462f1933aa1d700fc875534f8e1a19229a6c6390c91476609691d90d291e763ce87cea69712ec1e75103825a440c1184d9189ca13b46c89349880217b402383e8a68f17a41ea5345806604b4881822ea68705c414053418bee0fe299fc5e909ae0f5299ec87d0fa14cee01c90e6a67319cc34a4d8184da360299bc5e307a94cd61d083a32667014c12552cf8c9e4b3a998c3970de621c2997c77304060b7491344ad8b860fdc256532d844e089416144ad895a13da1a8c9a113e21bd40bf83508d071a1c341532b8de61c5a994c2f3024619f418552b3804a474c9595327806608aa869c2d521a54c9605081fd03514c8e2f491d4a64343ec16382970482175298fc6b50dad4c76327848105aa19aa98dc63b0c911cde05d8851109620d4431843b0e6e4c2a98cc213076d44660369119045d4c5e0c887090a5d45963b39164a62b03040618024a627060c0c0931180e601bc01251fba3f60eca0bcc09d02f206a2987c17b257b1bcc1a6517786fa45da10dc21b2579429e29c840b08be429a986c7752617081423f859aa6131ae40a98320a5ff085c97f53078aaa06a2982c55d24354c0e4428742a5e7085c979530184e23e2a97fc77f2265486e1b4921aa5fb4bf497f8f9304da400a97fc27b04ea3e0297ece931d4e09bc73952fba5d6009297cd0df004a0bac1954b1188fa119458852f788d62c2a8fad1f523cd4bd639e8662a5e70e041db52f18c1a2e8a977c16509ed4bb635a86d8a5d7047c08d81f8a5d315442a9853916414b9e22c8488a5cb05240df52e38e9244ca970c385251d4b7e0c28377037d496e3b486f10a8a496a652c39f030a07e2637c18506bd2aa65548ca5192611bc6374ca588d212046524aa9957a2aa42338aa0a5bb196c0688456a4a7054c92952db8ff62012943c37f250d45d62b7820f22e94a2e101915f0ee6450c40183b28c5321c494546278c4e16dc314513183fa1ea43df9130a5b3438c0755293830a4a4a3f5c65b22fa034416387eb047e09041fc8458a25f1dc4102912e8287033412382c6826f04dc0a180248f8b1f1407552d7891a4b1632d92c4865f0b040f7832ea5ab0a948be52d3891a169a968c6f10e2d4b3e16a8668a59b057419352cb906a21a28b2d1e722ca1c52909c76724254b268e982c6a58f0f341e5852ca58b034416352c3830a070a929c6b9063d20e692988328f871f0c41c52c182a61ae489f52bf831607e295ec7810b4d4aee3a287490a624ae60f487dea56f48640d452b58f7e1ff290dc17b0de6486c0d452b3852a43ea0a5c3970ff21e441a6814b05c60caa28ac17d0a294ac60f48530a55f08f416182c10eaa4ab60f7832ca4c70dc493152ab852645f6068917ca55308d43038288a54f) (ReplayFast.packedGroup 6 0x226c36d4d1f8b1a162c68f537f8292070a9bcc32b065a0bb412285d4a50302fc94052f7a4f2166294cc1f703ca179c99d91d501f949e68c4866aa3db47b44045277855a08ea927c1170971481639585729d7b16342c58ebc9d9706fc2ba4ebd822e12ca68fc3cd228d342e68f919b1a153aee2c5858f1d5b18e420b4e918b12162c39885729d1f01541fa4e818ece1c6a73bc55d08f602840fe876506d60b7492792989cd31c240c8835e9cc349e47764b11844a0a0a423c05f240906662c0854d0d1e165c8d386d8832f0de48c0415196224bdc58040bda41e02f40cc8847007200fc730810d0ce212ec013800d032e39dc20e850f094621243da8150832f00e40cb4151a21a06740a84d95809a08ea67ccd951091211e0cc80bd241e12ec33885dd004e44443e8887d0d2e1c341f0c5e70c9106669078039007e18e40cc810d1cd210942688e6a8333483c05e86390ce212ec01c803f004e002c0cc8e611cd208742ee807f24ee170431583c5107e1f243c284a109ca0f844234199a41e18e401c8199112a02f20ccce77032f10940a8c4d11cf902f601c8ebb1d7a3a0410e803f1cda043467c8cfb241e12ec2f38027002200341e383c50c721074287937f0fc220fc251849f0b6616b433793770baa3ab41518e9100fa45b41478785017a3a3c0a88ecb26f21f4c3d9812f0332065c0ed87fd27014dfe9078039007e39b408680270f5a12ec9bf812e9d7700e490784251d754e0633a867706994dfe0ce8ebb89a23b22747c5f90bee3a3c0268eba9ccf04bc251883f0f59211e1fc8e668fdf211c3f7537d833644329bdc6fd0a554de62ed9110a6ef066c8829110a6eb18e420d46438c8610729b9c59d09114dc60c3853299b709d466d536f800e01b21f3c5ed0802011c1f3536d8bda100430c536b843a21243ea8860a5df1b2c97753698b7216dc21e83f722eb005420d47e586fe45d2173c0330682042c14887e50fc21fb43e582e70b5a44429b3c76f075e228436c53578626376a709d3551c25041e2ee8673045e0b9408387caa6ab0a9c68a534b871a1aba93fc1ff25311eee44d87baa4fb043c33b84a29c27087c1824e038ede1b641d988a1901a22826ebc76f0765087e10f8d629a9b21243da812c8fcf1f5c11d421fa6aa06e410f85d70fce17747018e13060219fc6ed8d3d04b200cc6eb93270fa61ecc09684bb097e35347034dc784ae371a8a0c38b061d448e007801d0161388e153830e9a9b1ba46a64dd78212388a5f7c36917dd08e62ef861e843f375c11c93550372383468a8e031a7a00cc10f9141224608bc12b8db2a24713040869122a283035401981b91c260bfc6ed8de504b208bc3e787e91b6649fc8a0421f843e45068a08da0843f06e46d9825700664d54701822f0f961f8410f82ad110e37dc44a8089079636cc9aa82290ea60e7c0f583a107460e7470982ff0bc219fc6f282fb1bb6362c31c800f074e14bc2ea80b116621cac30d85690d5d375e0dc83011bae17242dd82fd1a2a376c01d8259045a1f2c3e787e10fd2346c6d08de5037249f406a8db324ff0ab41d382dea4fb36cc68d8da10372087c3a682ad110e37dc6c580890c92472c0584d1b873e0e8c68d46158502188a170c6d30d2908e60dc825d045a34543e587cf0f9a1f843eb87e90f1649f467381b90bde09748a08da124fe18546d981b90bde097415682e104720ccc6ed527fa28236840dc85ef04ba087c6d98661055a37f411d888701f201346fb8df1087a123293ec7cb0fae34540dc85ef04ba011411d91411b420ab46d95141873e0e8c31d8d1aa207100488b50e98bda0ff471fc6610c2d339667380291a2933762f68616886719f48bf4223821a443434b8549094506e666e8223086606e42fc8ce51c25388e086839f07424d5417d867f1c7d06e61d083a30bf2094c00a80430016204412a827f0372358c6738db31a7a1774016822f0fa61ecc3cc806901aa037468a80b1032a22540948e0302164d546e541b99bb60e841d185f904a60054021800b1022095413f8d6319ce36cc2ee802d045e1f4c3cc81b900d2035406e8d15037602c20dcc5dd19ce00b411787d10ffe1f4c3cc8db3002a010c0058e0721d201a406a80b1032a06e47118de4a1d31774673802d045e1f4c3cc8db30086345406e80689c8b01f403f8da119e637da711c3a70e1e0db26b4c2a90c760a7a672c5e10dd2187a219c22308661f9e70685db1ac510ce1118e0d19ba088c6b1934b0e9a0e843ac83a30fce1bb42f286a719ca37c4219864908021704673805304a51f9e1118d630fce35a270bc38d0c911f9e1118cdd0fce08b43e6878b19ba4d2c1118df10bda1a341d083a31c2e18642008ce700a6094c2db85c10b8619241c6830f1bae0c1a70bc6d31bb5224e70b88929ad333741118d6326960e841d18d691be2384c20085e519ce4cd402982551b66094c6ed85c31c461abc11684bb09b613243e98d3d1c061ecc019810d0259388e386872d0e56379470383a7045a1f443ff836d033e05c469e4d698446358c6b4822319ba384c2f286ad08661f9e12a8275266a339a219ccdd2696088c6f885ed043a0e841d1822d0f961f4c3e687e1000a1e643c586190c2e1dac32485c10c7218ec1298df71b42010c029888707ce339c3278433005a1f9c0354d6999ba088c6b18ce51ad1))) (q (q (ReplayFast.packedGroup 6 0xee27f9c58b21b53b2e7f982ad1fb53af60ee81e902053abe1fe8f989c874bf413582791cfd389e28c841c9c3b17cc2fa875e9c371adc18f4e1986f637d61498e689b8f17142de861e9b7b184c30689449b3f01741fa44ad83ce077c0e0415f802e057c2564d9b8c7a107a6cbc6350bbe17526c7c5fb07ed361e02c81f89aff11c423a8473157535ce121832c9ad74bf46b3c27704fa4c026abcd671ad610046ab4d6b9ace3ac41fe8eb69acf3abc6ab840320ed355e846840307fe41f26a8c1b904ba371a6a5c58f018e07e269cc53d23cd32fe2c08585197d34de32680bb101620243d48837110a48ac0764d0b8ca61752681c5a703ba078429887510fbd33f616a80b909064b648ab48b98eea22e2678c64d087533ae33f86ae99bf024428f841c916b084445a931119b3162c95f48918efe452a3e4c5450de24b4492d88af03964a6a315c8b3253a165230cc1ff24e113763b692ec893720fc250440d8066441411743e997062e342358b8e87af0a4c8bb40438976103401985db07ae0fa42c4858d1bbe09cc117849b0f9a1e2c2ed80430b12163c30c83fd273110366b383d78bce12ec1ea84bb07d216342c5862b07ae10343e48cf10982137467e47c9824a394425d87c91ae613046a88d7e8f9310042ed8275222e1e5c3e691148c5718ac25d81251aa21f2472684c11c791f2626184bf1c8518ae25d858d0b16103666c84b287d30fa4206449b8d9e1432206c58d0b1e355a1f4c3e9081a181c9ce43e99a6e337c01685db222a0fa469c840d1b3e34dc66f802d0c0e1f4c3d98df509b2365c681440d87d234e469b8cdf04ea176c02186071122137c6818d8f1a160f1466f802d043a1d2c2c681e50b16163c26d8d8722660a2c5b28b8b17062e24117830309361f2c67587c9074e18ac2068d4b1b7922460928891097635446fa48919a6e337c13a8d6b1b350fa62c6858b079a451c4488e1907d212ec259918d270e37d21f4cd3719be09d401683e89c33181c9c58d029beb16342c78e269b1f16342c78d8f233637d430384df1a16340c25d8ebd1a72163c2c68d8f233613846cf84bd1c424e4c6fa4d8f8c0e12ec9ce860709be342c6c784bb1b4b17a41eb4d6b821a042c6b58d390d122242675c58d0b1e33aa699c2750bb6366c0038d329a6f392469b86071c3637d26c9d11102531f4c3d981289ad716342c58109021a12e469c4d379b2617146cf8d6b1c9234da6b5c58d0b1619c43398d39228e224269bcd6b043a367c2ec8d930b86170402186071a6e387426f8d031a16493c6a58d391c320f143e48633054a369270ecd6b1b3e176409280331b0e1b4c139822f06161f4468f887d1bd634e269bc5d90f9634dc019822f04e6361a6f0c6130d2934de44685d91b2616dc3038d03006e37d46c386d31a6e1a526c9d1531ad6181c6c981711a05364e8a98df51bc2224468f8d391b0e454c3038d931c3619c46cf4d93878e09cc2ed8033045e1f4443e87cb043a347c69c83c51b26089402187c90c56179c2ea867f1b3e1b4c6f5c4c10d2937868a98d9300a61d6c0fb81f30eae0b8c195825321f6378409282a30609378630384df054a342a6e8cba308ca2e12448c58d0b1e22426cbc10d098204b26c2d33d045d1ebe3cb87ae99d737ac8cd8d88912337448cd8d848087224467580429a7316342c78d9723363872021cd390086181c1808d029a73181c69c8d03028a4e7269cc89119d704948cb48918086347c2f68e491c3a05c469c8ceb1bc204342f78d870c0e04b43d988911d96367c9d18e1b89ae386a765c5a90b620b8270dc74b0eae4d1c9c44ceb8bda17bc25d84c127464d1c6cf4043808634e46758de180663b2a675c0431a7207cc3ab832b0bda17bc2f5874b0c0e465c7248d931ba2463c12a8ecb07d212ec8d786ed268e4e8a021c1f30eae0cac2f785ed1b0e16a42f586071d9609cc0b88cdf005a08bc3e9879919d6364c02184031bc24e8a021c06d00860a2c1284ceb8b1a163c1f94cdf8b1a163c675919b19bd378694c8e1a9b0f16342c78de12336361a685c58d0b1e342a765c58d0b1e3b2a3cdc79b1031350602291189a07137c6818e111a8138fe2ed826f1c7d352e2c5858f0112107a6a2c20521c9137e75d8d451a96135426f939ca73700c42085399891238029cac7310af1454660f82d517713b2e2f785ed1aaf355c8cd8d6a9d23081c3ba9151076513762c4858b09ba4e547654d4b9a8a025c0f281ed1a9606fc6a084d11d21352e6a085890b1613442ba4d45a732352a69cc58d0b1e17bc2f68d39233635129ccd39b273213649ce5399a7324e823e1c7c308714e8e2c6858f0bde17b4713cd8f233637d26cfc58d0b1e367c8cd8e26a49f16342c5924ea7434e8426c8e0aa743382c9cfc03f07a14e763a5875727114e6e6a584e11c164e662128dfa9aa34d1c8cb4d4b9aa210946a5539784e608c2439c6d7113621ca765d3590b1207940f6858b09c23b2a9cac72f0ae54e4e01e939189a20f4294cc5890b1e4a64245538f882e16e499d538d8f1e1e328d3d1a70db54e2e2658ebca2a701548a953898dda46ba9c3c5bb19b139262c6858f1d1d38462f391d49a5f34bc2f38e109c6316242c592049a5f38c469791d51c21137e39585890b16137c2b94e319c62392470893858bce4e0e26883ce9c633aec2128e30a703) (ReplayFast.packedGroup 6 0x525635687328dbb18343b586dc95e30d9c57854938bf60feaa48c3cb284e523e0638452a91b1db43b78c5aa6ef1dbc9bb548b8186018288ec02d2239446e016911b045552266b992f8a90f18fc14f4afb9a961222571cae315f5521610580ad01f9520e2fd83f2a60f077c98354818186058403054718b6e51c2a3fc019002a002c12190df00c151f66318afd06d2307aa3dc9b908ba26f2a18c1df28612f4661d8bd1191951e63b78773192551dea39828aa8eb167484b54738bbe5062571cae3164551c62dc865c95c70b4c571546f93ea11744f152fb8eba1d6c3aa806109ee0f3497d54278b8a509aa36c7510e924dcc39954598eba1d443ad874928b151ae31e841aa8d3183484b5467818e12225e8c2d317a151963ae875b28c7021404181f8a8c301641fb53cf8d6a0f6c9e784eaa8bf184c5b6545d84c639baa2dc67d0a5551668c58252a87b4374a1e8024a23f031488f54578be617f4144545582e607e20c0c209027a46540e1807700e206040c1802504520c12952c1dd2549514e174819728a3079c19553fb8c7a44d2622d3fb188a117461d544fa7f62722a26c1e906c14fa630393e8a85f077ca1750d5a1aa4caaa25c38522c147ae2a991eaa7cf15549f391e8a893154c45e51a7a7de1ad48d3432f844e0894114832ea88b11941ed94450b35511e2f98622a88b4b2c91f544380320fdaa20c175026a050498a53f7a7ee423aa1fc10124a2355aa1ec13502e950ee1128280a82b0814236859a914307fc1b5889d11425052a1cc0a127b150de2e185c90cb950d61c1916090af161c8a386f510ad4f7e35693dea867117c8ab543183de0412a17c1ef020550b61298280a857094c144542982b61432a13c5cb0cb950962399282a84706141bb942185d20d72a0fc22504520ca2a0ec8a90e29215e42b88a6a8373d1c2ce8f44a83317cc30f5417805a446c66d4d0b8cae342aa0ac7630d1e1b62a09c60d1eb54c3e0a9930ea82306140cb540f847e0182a06c229079a1a242ea540b85da0caa24ac6b902a61d443aa884f0fe61252a04c2ed24591a2e113822524dd12562749253092a0b8c3454e439c8609dc97e54018ece5002a03c187038150163478714a807080452354018aa2164a946d147251a455a9ffc53303ce13da9fec15327f920e605f81531071486690c81a6a0cf102c83353fd88ba20e29fdc45f08e230ca9fcc6f306954a9e953932a90730f6c35c8838881b043420653f7a1360ff483f53f3a7e64fd67d482571fb5478e90a91e2a7e709bc1318f78a7e309ec130826d1ef9482e2b5920aa7df1db42cd524ba49606929f6c2e9221d3a069538e80a7d7054c27453e980c60a128dbd1b70b314f9e89e91e6a7cb1db45d4479b8f3601aa9f1c2fb06154a0e30692828dbb198c93886dca78f11f49e347dd8fba365241cc83908754f862aa836b224d4f7e2b88732a7bb102c852480188ce1dac3068663100246fa9edc33325254f662ac8f149d8308f414147979d8209ec1378e788f131e5c3c445318a6214ac0c5917e9d833ea41368ec0a783183410393c0a3e31564217480f8eea47c440753d787b61ad427553d58ee2166a9e9c7710b2549d63b59274a7a3158c29853cf83b210ea9e6c4891aad4f2e2008f98a793058c12953c78c1a4f02436c5ed10d94f1662e928317f14f0e2338c44a7831dc4933859aa77f04740fc53bd818e02140448d4b270e114a9ddc5f107d54ee626890f3098e3db408690b6a76f00b466d8401008e446a0b2c16506594ed626383d08fcf1f9c3e54801900222229d9d0e301cd36562f88d948fe31fc419053b183fe4ebe1b5889ca1db03f48768100a5a3122408141cba5d612da0d6c17d256e4b420d5c1ab039606b29d6c3f7019a0b029d5d39300be196c6c753a99966313c1998c0c86a70d4c18553a796da0ccc5a653a584f2097c7be53a380b6094288fc211223d4e8613b825f1cdd4e763068b3ea727017c127538b988e119462d4dd19ba22df29c4c6b703314e1e02e84f507f1447e2448104a1db086424448178a16122211dd0ed04751f763ee8817223d4c26221805f07ed49b640387f3261120ce9368832a70313ac425881aa6fb1d243aa86a90c3a1bb292bd2570b354dde1d79381100d4d1e10392b2a6430804959530f87b613aa980c20726014c1e0f780fca24f4734893880ea6031dd48ff880ea21305ec88446f7842e44ca2dac6f70b694afe0b8830ea567469c2cd529b847a436294ccd4b018a1972949c6b70db54a2e02a917aa5071dac35b92758cc61b6c938c89b110549be06282c0a4cf21a44428662a4cb0af432e526183ba07a407e525b887e44d2927c05507ed490e10580fc836b08940da4d37890234da3e4c7690f9148be99692b2a4571954990522985aa49d2913c203244d0b862ec82e08c5714dc315522580624dda0ccc76303311cde2348736a25f11bc89751e984024c1a8d7c7732449466e10192289eef4cd47bb4d978be6365a69cc2011a7133f61028cfca32f00c41175191806608ba017c02f26f9463e1098174a31b0b749455157817e4a0a8a9c37b24c1451e0bf9242a233080c933511788ce47a288ac205245d44162a191908b2f16042cb4d7382c235ca872c369261d436e1be9292a0fb07fc937488784024992110c221110d218610e8860901f1dd440743b98ef6)) (q (ReplayFast.packedGroup 6 0x56c27b54c386ca530aa78d0c31841515ea2b850ca74f4e9c5d44b5996d62b541b28b58a9df11c42398a2ca9bf24e44a0892f11ea472449554b78ca644aca474e89a96e3a228f6ce871876323c6468b090c1e47b2743ce8729be52dca76c45f18d9537e7438477296d50965a58ba5284a2e8aa5fc94108fa251297dd0e125f53a1e75b8e8704ba39d2a5bd4b704d209d47bc54b79f52096c7ed54878452521a7e0c047008a3f02344c689297d1e763ce822aa9130894a5b4665a016199480842e781020b9aa20d48908ee11cc61d51eda18645463b991ed240103fe10880ff22a25102a62cc9306663012a61c17b24fd515e3ae88450a364ffaa14d42902e94f7e81f93c387fa40ea9e0d2eb09654e2e306866aa5cb430c64641cb8eba1d6c0e5524ba71611f49e14ffd87b63ff28f8c47d27810c96192865b018a01e48ee828b0912142ca3951898ee60eca571c6a7061d20ae3b986688def0e3c3a8874927bd19961fe9006864b1d2437b86350ea2192c03c94570cba031c91991dd012e496c22d84870516181c11c85df0d4e140c1c680ad0a120a0418783070e6615d411a812505c6503429a853302ee0c94332882b15c608049254ae395fa53bc9e9482b95c631344e48c5525ca47c45fc882b02a61ae43f983228ccb0c94a788ae303fe06943de882d110a530ca7643258cca53148c48afd189e08048f883250b2953166268c5b29be53148f846658cca53c68e694ef90ca10be414842e8ccb537c0ff81a50f7a20b4442866529db47c465754df964610bca62c66710522202a61c7730cc546269e991890ccd47fe8ff9124a5cb0e343aa941f25c952de2fe85d4a9671dc48e0549b8f2a1652a44cc3d08e2316aa3bc20723ef1dd48fb46658ee61992a2ac7490eaa4f8e35386eca6f31dcc33291df23f94866a0f9378a2a3077c0f780fea29f0a4c0c2837b06bd35ce379817b1ae543561c6829305e246c26b9d2190e2d2f1632c86a1299129162449172864b20a443242f7a7c60c3a17ad4c30eaa4364122941f0e92452ca3b90c705ea5024a6442f58e92452c5228bcd05ee0854a6181590eaa48b4a0f863521b2091432e9477218e35cca3994d705ea2fb476694890eba1d6ca048325298a0aa468580cb05fe179c0fc8507031e534c2bd868f0aae426217ac75d0eb60bd4012818d229d2916a61875521b20914a3b874922963b345e290c7245a0b8ca0f82f728125144a6494df064a29dca708a4521ca157486a42f7a8ee1d248a58a7128aa081431a94c30eaa4364122922d05c6507c17b8ecd0eda431c3259409299217545e685e70bca11e4a5d8a8d0926166c9e388630ff240fca4d915121ca52daa4dc20505a20e9c5de92a715c95156a3b874922960bdca6f94c30eaa4364122941f1d9a29c43b690c70c6a5024a6485d514ee1794a5d94b329c2291495342f7a8ee1d248a590c70c6a1d743ad8755298643640ac922d1ae60bdca0f824505ea365c32e828b00ee00940c680cb28a92fb63ae875b0c7e0a7ca4d808b03f12f365f682dd17995386a708a4aa9d705ec8f5c479040a47aaa74c68f0a9a4592a6fd4df150d539e22f88dca3d702848f54f1b88163c6aa72c22705514b963ae87510eb61d24a4f94c91b2e462c1414325841e522431a838b05521d743a8875b28460a7ca4d808b25ca07e4a678d750bbe0c1c1928282a9c705240e354e19486291aa6fca67150529165228a4706d22a0a5dbc56d0e6529fe5db8a7ea98751cca6154a58ede5292a6ec035016132b62ae85470ab232b2a6dc53f10ad29161b3836b14895366847859d2131535e03b828aa9a7373ca698c4ea9ab1d443a494958ada52525f6cbcd05a22fb2a69c2d117c153465458aad05a629b2a67c6350c9153361ba835ea7df08149f754cb840e166aa44d47728e62c443a4914b218e1d5414594c3006a0564a44817328c929de53b8a94a99318d4a63c6470ba9531658887552912530e145828300a65162a57c88f0e212edea5782dd176d521ea438024a9830a2c141807104a54ece9d98598a34f1db48d34a4385a6290aa5fc121096d52bea578bfaa97b04f48c353e386ea4f8aa5dc38b297304f418754b795fa52d616a8adea963186494b9496a8a31d443aa837505d251441ae4bcd98c60b545e653bb8d6e0ccc9bb4abb809a4eea53fca79157629faa57c2d5176152ae10294aaa68f1dbc9a354ab8eda11fc95953218eda1194990518583ba169a5f3c95f05a226e25e2c76f0ed62a425dbc2d1176d2aee1698a6495670fbc0304a7794ee0b4c55f4a8da95e52aa535ca8914d62a7a537cab3151a29ba538cabb14e12ace55982d505a2315a55dd18505ba52d2559cbc505ba2f9a538ca7115752a3654682d31565461662d82d117d129ae1698a6a9d9b52c47668c6105a22faa766cecd230952c6a588abca96b0b545e354b3840e500a538ca7105a62a3aa58cecd152552be16e82d5177d52b6008801f016152ae5e982d1187952a61c582a8a8df51bc22f847113ad4ffe3a8875527fd529e0789487247552963b18c5ea947048497752a78aaa4a9aa50c5e50c91527e35082ed060d521e3ae875b02324efa8dec75d0eb6521ca4d91bca93b086406384870205526e0479486a4af495c203547780f251da4e7ca37139e0b4c4ba54998b8e173432e54978ede0ebaa48c3c92921) (q (ReplayFast.packedGroup 6 0x59294cc60327253c9e1e58f268f87161c3e1528989024a227f4c0ff02e20c941c682e728aa1d243aa9491061e51c4356822925322f1410880ff00de08a4a538073071a3fa408182ef26294a661e683c929e53f163ae8ebd2532040a7c5cfc504b23e2a7dfc2671f7d47c68f88c07980e0cd419b8bf48bfb17f49d54c07980e0cc461f5491a88252260b89464a90f110c6c75471860a1cb418554658e621cac187545d84ba3eeaa2bd04f1f9609747c754418432169a7e6cfcd20aa09747c8543f884240229f9c03927214a0e50d8a27092e2832591c63d082d2bb65be847716f512565e38aed1646073c94184950c26318257dd3f315f5435686a8654a84f01546c75417831a521a9f8d4f727e22f4c1658c3ca7e30b3c16c8bbea78b11cc5d1530988e611c422e8ca2a4cb179c99d524f8bf6112492751d780a63ada8dec5470aa632a28a6c0910a4a064a884cbbb17860d945704fe9a85e46f41544fdd831a5332732ce651e6d3e0e213900a985f3cdc261901297d30b2c16c8be095f73e1c810825d1f852b467c1825d1f7905465be8b61159653d45fc40ff82a22bec10c8e7d17d250dca4c9427185e51c41c694d525c20c943aa944728aa140407f90d908b616747378ad121a252f2568c751286e3054a3883cf288e192c3aa8ad10dba47c47f48c5d28d249942ac8b4786662d1a62ecb87169e2e6441c8b3e982b14c49ba801d22fe475a568cad115962b0c566883915891b76a3883cf0ea21d2432586350e66169c20b868d08b6305462e86dd16de2cfc1698bf898bb2e3c86793d8982b53dc60a4c2f8bfa532260bcae9161a2c2c35b860f24e930565b08b7d17f307fc7be4be98432121c8a64b2597f20cc419b8c1695f70544108875d15f52bb65768bc716463f74167928304022b7a591c2cb05b2449c572836517792bb68848aed18ba316c30793c495db2bb45f48c15164630bc11b83651f792bb67be87730cd207fc4418b2515da226c30793daa2133a443ca8fdd98c22fec62b8afd183e52341cc815322111e563b8879527a539f606280fc84d339f4134827504b63f7297dc5fd04991256325859523da219c5fd849518ad2f1e5e382cb05b22fa2941c2cf23da183c5e552678ee2526a932cac90ab22d922e9d26f0ba6195292dcb4106ca2b128f8cb6116fe0ccc5a24afb820249849838afa93b327645b54b2d96862cb41698b4c9efb3df48c44931926a252c4a3893123e2250a90fc2e9236147b63b892670b312cee59d8b6ca3bf17f493251398c1a102c8435007958a2b649418ad697f3317419a8bf89d17192c3aa8fe91d1643647e08b4b96d62d2c1998ba49f83081c7e04fe9a1b24e9a7e0c20115913e66309861119653e1643593d29efb477c4154f7ba3ae4dd2745ce8b29662b52745d4b3243e2daa73ece8b1cfa09747634ea78a6e2b4a134cfb104d23dea74ed0dd23653a3659b8b6505a62e3a741c2cf05b2256273fc2711d0539be7be8e8d1cfe39bc1338e729d1b3a7413982591d193a7674e8ea69efb3e1413e826504e23df27c2cf851eea09a47c94f8584ea096c7e74f53929624a419989309d6f17f41274e9d84ba3a1274bd04709824102744ce9d04e639c2732d0130982403234bc6710d2d36f68058e9707fe401a4e7c191032d054619282e7071a054245dc201249917ce0ac91b285cf17cc0e5c5df0c45054631a832525c21d443a4864b05ce054407980fb0912496c32d84430c8e02b48ea81cb133622ec39986a10d4e342c4e78dbd29ee279416c89b49b7b08946de8e6527e23ada732c941125e47c44a24bc798b60b3c5e34bd193b2449c59d82d315860d945974b3b96b60d9456b49d997460b4c59d499b933627644e682cf12b5276616c82cb12e5266e4a3892505a624c20e5c64725c21d443a494f911761ccc35086ad0d4e1d743aa850d29e621141e681cb0322342c4cd89d913c226d48e48908917722ec39584d5061d22eea2a94570ae905461738635064a4b8404b80d50eba1d443ad8749254a22ec35686f70e6614d432382a522ee47547a98e651aae3e1432e918b17a23a24a2092e529e21dd4a6181509f0b03148ee4f53818e4772743d00b2022100c74b48bba54a0b9c92882a50156029c0569177042222ea732c5fb2756519245dd431254a18d4970832501aa1d743a8875b0e92192c0828d4b018603149ba8d8f2922526432e943f004a462c45d87330d4e2f44744944125ca53c4a7a815106ca47b25e8cbd11d0e53da45dc72b0aea14cc08b812106190b9e31a92e1064a1d443a4821929aa44e4355872b0d42169c15280ab014e03cc92d848726120b9c298852b079a5224937949925f50b9e152875503960b9c345926f0caa174c0ac922d060246ca173c0a701560a94928863501aa1d743a8875b0e92509ca4c865d23164374030923b290e044417388bb29ee4fc475b826f28b922ee8088e971f8222eca0b8f8485cf53e41738eb71cea3ad47328e9f1d6612fc1378cfe85cf53ec2009075205a3d4c82c8f9905ce3fa2a7dd0631f3a3d6c84390311fda0b9e31982e6a9f33a5c8088401200d53de5998b6105a62df2a7acb7d08c22dca744ce991f0e40847448fc1282d44e63a887490e66167489c53098bf64c24a32d26f0cb944e610c875d254a50c489c810528ca352ca489499018602aca1e54f38a1a) (ReplayFast.packedGroup 6 0x11d455c44c589da131428c8e270b9212c2040c1092689001e04080068c2f18dc31c852a8bdb18e42ea4081810212ec9074081890a547c04090e70072483c26884c719ea35dc71d8cdb1a261272040c48521ce547c01e8081093a109c69385d7898e483a040c03d090a21dc42487d519b6109c683406b8b0e160c04086330785001e41e8d650bda33a466d8d6504ea00b4a8f85d90f961f4c3e680050f321e2c1f18df3000e381427688471b1a17bc022861708f601aa003c7d30f321f2c41f85830b0a19c425280070bae01aa2f6cd65107a1214a8f887b1c0a17b469f90e90f9600141f18df326c638fc25d8de11bb943a601985d9045e09bc6da45ed899638fc2f6487baa3e548ca92483d890a547c1fe840310ee37cc674887b1aca38fc702883d0982549271fd36309da170c30184b5230645fc6c68dcd1a7e042412e8033020e0c4c6ee487b87fa121420188771be633a4a8f85d9097621ec70284cb26c634fc6ee8de12a3a35926f0c6d30bb21f4443e86990b824d3a43dc4bb1aca20f624e883f111a21243ea86710bb220f4a924877a1ce475499d83cf19ae02f443b44858bce121243bc4c719dd20f60198de090770a9c6f345d781c636d2242c4850bbe383a242d51f1aca36d4a9385d70b0e1604330826f107643a46f9952919d2038c2429517107920ee33095270b0e160443b887b000a20ec1f184851be6038ca948ce88bdb37cc2f683e3000a21dc71f8db4893b160c2c286710939549e2ef85b71c1e0ff42018df32a4e33a2a96c7d52a574e6c6b24de19bc208c2a94c5b72a4f4d842768e050b0205c428184fd0a0234fc6ee84c10da632c2a92c1711a7d548e260936ba6d6127aa90c0890049547e70a85e7079e47542688d31084e392a1f1c5870b0a0f8aa8ec2732321127e2c18585021a127aa8dc11700490f9602383e485cb19dc17255198ef6476aa8bc7d519b554569ea929f09d5544e2aa836b222954463b88598901f081c407464387421b043af40938126190aa87c05f2a1d42fe85f82529ceb39d49e58f9caa1f180c1fb52b5a56a4c92a86d33d22211a0634286810ebd542e361875f0d0a13daa84c5e721cd541e9ba81132a0b032487d5503899a483aa80c5f904a119e633d86790ebd53fe37f8360828f04e40a391d2a9fb33041b38c2ca3ff084403980ab1cf91af63b9820708fa47fa35dc6bd0d761752a7dc363061d531e32294c6a3971ddc35391caa9ef1dfc10654f18c9a11bc33451fb840647ea8b7c20301761dcc326846f22dd1e0610c8781226547ee8fd80eca9ab1b0494d54d185ba4622a64c771299153363a0866aa9930814241859a895f12bc2994a4d949a2cf452f82d116d93e2ea6994d09dd33ba47c5827304ce3dca773cee716e9529e1f99483294b17fc3af549b9c3a187a9b2d3650c4d2a362fc828094d72a345354a4da9360b741698a4ca9372cc416a8a52a933211c163865b2905524609d81330746474c0fc818324a951b6a7c8932a3874cb401291d300a60b1a7add09b23863d6aa2ecb6f14c20b745d44fcf84ae09ac7e75455844a0b22a07c071281d016602c83f4a887080c1d854258716505e09e81c6a7171dac9c548378c9a1dac306866b110622244278836a81b47ec0754129806604a411753298b9e4ca241bc837279d4ca62e8932900494d9614092f78bf2187a938c5c30c3d48762e39442a3bf193440050078b865182617cc2f201d3fe618783050cfe0bea7f4c07b009e015422b4fbf88de4cba774d00328ba3e022a0c5410d1e4262773cb910c1a2e3a753c641082d0eb63b78131840e47fa095c773243a0eb2001c131000604aa745c5f70c45317610e825b008a4d941154c178ee2080497b4c1595862b5c1698ac8958f0d9c5634bd196aa2b2c1b28b6096572b245b8836916a51bde37b8b930a762e2a4ecc367165524c63b8876718c51bde2a78ea68dbb2f1c4ec45d38c22199a24ad0dd1169054607f8fe901f2116c323807321ce1914192838d05ce515410892e10ea2192c3aa81710ba6475c86c8495090e1404283859d286e51b460a868d082e05448f88e610f2a4e9c62e8b2d0ed6183435b866324e21b5a0a8c1c70c9605447fd86dd208a098c8678ee68dbb192c36e900682a34fc40a88ff91e6a3ba40cd8c16892b1d5407f83250ba6475c86c82110eba1d6c7f480f502d607e40b8838d01f25394037948708b6191c03990e70c8a0b9ca2a92e10c96122421f8657092a47c437b899b2626477c3cac25f04f23f6237bc2e728aa192c3aa8e610a6a1cac184940d29e61bdc8088fbf1262505c32593a71d161e545ac44959fd2122432b875501fe0c942e991d721b208443ae875b01ea05ac0fc8171071a03e4a72845b0c8e01cc873864505ce515497087510e92192ca468ffb133622d498985d50d421ccc18485350aea0bc427e8495284a2f447e08b6f278e2db2a46d3f11ff5174e108875d0eb603fc7f480f502d607e40b8838d01f2539432383250ea21d5432d9373091251b40e385010a0e1a845e28c150042008c0c994530526174a9efd3df20893f6e12f82791fb5477e9d389d91f824f1c7eecb3f05a62dba426c53710990a6614c8fdc8c7f18fc8ef540b8eda5292a04c76b29194f4637e93d0a7571b14a05523f8ca248fa0afc6c302bd4e4e3629408a4171bf490541658d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1a253c57f000e28545ca845b193e113c0eb85810bda129c5014b958cfa14bc0f381eb1a2619e2253ca150afe116c253852f03ce07ac689875f09e6115a50acca3089f001c50a84d30a02075c2c28cd283af116c2278cc503ae1cac0034b1d8666228250ac45b198922c62f286ae889f113c0ebc1d70d9e3342227c44f000e116c5ca872b0b0616042c28cb90dfa285450b84bb0afe22c42098c13163a15646f68c55262e30b262acded0b0616042c28cb90dfa12ec25a852506ba30b6616836507723152609c6fd0bca061c7f9867d099e175468581c303c2078ca528456972b1cb400348b18a6219f4641473f83221c241ae41d799321614227858119762c7465f80070d4e33042ad81d70e7e0dac8ed8c548e7f113c64c8cbf0b02161465d8b1d000e1a9c660855b03ae12ec2be8dec83af16142c080070d4e3304346873f03ae074439c836305fe1c548e788af1162304c3df880d03522e541c08c54972b025c0e887390b0a160483e83af01c20cc45588b95018e48ca65dcc990b02113c2c28cbf142a285c00386a70d521a7409e94f71a16315465d838b0412160c2c085851972061c0e181bf26b2379a65dc5850b02285450b858319720d8ca7e8e6905361aec8904c99889e32f235fc5f726c1113e2c08583089e1404643844f197614042c185810951113e2808cbb089e2adc277844f19762adc35f874f03ea15fc003867903d212ec6a9852e956f031c0fa81ef0afe116c3af8c9907920fb42c08ab718e6223264cc4f70a461142227c755197607bc22784f7000e19f41e680c70a0216046398c989977116c64f800702b6340c65d845308ae344c661c67d0bd932ee0038cbb1986116c27684f31a9e11243958c829a9f1bf4003857f0ebe1cac0f5852e9a0714042c08ab899f316fc2e886ae998732ec0038cc308265282668c007097635d2661c45b0fbe31cca674cbb8a02160c2c090e0994317843574c9f8cae0fb422b4c9d9c1e0ff46f945ed879617942f64c738bca001a55ac18b00492aae0f4844b0a6528ce92c83ae93c34a5c1d74877a6760402319c385077515863ef84a9818e18ca003c581000e15842c190e0890b1144229875503de13da20ac1e90a65001e55584150ac2001c43b83cd090a16046518ab9095121de2c2858108b61f7c22880c709da2ac423a8c7e800f2ad45558561082a12142c0845b194631cc1e480070fbe32740f48a3300eb1bf42994007955610542b08ca308b631cc1f783c910ee12ec00384850b021d44299818f0316327c4f08c8d004a0f3c707847b288e01d454e4c9f882a1d449b8845b1556320c43b84bb0ac215f40a88d7e956b2ad45554c99956e342a642c45108a61d449584c838a5614b43a892b898fb064491e4aab8ac220f243bcaab0ac2160427e8876956b116c24284150ac22aac2c08ab50fbe114406383c9193a2ade4f0847511cd2ad6242870d299d12a62548d0a955716142c0856118fe16142c08cba8ac3142c2b0483b8ef2330a2b0c501082a161c2c28cd118fa158c2b08ab519322aac41d8454956b2ad4a8f868f156d2ad62c38585193e320c41d847508aa2ad255bd51f0b0e16146428ca108ea20ec22a8ab699a314042c18585082e105422d8cd12576340a668c50118cd330e2b1918527a1327622887df09da0fb40f4888d0a6531ce9ff8450911b1c0438285d490771214a67441598e61404003883b1c1e20ec0038485193a1054003883b084e391a41dcc73082a1214a8f858108b6330c2138cd10112479431c8d8b26ea20ec276852325ba192415387331e4e36d43bd80c714e120ee70284bd093a20fc4468d651076177425e870f0d2d334668b90e7241e009c25d84c71a0e349c2ee8cf90939330e20a84852a3e330c8758d4f079e12ec2638d7726d638ea661c4151c1131ce6398ca2993b47546964c738b0a3274661850718e5330e64e84731985331610a85a6998716142838ca6993b1054a8f8585193a32f62c2850b190611cc6614c9d88b61a3c10a85a70ef232142398cc498cf161c2c28c670b0a161c2398c9c8b43031c22b4415882a160c2c28ca30b42105a651c5850b0232f22d0c5190b421054242951f0b0e16142b083cf194632646338df31c0a0ffc260952519d1328e20a85a10ac212141e78ca32a3e14742cf856319a2142ca0c4cd398e611cc6534cd18afe161422d845703ea031c3af86e315562adc23a8c850d1e320a55bcab70d1e2ad2555cc7308ea2aaa651c0071c1d168620a85850b02328c2d08cbd98fe32ee2398cbc8b43147c28e8415000e12142bf85610b42167c1e78cbb08961124669938719a207e2669c57f0bee17fc669875e997715fc1f994a70bee334a651c41518fb160c2c2841798fa11cc65d4415800e12142c1857f0b02116c31c84152186105c20e800d011a439c7078cd121d2115c65185a121c143a62c1857f0b021d243a8949b09fe43866438cc788e6331a861c4151c7f18e46f0c0910839344e3aa844909ed328e27a844b03f121ee2c08877995e11cc63b44158a0220f424280070a324e0c6688e0f0a3a18e41e5857f0b02105455c887710f52ae6a7789e090f70f2c36190e109ee17dc22490f10c3d21de66880071c1e1214a8f857f0022009c6b285dd0c921c9ca4d8e1d0d9e5434880483d8b0e16048618ca28d8717d436185d48c67) (ReplayFast.packedGroup 6 0x37665568b8f05ae313a689c2db05ba2d9259ccb9716720b4c5b34be997d22f0c1678c4e95232a4416682cb15152a465e182d714d929ce2e48d12914b229453982cd05962a42539ca7305ae2f226e5c381263137161c191709b67031c060841a9b43020c3ef4d85879208943018d8521ad098e6cc8f7504c63e4a6ccc26f1f9d293e5298333149d33ae2f28cea9b0b4eac2ea4d798e5652826bbc0c5058d358e05d9117259653226a7c2010a7a166269ec4770aa6499a697c47b259d34a6306945e9a3f05649d14d15842643e2689c2972175340e26986e10a1933e6049917d083133de2e185bb0c3d33569b4843d21ce002c0068cd507ed33ce2f1938299cf10c41f34ce5847a0b1a669c6e91cc9334636090d8998f0ba48e74cc183fa02849144cbf86ca480265ec17b06d206a20d6c549035932ee3bf91da88ab08640638455291e041432b850126c132e613a93b6952b2a5453182dd16e12a5616c82db152932a60e19359037d328e2ef8648993f16349424c9d8b8616ec31248598aa2484a341c68305f520d62dd86488a2f191c86a443988161bd40bf91470a2e21640e78835087132661ba82a8990705ec1a44c738ce204348ec435586aa0bea633c219011211543ae8657277931561ba8df4985b043491285ad1ccd03be01b951a81d303a40e780ee98271dac403880911362214a6686da97ff0b6435e4bef871a533a5d8c1e706b92ebe3b4817d0a9249fa5cac5390816145e2cc929d0a2d2b7639d834c95731d949954ab784b2096c7494aab9cfe3eea534c2d50c9e1dc4a64848324f1299674b8f3e912f1a2497742e5821e0b923f3c75523ae0cb23f1c63908390ff6831905d07fa41623ecc61b0c3a17523e1cefd207e108c81e479f99f20c1a310c5c70b7e18822e6c5cd0b7e19223a9c5cb0b7a1922316c5c10b72187a26fc22728a910461fa83f908aa170420e4393874205749df823b8d820caa034c2eb064d012e94881be809300b40344001873e0e8c6d9804909be18ec14f801d054a3454000836307423fe46d981b91ac6095c01880011bb608ac3e9879f074e0e7c1d184df19da37dc03f836307420e7402580a3032a06842118e071bfa0e4c6e5831317de08ea1c9c753073e07ac1d093530a6613549ae423b83720e841ce82e3062635545ff404b9b66037470f40499b6606e46b18257000208d41cf83a3073a01246d08ced0c760a946fb829f1a2a01fc0258ddb074e4d0c598404b806206e412b8363073e078c1d1839d1a7a467c0cd822b15be2b7402582dd15c9012e3e787e90fa61e7c16f8365014501260dc8363073e0e841d1828d0552025c10f8dcb06824d5c5d740019b6606e46f282a31b42137c0008ce7008a09841538d1519ca1f9c6b140019b66379400082a309be36840dc82a71a2a358c11d803104ae37dc11087e10f9608aa000c1b9046a0a0c6f293551b6606e470682631bca0a8c26f8da1009237dc11087e30fc21f643e58d6300021042024ce45012e36cc0dc8e0d04c60e7c0fa839303c60e8c1ce840919e6368426f8b2f1662358c01884110fce1f2c3e9804d009601243f0879f1be20a3c3168a4d01aa040c051845b087a07fc0bd87c3166908ee6798d63006239140dc8db3047601346f888971bb508ee6d081b909be095c11d489799e6137c1d083a3251617dc02a843d07f237f444b8a69074e37949aa80e114ca0ccc2818a7494d306e41d083a3073a2ec4534831301c2087c6e54a2183ea078c081809702e2384a44bc0791073177c74547f18bba1a4411744df83720ab46d041f78ca220e2021c76d0c260cd411b92932566225c0e687f0801335e40048e111c1500260048aab04aa072c0048aab0bf2371412b8d98801307dc67b858b0b1e382c004938f1c5900260fb8cf71c1600242ee933f1c990026694807f03ee33dc7058e491c420f04018821d045e1f4c26f8a210012013455b84bb00864cdc69744dfa6a2137a55bca21268907de0318d2903ee16240f2858f01fa3aec7168423091638da55ac5dd1b0a1a5a510c10d02162882555cd2f04de3712510cdd91a3e38f250ac4772a21280e3b38e8090f704342608671094520f62f3934c8fcf01f411dc7e70b5616a411d828e8fcf08bc39287cb0b5e1f8414747258fce08ba33dd29901a2543a2bfc555040245922b0c187041e15940e145158a861452277c3a30cb21d7a20bc20123e9001e20b8501000e319a0c7c18f1569129e01a9520882f001c41e41d7a56e1c52003c00703ae105c3a4874508b613bc26484a7082612a2277c00703ae1b9c27785610e4a31cc3574561882e075c003845b25761794391934c882f160c2c08417190e105c2c18581198d105e2c185850a02105a277c1d7000e1724254c7232941129e2288aab0fbd113e050927e83af001c25384d3089e075c43d44a7942a113c0eb80070b0616042538ca9144213bc25483ed0d4617b2254c58303ae160422784a71952001c351844f094e160c2c085611442288c22d8d0b0952115a2b0c0070b0616042f485e1193a321a277c44f094e160c0eb85811952001c351844f094e31cc2c085831442288c6858581094e113c2c18c8708b61582254c4a9190d129e50a845b094e320c2768c84894f285422784a703d2113455b874f09de14ba253ca15089e001c2c0845b193e129c33d8ab90bda)) (q (ReplayFast.packedGroup 6 0x28e278dc76b0eda28ba765c383076d3b26517853d144d3a5e47f92ef12213a4e1e583cd26f53a2e23c846313e93a067928ec901ba40a2733c507137d39362ce9080997b028465e4e498292138a723c2e9060d39161e390629c0f0a4c154483b939a235c6c789bd0c9a11bc41d89c9091e1dc470387531c5f363c4de83cd1fe6436c4e289991c3f14e421c4e0791ae11bc01083c70026241c0588dd181423c4241dc8d7137a2734237848d0ea6235c01080130796483441d8907016227140508f1a9b5315945e34d8f8cb6363a6ccc3db0e6e48e26c7c3c90796034422c4d859b0a0b5c16588ca9b0b231c16889249a570f1c1e6909109823d62694c74f29e5347e24b90909a3714044f74cf187960f344eb89df0a7e102c85584970a0227725e3c187258d28ae2ab853f14552f061e383c913ff425c75a840120f51e963d2890e930b0bec183482b85ba20aa3d2d41718ce07a43d28a05030e28041e483cb130a114c85389ec930b283463381e9015a237c3d28a05030e28041e483cb091e434c5e047a5815a319c0d78097030a268c0f481dd11be2f1c8b089bf0406346c22d8cf10a02142c4ff8a0f0d6a054c3b7898521f2018c4ed80e70f4a0c3c44d868d0dae18345064d1b978e0f241e5920d08a6284450689ed06ce3efa678c177040606144d1839703d22f1c0c38a010b06025c3e282dd14192f1e1e483cb017202ec5e34197832e1bfc1808732994b034485e4c67841204f40e14c3185d208ea5ecc98525de27fa5e3c9ed178342f44b24b398de244143b1868f10aa5072428c139038520ce23b9266903f435c962435386a60c3a40dc20919491d3633d90fa8d9709e41d38f968aef0824a0343fb86ce53a200fc01f00aa0f241fd92c501a245f411288470c06435c68f81cf0d9601ec01b82971b0a0a8c2f2830e87f7007c72480551d1e0fdca878d8f0aee0b0c0f481e1018a0fec14983a3236a00dc281800f0b8616dc17d84fd060a4d2c18546f79afe2bb2365c3a3042201cc422808f1c0e48b22bbd2c51b1e0b1a2a0c7270e3e1d7a22ac5e51861101e9f08b16803f4a6400f8455114a22442038262898b10f49ba44a784ae357a24acb3f14c20b446e58b6e88ab372c00f8a4c8823073c19644078bee46ea202cb7d05aa2cca1f4d3e11595073e2ff86cb26c1060e34694fa803f007c70f8d9880871adc021401f839e007c21e848701f2116c06384050422387c428806307b210446e593f116da391469486dd2812115420383e91f82207c59c818310d221142c98e2f084a34aa22ac7710c1a495a208cdcb039e007c24380f908b61014108885100aa018c1ec83c927e239147068d290dba502492b84071f82207c9899255038221a429a859287d31ad46949257080e07349c0401f839e031c20280730422387c42880550792040c1f483f90b82171c2fd84a70fbe007c0aa841127e20e7445a912a8823171c2e08211018e040c20e8495073a06e468d8b311c8a34a41568da887d3073c20283c907d210449f8847316d910462808aed0422031c1ce815b02061404a5f88b522961d246c587de87d3372c10881cf018e040c2028e1f10a24a649f88b311c8a34a41528eca839f101470f88512532018c1ec8e8f039e03d41f48dcb08210fa66e584c507d214045e343e9a7e2184c2c88bd927e9073e747840510a2018c1ec83e90a0211546e593f117b21314a048e3d0c26073c203881b105e15045e4923f188d15061678cf11781131663082cf179511566e586dc87d301541fb85c30b6e3a3c0ad921d080a01cc1088e1f10a2018c1ec83c908220e7442288b5252214040b884ed09fa0f548a587610ef61abc2bb83e908aa2e945cd8ba70a822e3222ac6f708a90fa66e883e90cc23d6a22ac59310c620bc7238a651eb642643698b3f247e2e1a208d3f116da2cc47228b631a52119c419923e880b1014726841105b20b2c4b8840507923a02208c3a5080a01cc10880550792383473380c7090e52746338097247643740b884550a02141c951924f082222d40c7874d043e169c26281229d0352747088073090e319c86e8097018e05c422a8e13116a362a73fd49d090e1de42d384550ac6362a733c4051c9b14047474e47970648fc59b4405874a018c1ec86dd0eea1012722cfdd175138f63099256880b0e9436e93f108e2081c2cd8867103a101271bc5390aa6152c5894e218aae422a24ac0730929387e31388519c422142596c5550402484a428cd991c3e116c94c806307b233444488b2d27e2140c59c86b9246e214440f84049b334a64131cd99274a098a716c5510a962e4a710c5f70a064d8270fce1f018e01541e48503042205ac1fc81030b6e17042e385fb003e475491d87df083a000466c4e1f8a063a3a5ecc6dd27e21194925847d17b20b2c6e84e0d928a248c169892e9c1718d431b875e918b24bc46282d11245007e01a801d003e129a703c11d0049351e2db8d469bfb0b4c59f43fba58a0594a4983fb058e17fc9564df796de2d741b38bac98c71a846ba4abf957e0b5c6314c99852632626f8c2d9151530c632a85d50c7643ea57ac6350c7647e24ecd47d13b22bd41b58c3093b30d944ec4da1a58a51ac6d04ded94960b445724da182260b0a253c055079200942538da09bcb19f425b4ddba8ba376c16d82d91525376e55e82d718c1) (ReplayFast.packedGroup 6 0x21cc38a820711073b2c05f4873866e0cd441d80bf23a208343a390d913011c5627e89dd23ea1d9c35a89df0a76479c433889b0db6183c4f343bb90020eec48588f7123a3a5c27e89110ece05143098873017e1c54441889b263e1b6c346833511fe47641844873866e2ffc48d471591ee20ec47d8a1312350eee90983ba8ddf27a47268a390c22284a1ddc8010aaa13f41dd89e9143a252c37789fb1b1e25dc77a82cb23391bbe2aa87670402479c431882f10ce207423283db247e25dc41d93e1233a09e413b9164877713f440081450dde15543b3820123ce21944478863105e219c427881d077624f449a8ef5074a4f848ce8f5302b221cc46391b300c646fc49b8465279e459439e86d30e2946fe6c7899aa2cb11948df4873aa26251a1ddc3c7028a0f3427188730af205141e683cb18fa0c262e78023107602fc8e8821307020eec184874721b20bea509c47d22591bbe2aa87670402479c433889b07960f3434684d322ca1bbc37986f10a563eec5098a29127e184c98f4873866e4f82400c873122e13f450b8a35028a2004904921386d63bd2400c9e3122e28c43b185bd0b8a250c3128613145e43c490988e9244a018c914880113e948a61e38d8f12de0b3c8085225842243c43098f97078e0f246ab845b21f2263419a9274a42743c40fe90e905b64a22904c87314624894518887313c6482448b8a350ec6051400d85c5145e371c909883b017e25bc9148d15285548a6031807911d207f4874848105aa1eac98e5213a1e207fc9dd898d21f201e490988e8a44b278c90489170422084c47480bf145e43c4909c2dd09024542904c60d145d21ce51a8a310ec605141e383cd23ea288c2c186f12412138c34689e3145e3e5c88090f10c1a21ca904c4d3297547d62b48bc69f2f0f241e686b50d6e3e5a1bbc377258543a605d80b921d147661b782e9061146ee1e483cd13064bbc4f74f2787920f34793518587920f344a992ef12cd3a5e1e483cd0d6a1adc74b517394264bbc4c45171a95e21928afc3c90796116c235948f13ad44864b782d3145d445e1e483cb0912124c882c0c708b144061ca839b107625ba878c64d0c9e43a64fa8d8f12dd438616e82d5107602fc4488976a1ab11ac32691ec9de70b7416a8ef2a187102c90450bd828a0c12792c9171356082409e92de9deb372c05f4ef39076259a777c47b19813ba632782d3106536466c8944299fb028467e4e4d907602fc65d897690f3102c43c4bb183fe05f40d349cda5b643920f6c1ed0ebd1f1e360832889430cc44a9440f8b0a160c25243df86c627321eec6710bba08740198861021a1f2c3ea883f0942128c1ee83df0f8e103c3c249d5912202fa4e6c3a7263202fa4e4c3c90796363c063895f13ce116416782d3126a02fc97f82f4938b1d9c9f349c385ae0b3441d895e937f0d8c1d38cbb017d26f649e83db126d26e61748329064e1d3c5d849998c9e19344fd8d8f12ed25fe11e828092b714d42aa853b1e49235e1318ee8885b0e641cd8952817f0f2446b80bf137a0f2c85589d5018e054422c40bf817e10b42188488920f14e494640bf937210b44e488d7215627541e383c90796523c4de8465017e241c90589c51063102c84040bf885a27244dc83c911ae0f2ca4789bd08ca20ec4ad80bf0ca2160485589d50736173c011801b078e17141e682010aa61654431882f0876455c1ed89c5138631f403a92ef05f605dc129897f0f223f5c18c902e885b42ac4ea8ff9138a235c3bc83c90796273485589d51ff2271446b883b12b6116c24389bd0816455c4188829085a241c2a38428885b10b485589d51ff2271441d895b0ade1f944cc928d072226fa216c8d7012e02b485589d51ff227144838547215627547fc89c511ae1de41e483cb085a2736a20948f1c9a26f2216d0ab13aa3fe44e288d71076256c22d8487137a455c2058831105210b246bc9cd11ae20ec8638e67878e403a4e6d0ab13aa42f44e488d71d26271429f8e6691af3bbc04b89cd11ae20ec4ad853521aa33f44e44eef91ae42ac4ea90bd13923bbc779856f21853bce41d90c7078e0f2c73049bf8a7e538c4df4eefa156275485e89c91ff2271441d90c707960f3477a8eef0a223bca77ad0bd1392435441d90c71de9435685589d51ff227142c1883b218e27344ad88d701720e6c29a856f0ada241c4df847b03fa05f407587c50f421e8c280914310aa44ec4e1915f035222cc0a9828d06c6266490f897ea187028448350bd91ae42f4102883b12b6273432790c7296501d61e583cd00e942f624189cca1571c343a950298aaa08043b39105253a479a717c487291d20ee3a9883b25e638bc4e286fd07960f3429981dd205220ec0628d8f02a247e415292d09c5f27346c789bd2052513c7178907139214f441d864d0ee210e47ee8998a05338bc4838d8f137a0f1c1e58ff9138a102c2a390851b1e26f47fc89c51c9b102c1e383cb28f639327fcc5631d253f760a892229c5f20ec97987530722082c0568e7d1c5e27242b78171234538be6c7883b25e626f43a989cd0c9a45cc22d87711c5d3f3e1c4891c9077372c41d4d1b8b0216142c38d1b13e93efe4968c7d127d3eee1e583cd133a31f44ef4f97931a4bbc50b4f938d6221c27adcd8f29cd3c9e46792ef11c13c964618bc711c93c6e78d8a310ee2))) (q (q (ReplayFast.packedGroup 6 0x3f3a106c7792929010e10687b900860d444778507146227a41848775299621a44428a39133220aa1a8c3510b7a010c2e289e9078e0f241c1894b00f2187ca7c43838086141c518877513d20c2435994ca86a3010c2838a3113d20c243ba94cb10d22214433884f040e13f450e838306a210b44a5435180f20d444bb82f50c4a20044fd43519b1e25fc1a84383808623bc8708a3886a327ec91c8992808713f41a885070706277447d887300860d44283838309fa083410883ad00f2051487c43ad93ba24f43dc833717fe286a021c3510a0e0e0c27e89dd11f608344c386b711e60eb4490888300f224f43098043066a259c9a3883a910708341a88507070613f44c389dd1b8e0eb41e383c91106355a490c9ef13ba23ec470820527de02ec43487a701da3bcc50d43ad875a23ee23e8a1a91e7018c1a884fd130e27742838383041a0f1c1e48dc71aae220c1d6c7b91b1e259c021893d06660eb416882f510022382441c5070911208e309833529550e161c2873287070d4427e8a1686a30e0c283835109250e0e1068507070628bc8788f1b06a223a4441910107be288c35a858500360f1c00983c907960f344f18dc70c1a355c84f90a9215e01ec1ed851313ea208c6c782f508a1220e2838a2f0902278a1c1c38308e20e0c1a8850710e721cc26983c70792371c24993f727be1b4c8464873841a0f1c1e686ad028a138a1c1c351041a10dc46c93ef10c620bc1ef89df103a4fbc43487a712be0ee405f911901420e0c485481d91b2363c4eb89e70176430a21bc47911b10d4628383c9079610dc22d835088cb119423e89f8886f141c21b89e3086e08341ef850714460f1c1e483cb02a220044fa83db081641d23dcc3b9017d10de106876d07be0f1c1e686ad07060ee40a28151017e138c10394cb0a6a219c431884f105e200440e87b9121a242c20593d707b6076421b481d90021db410886b513be27c431283db261e25ac4c480c521f233940318e3d127d1ee60be876d2996218c42a882f10ce213c10381510f722e548a391570e7a4f3c4af922313391ee60a8880113ae0544400876d29960e343dc89a1244625844fc82d30c1a193c60b480187920f2c88244dd8eda34e224dc83b11f50f7e2b38e92870715c41e383cd0d5a39221a8d48f28dd0c261e483cb08b611fc23288ef291e27ea106c507100208341848ef50936081c3b384fd028a0f1c1c1835109ba0d8c18784d30aa220741ef900e903b0f1c82143519b1e28744fd84650b36219c431881d109e1fe491c83511325137610383c70792137419993bb27864c0226ec7670aa2479c43188670ff213744c386ef047a4abc44189a489bb213c40e8d8f0ece479c43188650ff220bc4478351130611949e7873d0e2d0d466c783cb079a1bbc94d823d1d8225fc957874f0eaa46ac163860700c60a3417181e922ca14cc1a84383840e1d9c4f489dd0706479c433886311361fe443984dd224e0ccc4c086ef047a4abc4ce8883a3560a3417193f889bb0d8c1ef830f0d1a137224dc3a5028a1eb424d88d913d22f9c439c3831d224674199836713021bbc4ce449b828a1eb424d887312b623bc748919d06660d9c46786ef11a521ce0a287ad093621cc3b3801b0b8a4c2c23f886910de1e9c406911910b641f4a21809700c60d8c1b3830f060a134ca12890305d250b2439c97711961d9c985847f10de0eb440683332886254c1b3887289370e9424d48738dde255a3d6c01b0b8a084403c90f928591bbe1ba82e90609126e6e390c7077701e414543838a6a14ec2aa89df178e242a184c309124208244418309041a27ac27e8a1f147e20040a284bb147a371c306849b0dde23cc5348d6313fa363c4bd430993d613f450f8a3f10020e0c18483ba8707200451f876d041a27ac27e8a1f028a0f1c1e683830dde23cc985886710d2226c442931f0d1a138c29a87ad147a53ec88a47ad907625ec98e8a3c8ddf28fc00d85c5042201e487c8995066620ec1298dc705110e0e4f583098c1a28f2106c20d13d6083451f84fd143e1ad4400876d129e05143098309124208041dd8337066a20ec05f899512f6084c0ac8d1507061c544fe86258ca251121ddc2010d6a0f241e593212956469c4fe88f308b6523a184c14509fa287c35a82090706253c309838b234602b426992df08e20c2419b93468707253c309801b002623cc03d94ab21f20cd44ca420d900213f40a2801b0b7a17140098767077608248fa820d127a252c49f86f10a76189449a838300f6231c87c847f1252366449b8ef51b1e0ccc6c283ac870724d449e86b504120f241e586ef0706218c2c9845b08ca523c49b4383926a24f435a858110960e0c49481590e2a24dc23293d7039a074c5ca471587920f2c6c7948f0fce445a1c1c84b07920f2c1cc83828ddf16041e383c90796355c87c845b1252164c1cc886710c6213c1c1c871261e192c8828936841b47d41068a290a7627a43b38383017e4734359c869110a10b651c861108fa0b644cc866a87070e941c186ef1472222423e8f84841b47d43b3858109fa16f42e287150c2618943598337066a20ec05f91d1041a1d1c86c842d1322254c4c389891426193c35a86f126051ace0ca81450976371405f849b840e0f1c1e483cd27be414c7a4845b021a000c9a391a70f5a1acc24d47158412) (ReplayFast.packedGroup 6 0xc2421c876f0f7110e610d8e930a6a01d40bb8ff9077202fc0ff8365087204948db88e921d202849978a2e8873086c74980430b9e354c21ac38d061d086e21a821b0872113c2a38743105612346c7854708b60c242ce884d0a021452426c9e712be23643b58cc090570c241e384871b8e275c4fc860d28e91d0e10d844f0a8e10d421c840b078e0f2c2ce9084889f086c021844f0a6a14fc3d28391121d113e21c844f0086243c2b7838f0f49113e10d8439089e15bc1e383cd0a02145468f89dc8a2b0c2402183c7079a42449418dc728d1113e21a821b08720f1c1e685011222125c2ce9090886b10e43bc8cc50a2a14d421c821b0dea160c1cb830900860f241e583cd089e363c41d876f13f21404205914714364a0c41086b5213a429421a8874889f14544b985150872483448d85150a6a10e410d83090e8602fc1b2876f02fe0f241e5844f291e27e4946845d13cd113e05f88ed218e113a28ac53504360c2402183c907961dac28a86511056192c326845113d91946184804307920f34328482b8dea160c1cb83c9079621c442b887f13da363ca4789651a5e237a28ac3090ed614d421c920d04361bd42c1839707920f2c1e685151d2e20ac43a8857104224344598485122120ae1e483cb0c961934228890c8a2b10e428a80bf0e871cc48b046338042004c97080b08a2b0c2429a821b02fe1bd402185cf074a07fc1b286330e62354c28a87fd10160d3c8fe9497051a0b7416c90c70666231c95788ce8a2b0d9437a83c70a2918ce1e483cb291e0d940ff853504360c2431980970c321edc89d8855100a451c4599497066646ea319c43904320d94184876b0a6a086c37a85890086173c1e387311aa618cc900880b0a2b1efc41091c70a2a1304832463387960f24a478535072e172c2e282d3285e040c7e281f5018a15044b086b1075b193442b421b944e10e43a183c9079648343bc83090ed6244c0218a010ab2086c1d6948f13e2118410c83c70e6218cc1b2905c875b244c01083c700260eb4472421b82f6086ca2080bf11ca0b741b2844e8e87289c0218a0108720c241e383cd0b3a371c4ef882b0c1a1d0c8499097054a0a9c25e84bf1fda391484d941306820c04818482b944e0c241e383cb1b8e277c3069087084a425a3a1ca2706120f1c6e389df0c1a3c5a319c633017d19a624b93ea8ca31ad435b8bd888731944184804307920f2c1e684390cd21d0c5068a2f144e213450d849309091d0e21c86691b1e3c6c1cb83091056160c37a88831f2e25bc87888e90e860b5423d88852716278a441c6f50b06363c78d839706120f241e5853908ee164c435888310ea192c249845091071ad435b918521a63c9a415c0431402288c4b588e50a9611dc16a864f11e510e678d8043105620ec441864d08c210e45008a2312d623942a582d511e70814933482b9e36010c41584391402288c51388e50a96117c10382dd24cd194678d8043070619a432888f31076031441584391402288c51389130a96117c103817b06ca472492682d9012e48cc49f48f39e36010c441864d08722804511896b12264b8405f82d32391220e5178a2712e6117c4834651870619a443988830c9a19444b948838b0e3c6c1cb8309008610e45008a23144e25ac2a5845f27a6218c4359143110621d41c480bf05a646741a1928091df0b4c199912491070f241e686b50d6e45ca439c383148910e6439853908be10e2439c3970612010c7cb94db140920ae39e864d145e289c103845f02fe2e52334cf1b072e0c2402189ed13ea27e44f88581109a11dc29b86f52376164c35b886710d621d444d864f12c220ec19993db0cbe22e21c1c04307920f341a8c8010eaa53ca184c309070626c2184c753079a0f2c63e8a2906a228c451c84770086283c2a593d310c620bc3348309250e10b44fd9157052625da216c15110010e0e1a88a31147211dc0218a0f0a964f4c43189991e3619a4216858107920f2c1e690ab147e482c51486f5070621c2334c91d105628a40be86690ea60d4451882010612010c507854b14723c6c23b8a15082e218c4178151077220048d089fb22ae488c4bb482b8cd21d4c48e830906a228c40218a0f0a960f2c1e68c7d00ea05dc78d841725c22742334c75306a20c2402180970cd215d403a81511d7a20049b9466986a228c40218a0f0a961d4c18485cb0b7a4b8405f91cd10d2221443188550eea0f1c1e58e9322d628a451c89991c2e0544334880105a627ec4bb914724e626c2184c8ef06a228c423c8043141e152c102859510d222144158977061228fc3b38872861320ac4bb88ef06a228c423c8043141e152c102859510d2221418480bf0eea21ce6978a38861323bc18488ef105625dc1a88a3108f2010c507854b040a165443487a722321ee2415c83b11de20ac16e8a3890570d44518883b0eea363c4fd88ef08f2010c507854b040a1654434888529e228e2359c04307920f34694442d872a0e6c41d897687071ac4a79435180420f1c0098a3906a242ac51f920d123a0e0c47783ad816211ec6e84383a15628fc7fc8a2906a228e41e383c90796523c4fd846110610d460218a0f0b9e16f44f48dc707061abc51f8351145236a448e855b0b3a0f1c84c8d2b02e22f021c1cff914520d460218a0f078e0f3429f85010b3a347c50e43098142)) (q (ReplayFast.packedGroup 6 0x1dfc1b891da83770dbc98c419793ba125c7dd40758d6e0ccc36c404386a2086c184804307920f2c1e68075135e31f451385830a7e06ec78d8a2f032e4a0c977899107321adc0fd845b0b26218c10c851310e2192c88b421986a201d40dd8f1b145e0f341e5821b135e31f402181972506289c0fd845b0a7e164c4328829085107ee1e383c907960f3424289f908be20c20cbc075037628bc1e683cb043626bc63e8a270792065c50d81fb090a27e422f93dc83f701d41e681bb06a20f2c10d89af18fa289c29f8043078e42448418573081627e42168492832f0c241a88075043626bc1e683cb18fa289c29f8197037628bc0fd8043078e4244902909483f71ad41e683cb18fa289c3478a3d0dfe0dfca1189910cd2212c43191cd0b2e02fc0fd915a8377065c0dd920d0ea506ee1e683cb043601d44d78c7d0a020d44513853f13ce167428a419780ea0f341e5821b135e31f451380430792065c51781bb13f2102c2809283143642741ed89e6837701d40cb8a2f079a0f2c10d89af18fa0d4402181bb08620d4403a83cd0796086c4d78c7d144e14fc1e4882b291d06ee48d8021078e004c1e680b111da02840dd821925063c4a10cc3c907960f342ce848483770f1c9ec419780ea0f341e5821b135e31f4513891b06a214fc184804300420f1c00985910eda46942ba8863105e21540cb8973286627e41c180b111da028478a41978b220f341e58c7d144e363c4fc8879214e28f47ee848e80eb0d4410d8219032e1d4c03a8e93134e14fc73340758a6a065c10c8351078e0f343958e6500ea04f410d8043078e0f242ba859d02e236f44ce4075824a0c243b5821b079a3fe47f980751356240c0bb81dd03d211dc45e80970142234c0b880fc832f08641fd81970ea61cac3a9819706220f341e58c7d073e0d441848043078e39940dd84dd0aea0e2405f83331ff5137618483c707960df48b080bf066616743e141bb8086173c01085c5002606ec2ba80b10b1214040a886cd0a81065e1e683cb18fa0d440cb8a2b1ccd065e1e38351201e0de41e683cb18fa14fc2ac863312261de41078185032e070a1fdc3cd079631f410c83510b7a172c26e86490dfe0df41fd87330ef218cc73343fb878e0d441e68e65079631f402183c9027a15d41fd859d02e236f44c044dd8086173c2de86af0b9e010c1bc8351078e0f2c6a98e61054a4a1c90f88ff0873156480743fb86fa391a10cc75307f60f34358804307920864a7943fb86121dac1a8821b07960f341fd875309ba11dc21c854b0b26143c63e8ff300ea219c432890302ee226c89d82010c1216d41dc9325035246e405f88d3012e049416c92471259182610d83090ed61b6c3068fba8b6b0e9c3dc44398ea60e341fd86b306121dac1fd87530436137423b83510c66164c433889b077202fc16982dd072a218c2c0870d077e0f2c1e687430dae1b64305865f0c120e9c438843920e241a428986750c5e22fc2da44398086173c1e583cd0aea354c21c906b20e6436c289896a8e870fec021868d0e8652ec2ba47438d1a0fec3a9804307920f34399874729e519463a7873289bb26ac26e883b017e25bc97082d511d118ce2a5853f1445137616e91211fba23a221cc21b11a621cc4ab43fb8ea6086610d8ff90432269c1fd944b017d0fee10d8309078e0f2c16989571b1e371c4ce91391341086610c9287054a1f9210cc37d22c202fc16982dd0872086470388ca84333fe410c8e7f09ba040408180c507f513761a88309078e0f2c2ce8cf11b8e183424dd0971e2e1094843443986fa1bfc3bc8021002602c415291772362079c21c873328820c0407c91b288730df48b082a522ee008400980b10b3a4a941fd815124e50fee03c899a86a3086c18480430ca2268c8558a11141a1dac1a88a0506fa458405f83fb05ba0b4c46f8fdd12c90fee24d83cd079631f450083fb121e151c21c864b0c9e49cc4b24439a2c202fc1ca8e670b3a10e224dc47313b510e62c183cb079a406480e85130c510d46021821b134642ac5088a0d06121dac1fd890f079a0f2c63e8a010792164426e847710c620bc21c896522ae458c4f6835111bd10e6021821b134642ac5088a0d06121dac1fd83cd079631f42c8857506fa28046c7927313da429c0a8848e87f70fec86d896487f70dfc0ca87a50ade281429a84770b26218c41783cd079631f4500915722c627b421688de875b1bcc10383fa872f0e5c3b583ac84371d4c184821b079a3fcc749853509361d0c319843900ea07a40ee8ff900860f2408194f30eaa445a319c0970c6602fc0ff8365066e52c23a1c49b0872086c749853500ea05dc1e68ff31ff20c243a180970c6602fc3b781ff06ca186493f84172276250c4028789075e03e4199898d12fe44823a1c439043601d40f481dd1d263fe402185cf078e0f241e680fd29e6143403c81710e8e4bbc49d91331ea6354c532449b8872086c749853500ea07a41e68ff31ff20c2448b8743093623dc3c4838309111e2603c92a48e870f241e5845b08be114c486449b8eda164c43388691136221448d8e970c1e1b6c8968337093510e610d83cd1fe63fe421c8917118611e448d874306120f1c2498dc70c1a42323a1c439079a086c7f9890a889f1e240364439843601d40f48ff907920f2c21c845b08a63a2ca7388e88873) (q (ReplayFast.packedGroup 6 0xf2c98083630b7a0f1c2e283c90046188c9e689348047010c2e780230b7a0a2c14081970dd208f44c243cd80260b4c1ee80bf00860f1c1e4895f0a060f344b343dd818a10c405f85bd078e17141e4848923ba01e431193df12690f361ed903a84c7004c05f86bd04c611a21e5c3cb0026098c4f143cb802611f4240851311d10d2605f83c7207d098e8af84368037100481d401393ce004c216801b0506432c6c7828b017e0f241e393df00f20d22010d0c108d1006e02180bf078e1ba44f390470036008479f83c7017e0f3482083cb207a0f2481d83bf07ba3e32010c043003628342828a2f017e0f1c26a81492086246c764855507be28f200dc3c7008602fc1e69041079240ec37490471bba10b44c8839913ce006c01085cb0b8a0f2c25d8a65097a140c2858171027a286c9418a2f1d42246c0a983db18fa0ffc10089f9135e16546c7817b10c625cc129829f0f223f241588fe4802710b44a380130036171412885bd0c46098a1a4c4a10915004e009804311da279c4ea80430692142c517434987920f2c1a4846888cb142c4f1401388ca004c00d80d500f602fc1e38ea088cb11944a34469817e04c2232c063003610b42e282510b7a0f1c1e489e70c46119413094f888cb3f642008fd482631dd4098443b8eea1892216cef513ce0f241e692ef085a02fc02183c7079a14249419040885b010c1e583cd18fa26bc2858a2f085a0d8c1b38365147a472c48d442d817e0f241e59301224e116c232853519090c2605f83c7079a410207fc6b90cd102fe021850b1dea03fc05f83c7079210ec517877321e211a44748203090243a49448943061219ac303866529f212440318d8f12de10b411a82828613010c285843b0a1228142818309142d11a621d80430a1628bc8788ef50ee614245028503142e03fc05f851308d219ac184c4e71446125c18444e791162034440888f0086142c5178ef501fe0f2c1e68c7d135632fc48b8bc7241614d451a8367157111a6021850b087628bc07f80bf078e0f24303861129f201e44a1443b808614241e685031dea03fc05f83c707920f2c3ba843b08d253e41848dbd0c0e116ca658869110a139c40080c7290a192c3358a0d2506246c63e91c9135d139e07f80bf078e0f242348dbd00861216285849288d310ec6c780430a1203fc2de83c70b8a0f340b884690c0e188c37480791cca283446f8a6912c911a60b5843b1dea081c021850b01fe02fc1e383c90cca116c234807910021c5432594b31dea251c198899088d302fc021850b01fe0f1c1e484930cc910ee77a87750086142c28180ff017e0f1c1e48465299621a4442843b143627bc326866b0c0e184433294f9127a01e4248443b8086142407f80bf078e0f241e6843b13da11a46de866502e2334a234c817008510ee07f80bf08ca010c28583c907b6122480a434988b6523c232430981fe0f1c1e6900c829701e418440ff9dea03fc05f84850692363c68d83ab0752010c4df83cb079a0b5c49b85030a16142423480bb137a24f44a1893b0e6e36642cd892910c61b04417843b0e821cf427584e703a6125c0a58fbe81ff010c07f80bf090a0d246c783ab0752231c46e85030a1609e413b88e111d20f6c7ad9256890b1214250c50b008512161a48d8f01fe0eac1d480bf00861b3c552848521c227e428194d50b6912166c780bf154a010c46e88e911da140ca6a93d511c212144674349a18203fe1d583a9074a02fc02180ff237e0d24281850b094224f449b89430c4a2492250c0ff069247440218cd1059612821a4c0430a160e9407f91bf28de18241a491f90eaa010c2de85cb09ba19221a4c3a501fe18248df80430a06084428480c507460eac1d489bf017e0a34149860b127a24dc4a1893b125a166c315886710c624fc42787f90b1648e449491cf02b20b8c0fc81770691182e13582a30d95182607f85bd0b8a188a2dac991145e4a5450d4485a53e48e207fc07904aa010c4df80bf0d9e16f42e5850b090a1eb414081692196448411d831105fa0cec3fb87d10c9203fc23891171d563e54016822a890b010c28583099b1e447a0cbd22301fe533a05fc04306124bfc05f848513ce010c28589e3040e14244ed83cd0a060f1c8af91f7201a27741e68497032e277c8e4836712163fcc4f544858612272402185b500f2142c97f80bf13ce0b4c88f895e8613010c36788d91dea0c2487089e68613010c28589e30a12276c46c8205061247dc1b1848500c60f341e5860913d60d9c1b5899d121604f463e85732329182646c820506121dd42cd83cd0c16277c7dd8ff30c11182e431882f11b20c2440e895f22c6279a242c8d904060c243ba859b090a21a44eb87a71b1e216c4af45b58086142c2da80430036004c46c807b126a278c4e189d5008614244ed83311302473c0ac82e9297a2674304d1c9121516d62da8043126a260419885148b6b010c285821900861b042de85c5126a278c8e78cd1040e47446c782e913ae26744f3862305b211ac26e91f706ce27aa10cc219017d145697f80be8a270f241e5845b08ce11f4a4789f486a3193c1a844dd8eee4f8a242c0bb08da4564a0a445f956e2aaa216c85b249222b2214c3390fea1f321fdc7510e650e0e871885a86ff0f241e58e2e86a308d415c430988fe10da10dc76723cd086697f804283f7) (ReplayFast.packedGroup 6 0xb4c23b85c501f20a022dec7750256089c7ef82d3123205ec2a984168b6b08a411385cd236224044d48229044e17348d889970b2b080411482270b9a46c409589ad0aa63ba228bc229044a1f1a289c12b045208941138fe31fea0ab47e344978452125a26fc47925b2166224cc18704124dfa236c12b05560b2c46294e5015a23d2235c2cf139511a6114822523550c6e3b3859a862b32ec18d412b82560894113926f06290cbe8d58926863708a41dc90bd0f3d0c5618a812b093211a424743158256165418a868b08d616d423688ea862b165409584df093208a411282270d164cb416087550c961d243a888eb016607a40f0832f06c244cc3b888d5040e234446685810a260c6c1c688f1062a0e2c46043158de6081c1cc858102f6221c2aa8863101e1fe43c8831506990c6e1cc8229044a089c8158fe706363f42289c8d511a2236c1b1851306ce53944788d6d2416387c47144df89be145c0958225044e4cb4160874903c216f4899892e8b7b04ac26f932d0eaa0cbc3a485bd229625f22dec12b0b2a137c2de85cb265a1d443ad8749074616fc58889b52936366428189c08b974cb411382250582078497145bda65a089c11282c103c21d2424c91331375137e2ca82050256137c2de82dd23ee04ac2ca84df0b7a0b742e2c229044e3fdc1a08fe08b7b1dd424c85b50b7a0d8c1b3836514762464a72932d1ada192c9058e1f144916f69968755065e263c9808333146e140c4f28d991431137e095859509be08a41128227265a0b043a8944d135916d624c89f689bf081416e91f709320d8c26f899f29ca025c897459588d204ac24c89f3145a19342c38229044a089c345932d0582239c23587550e921d4405981e903c20cbc1b0898b1352165489989c68b2b0e641148225044e0b743b982031fee3f847e1831b868a0c661a38319063644fa28bc12b09321a2c28b859508d623ac23689f68b2b16fc2e38255044a188c57d451782561a2c12a8469093208944f98a2d11ce0b6c23591371f0e3f0c57d806304ba1884448916f138d11ae234812b0932145c23588e68a2f11a40958499090611bc4f94515922a0d944d4451391aa23441b288c088d711ac46d44df8452089c1ac835b03d21d4426f44a18a8622ca24cc0d10cb6137a245c5bf044a171c30a4469844e089409582c1265a07843a492c50d164b4c234856d0b9911a6095868b044a4b14113932d0e920b040f092d308d2158c2e6446982561a2c11292c5044e4cb43a482c103c211a496994ad0af6089c39882a888d3123423443978d6a0e5a234d20d0b9906b61548097035904ae095846904520e3418343df8dfa1cca095c9791b96256424588f906d607fc234822907be4ebc40587bf09320c3409284a112aa04ac4b48549176112866e5895906d607fc0bd81a3012e539224cc979091623e41ef846906ea25546e5895903fe4ebc40587bf04520c2c092855d238d0f7e24588f912f211a4114830706160dd44aa817b024a372c4ac836b03fe08a411281452356258c4a8855b0666069c4ba87c107be142c4b6448b88d208a41c5813d061911a62e6838d091623e44b8849908d2372c4ac8229044e46c44aa84a112463a0c65f88090e561c8c44284eb12da169c22d85d312b913ae23b84e78aa647ca250c48b12e21284464822500f20a02250c25511f208a411391b112aa05ec6e5895903fe12643b980d505ba510c40588090f7e2214a5680a108f64c9476e8ef90346156467f8666891725c424c8dcb12b21dcc1c8848b11920b74a21880b10121ea444284a11b96256416e8225044e0aa404b847b0cce4fa407444a19b9625644b888c905ba1dcca218809110a08944918ad108f6199a245c391091512666e589590452089c1b191b112aa0d9447c8497827a0c12245c0ad29c911a64b88dcb12b208a411381dd29fe255410a896d08d20d9410488f888d3372c4ac86ad12c6082447c854f222a08444644465844e10b4a5682a8886f08947de442da5c2173218fcadd063d0f7e100855510de086a095c19102550f76114822706f246c21e6c92f1246251449588f506ca46ba1e5c01304220f2c037931124764a821e5c01302024774061923a87931c6c39a8718878f004c28b438387064c321dfc4ed108d0dfe37086e70ebd0d2642381cf21b10c2680e90231e7222547c342638a1215ca10cc03900f5065e805943f201d052e784906d033a3d3a095c229044e1c241b040bfa95a5392032c8a51499010e0cd8c2c804737646898df114b10086754840120c5004e021850b00423bd4009806505b2008c890814b12850196010804308ca010c2858065004227d405f80430792140c7fe8a1680cb008c77a8021002602fc1bf8801079643c40a88a3517f204ac48b8367015a3c92011cef50042004c021802305ba142c47440238042010c23280231b1e004c77a8773004202fc25088e913ea080c69b94d08047004c77a8773004202fc02183bf078e0f2425083cb21e2278c4b788e9231a43a410194d123f6202c401880900ca1ea48a1888501d622b433585030a120c2403e93cb142e281424c8c5c8043010c4ea80230b220f2c0108d8f09220d22011c0130046086416c82628047010c28a8263032e0f346c7802300f224da1e6c01305a616f44b0880102a2533a0cbc591079a098a011c0bf0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x377c8998c45074e230c6f448c58b8616ec311458b912600244628e3083e7224c00481f303ca162c26a81748b17224c00481f30b12162ca5e8574918f16242c78488918706f4461425b805a096c6a048c59126134c00448c3912600242c4858b272923060168271156922fe18982e4917b17e431148b58c1a184456c488191022c3a459c337181d229643487a710ad228e00a807a91273aec2c4858f112610849cc8ebb112616242c78489084a10847088d24912737ec2c4858f091238a470884271a4522361c781c28df312dc33e86f90e65222e1cf85890ef21bfc3e348878aa222e2441c5632881099e6a8826691032bc457b48798d724faa43ac4c722f1216e05f887510b60e34478485b90ea02fc1c5838d10f2247c42d8a3a90f302fc1c0838d13a521d638685cc90e711e42a891f290b71dcc05f8363025611ec050919a865f08a4112832e90af0814075485583fa157465e484d8aa633f2425c38d017d20ee050859480bb01746c348338ee2480a418c0a122611c260c8870906ea50823bdc1910e124c5c25a835c870b1dec3568384905708248cc81be9053033c012456b871e061c2b58c668ad30814a74436186c207e415d91e0893315a424c46c3a53243f4a87421980aa0862224c6390bce17dc873800b001a0fdc1fc841d08921b0c3c8875f0c3e1ddc41e48238bba09cc44982e089470434251481d8b8e17e42fb8061004914ee378853b10e2218c10d48178eaa1d243764801a0f6494478c47f58aa220ca3d5c7ab27151f961c881c68fb317e413f86228f8f17eca5244558be2013415683eb21ee3652009c01308a91f0600992c88f73004c5e247ad802629ca077c01301dd1e9600987d88f3f004ca63479180262232361c0130d85063e009818e8097004c02547898026470a3bfc01325211aee00986ba828f004c0a3475b802652423a9c01324811d0e0098e9c8e6f004c90c4735802651fa38dc0132879060600981808e33004c6854715802622d237dc0131b2d1b5e00993108d97004c98946b3802648ba358c013262919d6009922a8cd3004c97c46558026495209bc013026d18ce00986548c5f004c91d4629802642ea0dac0130369189600988a28c43004c8aa46158026442a305c0130df5182600990de8bab004c86e4025802600922e9c0130ba9173e306931e863f201c40187f30ff20c7a2e5c11319f22c8ca824267837235ec1338d5e83db07ac0f6434584020d122e2c201138916f635b882285670acc70645b586fa49ca2cac36b175d145e12b8ab68a2b0334a07451380c635aa1aac11d06a913ae2ed951c895f135c6c1415d84065342034c15d00d1062e0c584ae892f1dd44984007800e3702236c0071bfd11ae0038d7088cb001c71a4437800e38e2216c013055604ac8e943cd86d235ca1cdc201236d0d1e10293b2868b1d9c9534343a6124b921a0d4b70b410c967578f9a862f15648de426588be3dcc7c082651ce10abe1c580be850b031c3ef40bf892e02fc1578285045217343bc8316850b0a1458888f50633089446b4285817e1734157877904520a1418bd4e5062e3554a20431781f2122a142c319062e10b42e682af0ef208a411391b102560aaca728097050a24ac706892f128a0f340bd877308b649fc29a9440850b089403c828486330c5c21685cd0452089c8d88b1112560d94497431784aa089446b83158b7e171c31142b382560b2c23542b182f64c92157c46502560abc4e389cb0b9e193c2da892f0b7a11dc8f6860716210abe11482270b9a46c4157851505620d942ca42b18452089c2e691b1055e14543ba85cf0b020ac4236812b07360894480891908ee0d041a1864f05a63ee431483171ef90ac615982b1062a271a159c2b108ca25f415985b5125d0ace2e3851704722c42158c2af08da08a411385cd236204ac1cd82250a2a16042e787750562240447e89190686193c23b93d510c621c43588328856308a411385cd23620abc28a87750b9e04ac1b289ad0c9e0b4c23b91c0855f11a42e282af11fa11944be812b0562263a157c5c50452089c2e691b1055e24041598465132d0ace11482270b9a46c409589ad05630b4c27542af88da04ac11282b105660abc7de42b3845208941588fc708da0d142e282b30b9e02fca72842d012e24142de89cb035244f450a42b3845208941588fc708da0d1c1a285c5086e1dd41128d890372173c2c085cd02560e6c16982cb017e539404b894512320c942a981a91fa61edc7c98540856311b42e285cf0a2604ac15882b30b020e6c1a285cb0631173e10382050402241421688c08b971dd43b68771139632ec51b45c588d211b411482270b9a46c4095839b044a26a448a898b02f6144c05f842d138e28b48d781ff0ee6193c16980071f7a0ac418c45bd8aa624122dac12b120a272c100864f059e34f2236c5cd08da4a3c05f446d8b8a04ac155846d120a24bc4e389cb04023a0c3278d3c88db089ca7280970b8a16d409582250b9616f41038365123211b447a864f08ee3dfc7db82591ef9172e2e285b502560aac11389150dba0d947ef45c58b6a04ac11385c5138e24541b28fdf05a628b22e2c5b5017e17340958229044a089ca7280970b8a24144e5817b0402193c3b8855308ee47b445e8607024a0a1407c8ff10e560c322e2c097025608942de83651232) (ReplayFast.packedGroup 6 0x32414e48838ef2220a237c46f23dd14560ab85148d171a2c42d4757846a1d5a4f6c585258127ae0fe8d9093d3150c59c40438066010a334d41f0cd1279e264935a93c70b5c09842ed85da0c1214dc189053522ce4598bf7066a31424f0ca9113c10e0e23f838293c32d9452c82d1166d228e5c68b930b8a2b3a1aac30b06aa0c3a3f7c00d1145048e33f812287b72d9c1ed8b6285cb49f43f782e493bf317c2ab8c4c93bb502c3b38c64884310844cf49db897e42524ebcea304da3e3a4eac71523b9274e137904e93a30c9c19682290d891d4ea0f87529397410c2138efc93932e445a38b64853702fc14d835e84bf266c0fc411d823a07e212cc1b904b2097c6ad44a7894e06e24e0caff066a2b9a1a2c9bf12ea26145a58345138d26fe4e089be938f2d4c5a0833316b927160ff93bb26ee1ad45a449c3969e2e649fe8b8693832cac1b5836516bd26fe56d8ac715910d76177835885f307fc3b48a3285370a6c17c835c937b0d9461249b18aa226c24ddc38b123926d684c91c511b526c63b39167280126be3b391710b3126b62a8854b18a5190e0a8864293570b8c872493f927e163a4c4c3690689145e22f8f811ce609847ba41238cfa048a22fc45f0a2e09b41358e84894f129c6d748ed81221062474c8ed11d22622127c05b049d26a61b59300934f050409a8024934b136426b830e896f1d7c25b49a3908a024436b4609873e1822208d2990821268611a824d0eaf06e43ab499fa11645ac78a40f7806a03dc0124609831a240a04ac1e7012a18224cec5390aa62b4a363c5510d8d062e01293750315266e0c78de0933300749ba4939863224e24cbcd210461108621384211e1d2656174922c9327156456a49918aa6152c567498f8ede530a4c6cb9b0a8e2b522c6c58d25f9262e33c86ae8d8f157456a46058d8e18124c4cf871f8609647ff498792ea26142e28b4a930b2b6456283331591260e81f8ea1080641124c0c5b70b861aba4bfc02b18e525f60a2874292f72d84a3b8b7a92f32d840988b7a8bd317a48734977802a092a27ac05d09ea07e2293c1e709fa13dc29384b692eb2d445b88333175925ce108871b236525c6030877e8d0f1a1c183496f8d8a48b24b6d4d9240e3d524b5c0d1293225a624992dc92cb466487c8964929b1db48d4930a925724ac4a68941068a23d24b3c76d0ec633324b2c5f9118d1c6e0a0871a92630ccc5d9490f857a0a02365c2eb0d6103de2ea890e814b03c407b80350d9602944984963a07e1b4c84744b98ebe12e2192c3251f392586340917e92bf078c0fa80fc92bb01741fc495b80b6092a4acc9551196064a105c20b0381255e35b8b1c92ab03ec07981f892a71b142c7400985d200223c4c0150f11254602e83f487d32d845c083e916f5253e5b0930116f5252e36084dc8c871ddc32149478eae09424a1cf0d1e2e100472c47038c6e1c0c2e9478980161e2249fcc9f0d8e174a49ec5d526511cee200907920fe12f483d4199840a15a439d819892772a2c557833314f924de3af917e926b410c26190468d8b1b2436285d2926317540fc46418c82163a496c507092524a630a830a924f172436649258ed61db464648f781de23da491c7210e52163a490c1e103de237c0ba491f83c607d4082491d841206fa48dc6bb0dd924660b4816f03f100860109058922f0edc8ed81e124f52456399874f0c0a182a489cf0901c203747554911817e07a40f08147037d243e0c481f88f13005c3c441b783d207840e141b3836e06cc0fc42f985f2174a428c03503c22144216490d8c3e242e35d8620920f1c8c33c44f589ea0fd210bc21702052416a1b86fa920705ac0b981f892031dfc0fc48ff822a009247ec39f05de232c01248fb94f62a841998a8891f30544310452b8f2214aa47bd353061523ce2ee919091e330ec1998c0291db3e3c7ff82571f9523ae313889100c923a612f826b1ef1237652b83db14b506be37e8192831b06340c4802482cf00ec0b3816d1196237405881af00a1239e776900b0846402243bce110bce21da472c47f0261238e0f09244908b0e840ac81f88d1339a4344475b8746056c104875b108a05d403b877e91c3425c9518ec691bf04d40a0842c8e0b16847f4441588261c1420a8458853b0a740c6925e91bb216c465803b0caa02c22c5c55b0b15016e02d805703f11d360f49145219a194c22b45fd8bfa1d3494c48db9eb23d5c25e8f5c8d471a8c00948d9811e07e22bfc6f306d215fa312c62519450d8693886ae801300241b0405d801201723e3c0090f8d1126004844886ff00241bf48d58012382a40dc00910351506004854091a7002487a468380121a0a277c00909dd0e4e004839291a300249e048cf8012542a466c00929351d6e004875a91970024a31468180121a0233cc0090cf1232600494a6918f002485f48c3801246d2321c0090c85224e0048e1c8ebf00249754051801201423abc00923151d2e0048f76836b00240da46218012188236fc0090dbd044600481108b1f00243af41f9801207e22c6cd671c863a222c5c763280916260bd86f303ad0fde0ff836513c2471a0f9c00900ba0fda0f2c05304fe4842004c1e50b1607cc44980090e9616242c6875709a2143499b86ec83cb231c75d8dfb1c0207942118d1883cb380444980090e9616240f2858f1b6e)) (q (ReplayFast.packedGroup 6 0x1b63d7806c97f310b41604bed857a1aca5eccbd91e752fae862847b08ee2a72452c1130551164e4528592909b213459f4b0397d631d42a38b0297d714fc2ac8b0697d32b640508a6097cf16747304bd99cd6037476b4ac1999e319416e8ac0970b403480984bd201d16d69628d7709190f1e1e385b4943b28745c28a9f05b22a225e3d17d012632925e2cbc5201d2a6661a8c7905ba2a625e2c4bf20192f061138241057a242a5d9c5590a962c22467c2350372170c9e488ce86870d0c23b94ec976320d46a385e50bda533c22c4baf815202bc0124aff8e3a1c8c3508b40836b08d40dc81b4943b29545b082dd16f9125e36e896d092e512218bce3715fe0c5a165c96d06ca287459d82cb1779287616c8a1c8417082c06393729733114c22880cf1d6d2e5627684b4970b0b6c16b8c3c894f45f4a8784a7200e0b023f2c5710fc92d7e8078f831dd92d460f481e1037d2d3e4c48a1c8f2f1e5c7c3902104ea3a62500c42d21f526f63589230910302349ba433f910226f4500833f06d222024cecc3d192a0dac5854057a532092c97d805708b1194e32987670ee2333a414c0cb10510fee3a483fa931b26744c646518e8e19425a3cf7b1d592666258917f133214c25a0c7570f3d2ce62fa8540965f421c2118f168bdf17bc3924b2b817e191c594c60b0e6528ee51d90609647067c0d08ed2964315642ab8ada963b424c25e909a962b155c2ac853f164126f64de8c4096233acc25e8eb8862f38dc18b4aff8a7e156458f4af5971a04c45b2411f823e4532579c0a101d1272634f871d0f8e1e7a3acc74f0eaa1d6449f495ba5ba435c54546898d124d4a12fc6390882097a32ace5304fa3b921adc2e9132a1d3c1ad424d8caa461a0d7c24d0eae1bfc11a81b9049a092c4ad8757002a005c0d748d991b220aa3c8ceb920fe100484d45338f2214ca478c8f1191d270673288b2930b27044c248b391662722577cac90142294a4e0c9c1066e0cc45774ae995d20ccc5864af1989a302c1998cb095bb2b9456e4ae7842a43e20f9c05d03f207cc06580249227244c07080e31cad037e775900501be3a5256ec38b15b92b9609e88d895bf1b1486c495796c22dfc5a28b811596255c5ba4add827a20aa46cc0af015217548c3408b8116236241bc6d30bb220da4aec3f912ba00540c94ab387e60fd42e091749003200475a8401212d29963ef8a65019e0fe210dc76722e2086a531c73f0ae5297631e912a82c7058c55942f185e20dd418346878d0e2ada528ca5d1482298c4c48a509567033c5594935926a3cfa194c551135d006e822801b1d41025619483270d8a07bc31c809495a302340fc4ac798de39a47534ac589aa15f255ec4d509a60c3a55cc8cb01611a0634084b0956f0c1c6e9830e836b04e40da427784d609dc73c4aaf80160fe2127c757049d2a46a878a909373211c4dc472f8e5e15f2527ca4f14c12aae72a8f0304ea3b6a28bd2350829117e7c38e9904e23ffa132c2650a2e117c9d0432d8d8a0cb2548c16507e6367c2ff832c9517196c06882c894fb163c3e386cc8d331b14194469382320bea1abc357032516b634c85ad0d251ebe3d7800280b7016c9084a758c9e52ca4e5c9cb207d29ce31e841b0a4a11340fc4a658e3211422bccba50906298225cc5790972138a1d9d189076650246654a4d98c6293252bcc3f0c1e30f24fcd2f11749267e4cf89f918a60da460e470b8e160fe217cc36b05f129362f286330d5e191451c4a2f897e417a4cfc9f906d60d946154421884228bc4cf4a4591aa328a18bc317162923b60c788ec947f3b442118f4c947b416c82e84231e0d28ee51d8f15033e3b4a51dc1a103363d62385c70b0f8d28e6391871d12a5077e0f381de946f11c49e24a3595da25e2519c3a102324b324edcdc50161047646d8a108233046408e49b58d5a0c3a46dc9b511b6130c4ed4a319ad20d5c1544a178e3211624f9c9f3142d1bb6162926e8c831ddc376463d8c7a190210bc0c7042d28be7888425210128b613c826b1f5128ae31987e694533a3c9b08657050918863108923017d274e4e98f8e944f114c22892dd03c207bc5f64a2587421b0446a4a23a19e3bf250fc647123528765a982d3165d286e239845d170928662dc8ca293e7184c4f98c60942f27cc5b64a1385a64e72507c7770e65254e1d0895293e341b478f819b1ed1273e17489ce93df283c115481f903e4b724b6c9f113de0b6460a466992da422425e908e8c471b0433445b98b8216e431149fb85b627ea508cbe91d19283e01880331da5283602a948693e327c457e4a0596ca2e4c1b58ace94030dac60d49fd8dc21b9c46a94a085671a2c15949fb85b22a3a4fccaf316360d9c57c48b583c606fa24ac8b51652184c56b42cd859a1252167cceb06090b3616682cf05b629d2166cbeb059a2af24fbc633058d27d657a91f902a219224f9c6110c1a2dba4f8cc1505962b924f7cc15059e2b7a4bfc5b70b82385a162d33500a64ccc06282c4906b172441a49678b9216ec70b41df83be06fa41bc4c112fd004e3458012809702fc025442188b61082312c6370c4901d63b78074878f0f741e345cf8ed6173a3e0d32d0f811ee634587b88f5b16e43d6467588ce20da314c68b0ce9129e345862884b3096425346538ed6259a20ac20122510a7632984148193) (ReplayFast.packedGroup 6 0x4dca1490f3024a14340ad8489018e01e4313845b12aa04440bb897307de058ca7c85270ec20c624c9c62723e24fc44c948ef90c621bc5aa880d266223bc5c083b916c1268e31384f711662844801497d93e618346fe91c88c872dec5998b7d1f8229d2290cac50a42190a4b2c5b90dc61bac17388f988b202444be81ec8eb31cac4b2460fa3e2295c309861106623062290c5210ae90eee4f9860f13f1047608e81eb03d21d6203cc0790776122c4d186e30dd6186c30e8281046a06e447c8a44934701e41dd86c385021ac62fc82388cf712d418544f794523b9a25bc07900e6084411284b7018a1ac433d9333294624aa25bc079266a089403787150d86094486b85c30c0212dc27b46c380f24cd411281370422443c44b811913461b0a35ec3330d7928a67cc8c24896f04dc1088715096d264e3079002912f225c887454b8a96264a507c71d0e4629f24e2cc5318220ccc65b49a1986a30041998c7a919f325c6208333181117165bd8b810b8a2b2a3afcd4d220d1d663af87588cbb089402f80248a4f4a6497d89a1119e149a310c65d0c41266e61e94771919261e374862692fb14a420e48c982ca33442864759926e50dc4b045318dfa14c2162c0bf0c16283a09fc75909ed04de09b82c500de084409f8073015a1b2e1c5804a868b302c5e342c5826e02b45a54137858a01e42848627026d07d61958adb125504de0fa82c501f203c403c807300de04dc0ac82110742232c0b88345044a009408c832b12561d5487d85f385420c121a2c0790622084451988d7065e1b5a18cc6dd289225b2162c1450be604de0fa831901e201bc16280bf012e2cbc10880a70c5e04dc709811906090c660fa80ab014e0b1405f897c858b051497981f5012e2cbc05380ab1c260c6403c81f505420b1407c80f100de02ac1b18097165e13f428385091206189c0bb88d7071a12e44c3834489734d8451485c10b8e266a18ccb2f23661d0c2e3943b09160acc18c938728d90fa61fa88c9002e1bf407d411f823e138a12cc2eb125507d612c81ef03ea02fc06180c1026e46cc36b80c51ad20bbc18242598422040c91881f5017e141c27e82590d5a12246a393611761096691892bf03eb141c5a584b904b203d406281f503de01e40398b2f042213f4284895107d21b2c495c327065618048f146cb84521b2a1f4c62705460b1446b92f30c4e0e341a2898523e22c944ba93a706ea2d3c3324345a7be0fa212ccb4b00f212e410888450206116c1b184fd0a12240c1ce839f04b227141c683448973141c930807903d607a40f38363165e08440a285090c4e13f44b3897f05464d8475e848922fa485446b8375071a24ac5d8871509710b2642382c91516520a4afc95f24c225425a5c50704222c9e5938100965f4994597408f8742211408c808e965f2cbc1088aed02ae055431785bf23a92cbe108930715db13640ba41f7965e18346248bfd18b207dc5e5435792da154c36e408f811e0d5a51bca3715d9183e12a860f0262295a5a0c60d18252cbe6238bc917f607dc62b49c5938a253a593d46701f927164e28fc126022d9c5b789f3234d27164e28b7a94af27cc52b460f8c1e2c9c630460f8c26183c64649c5974a2b545b58ba30c1a27124fcc13113f10e5e1cb8b7881ef03c446580f6964f1844647499993322d1a4efc23d258926b64d689de963f1cc46174a2d965e42324ebc4bf2081117e7c58a770d1e3b3213bc45f04ee275a4e9cb1f145a274a58fd0211f0e09cc7ff4adb8eaa43ea14fc7230e3a19142f2896f15be19fc5a0429b803a0a6c14f46c78d8e2d2c56d491392264ba45938545163d229689a88a49697154c5d34b1d963a425a57fc6451215287e3cc936e93fb27f46ba49658c8a1c9c50f41e583ca25921a1d3090685244e2a98912958f089457f49f782262b1a4acc779176d24f634589f68ca7164432947ad8d161eb247fc22911fd03de1cf80f680130e8400445d18ba224f20c5c5d1031503ee07d89588f5712043d5453b8b0614ea293c74f0a4d268e10889a292cb4d7c4b248fd845223f2351c68b0d450d862f0836087bb0f743cf49ed873227b2592cb25169514f65cf853d17490b3693182cc93e3132c5ca41c58efe07120a5c14b13e10f7e3bc856307bd2b4671f8ad10fc525c686490d112e207120a1c143048e1d543a94a8385aa2a0a630cccb026231823acc7470eb131ce3478dda96330814a014af992c64232575caeb16320ccc57c4b1196223ad239bc1590d8a1cda637c5350841319e3b5866294f30cdc19a8a78922715744894c659cb602f475f4c638bce317e1e987e48ebb07d43ae87de989b1f7c229865707f12ffe62684c3097a3d9a5f5c2dd2969015e86b8ca500ad2e6687e929917312afe6bf8bea82972ffc0a54a95952a2afc5d54c5d989a42b42608f68989b3dac85884bf21692fb611f8bec8d6708fc3594c458d66094a553c3fb299d1176239845d08ea2a9a616c2c3058e0a945a84c2b852a2fe2612cc790c1e31ea60bcd8b055117ee2fd93608d231a441164c158d421c624e4c723139125466a58950981f1de4a204bcd8c5a192253bcbcd14ed129e8be84a69817526406680d107e9129e253950f0b6e4eb2601c365184d244e2a38cc881bf244c06f4a2799da289a5ffc19f03423b52079c0f325cd1ebe38e87231199))) (q (q (ReplayFast.packedGroup 6 0x189c0478211020a4a94a1880c311c6254447f8d5712564fc408ed1f11ffd03ce09b811324a202ac0538079011e0844286942902b6041406180c711fe0d0c49592f30c4e03cc8f88973243a355a079c62701e6260c9f8411380f2189c04781370422044c132816b02e24a8c0a887810a023af408e89510796057c0fb4151822609940b580790c4e023c09b850d096e054410b834315f5054609b811304ca05ac047850d096e232403c82111d7a06bc6a58342822701e4313808f026e084408987810a0204040b5817125463af4081949d023a254405983cb02a209640af81930c4e255c9d38665211a197c30689c284b34a8c14e41518422040c06085010f0204040b5949d026e4a8c0b8888308320b4c12c831702a1096609b8627023a0f2c0afc21104b105463bc8883181e1e044d1815f02a21a0218cc13712ea38842bd85cd0e290c5e50d91f085a74a8c3e1415f8cd219146bc411380f2023c09b82110a1a056c124826502e212dc75e81031192352c1a1811302be4bcc2be834313462c84845415f8c4e04dc970811d0796057c31381510c0a1e7a14ec8810f8509960478100849304dc9cf92a32365091e57d8623266507de3138101266607dc9f88c071ff507de332879527bd06be313933328ae3f6c30790208327189c4ab866527be4e9c2338b3505a62d8a089c01f28c216dc1ea900a82230d8c18240fb96ce2d4c3158b6881eb2e345c18b65166e2e245ba8fc1087503ce31389790776413a047c13701e64a8c000808f0a16122407980f502d6140c07d868b0e2a0d1207dc08f0a161224079816b0422352c07a850300f203ec35f896481f7023c285848901e605ac1088137254603d40b888910a0601e408e871511a215d418b80fb01fb1b9c37088d50c2a27f432b871d06fd03ee46d8a11201d03ce04788910a16140c22d8079026e08442448b27018e029c055925101e605a400c800101fa044448c91cf19a24e4c6188623032612d4423824704920a7429085d30bbe163407d81128033171c11280190d16122c15983f911ae53e408940fd811e142c24480c700f2116c4488211164e029c055813724a203cc48c850301fa06bc605865b068a329429488d30b1906be07e8079035e204413241af8b1a03f6047850b0912084459392d50422023c2858b270912031c03c845b1122029c055813724a203cc088862f123205dc0b48125012e044c07e88c50b7220742ef85d281fb03f43ac857c82274fc432140fd88b603ec22183f101fa191c57f40fd81fa2c8424b900e81fb281445140f3a3661d0c2e38225017e122c159938711ae0d8ca7c897a811f01e409b862701fa0e840ac80f300de01cc0b880f901ea4a8c481808f0f02140424385a30b3a0474304871511da288c0d7811316fe2df45b98b7716aa2c0c1cb41af8c4e398413c849a823b06bc49c41138a021e041d0890302e201cc037806302b20c4409b8211065e1c5447688d10226047452688da823b2e445c18b8923be2e3a089c311065e14040b8815907421f9c730811d0bca0a7c4c5408f81e603d407e8159074201e409b82110a1a232488782250e2a225c04785fc81e703f403c8627042243e487980f30f02121c2ce8a910b1a0c44313813701aa0cbc08980fb15962dd49f885591d36409c80b8cb91f1103ee07d94f8822708440ac8e7d014e25cc123948081f728444b6855913fd03ce10880fd21f243cc0ac83a100f2189c09b84890a1a2c9c46480c71a96443c04b80a7015604440bb82e905fa0c0497980fb0cba163497785250a3603cc1fd89bf0042171207ec079026e03f407c92a303ee0c643c084870b3a47c41f486ed0226288a1f4d1f129190c660fb813701fa03d40b5807300de01e422d848907d2092c979899284972dfc5658b7d16ea24cc5a28b7b16662ecc49288330c121adc2c0864f11dd07de09b80fd254603e403c862706321e04243859d03ee092c37681131446183c24d424b83ee03f403780790c4e092c46b41f78632167424385010f0204dc07e92a301ea03e40b8816b00e601bc22d8079042207dc1d1868b0dda1c5414a811311a21b5c08c8a231166236ca3889fc83ef05c431389a3035e000448188ed1cc2288c0fb849a86334bcc03c80fd00de05ac07a848907d2092c09b92a302e2018c4d18319035e149c00087148a4f189c2ba83171f9a183c47043e987461a2c8be92c50e2a024c02b4319826e03f495180f502e201e44d181af0002058a0d7c0bf056617343968b1e82c705ac039806f00c601e431381370c121c542ba831702c62c944c293a7138e25f44704163862e15d482140fd80f2189c2c68079026e08440b187810b3a03f45658b7523e2255c2ac900127e239f4152864713e903f60b1859d0a021e0403c8627026e03f404b9251035e302c00d88b3130a156440041af826e01e431381630a0203f49288781090e029c055831902d216742d1845b0422268c00083e9164206bc425897287d3403c821909703ef4e9c50981f6835f121c0d7948b07e6222c1f44319a3661d0c6cf82b329f103f6280878100f2189c108930701fa257c0ba80c1018643cca7c82b312e5058e22d8079026e4bcc0b191f112ae253c51a815117a2488c9f841638422122459392f325aa04dc108942921e601e40008163017e0acc1ba94de82c7084459380a7012e) (ReplayFast.packedGroup 6 0x11442ff85f70eba171c320850901f908667cd85db211904161f486570fbe07bc0f081e908a20fb430182850eba171c2e085b7065a0f2c461821901a600d401b850d0b86041417b43ff934e0c3a1f4c6570fbe078422885ff0eba351c3bc85410b4d0f2e30185f705050e861db806486a70c2c1a99352873f167415741019eba04042f183cf00320e7c7b58507157d0e7e00c81010bc624b41e74101873e0404736803907420f2c2138f6a8797040473692a30777006449641019e7a04041cfce111db104062f38101073e3d92080cf7101ba025c0808cd51ec232e4799410180c63dac08084030cc22a7a1d0d3911edd0e7e21293831edd01ee3c4807a873b03cc85b840121410e5e2ef94730c3e2ce46a3439383d24334626436985061d5ca6042c98126305a02cc84715160164164416182c20c9a0dcc1b9007604f40b74167837200ec0b38289036a05ba133c1b902cd087e57e8beb148d06e615381b921e6025c10f830683730e8c1ce8369003206e40328dae83730da41c9801904ce04f4181830107460e7403281b9073e0e841ce8dad1b620c4c92d8b428727261c1b4c1b9046a4d0a1a0c4d925450cbe1228ade863317943d743178412006442d837b25be467c05785d4862b14e42a28ba6814f04f405342d398164b72053c5090a06142c0c2820906f64b7c0e180a7096a0b4c4fb8c7d0ae60a9494342d38032216c104837b233e4b7c05785d5103614240c281c30a16029c06788fc8597488445542b38ce237aa157c01909250a761518c2c82df00640b7816915710a6e265918284cb17740168271045d085e071821684b30a94253424b80a6092601a807a848f176c13a8ce284531b04320421787fe4472108c5190125082e048890283db1bcc1b48b2c827704ec1c880bf00be191c32281a90e561c8c38e801909262afc1c4820b047251cc46685f509de28e40f681e30372378c0e183011b7e37541898a7e84171a6c3d241eb8416483a0d4c391297104ee1c880bf027602bc05486470c8a0a9494388c50c4e22f435d87530dd22ada09dc5df03d608441c888bd107200040398209027605c40d441eb872207ac03981c683d707ac45a4211a2f247942f18c5e8417384463140e5840603920fbc38f030107d61e783d10b6e2aba0f2c2c91949017e1c7920d0ade04f402f91a30919017e0fa813d241a16943bc856f090e216c1c781c72326070c0f481eb0c8e1914057877f03ca017c4e4869f142d017e42d80fd00be305422c405f80be110c1f7832d0cf2283a0f2c647154e07920fac13d241a16942b78639219a22320f2cb2b07e211620d4c0bf12e103660ea80d90351073e41487530eaa073c22c41b1803212120d7c27f2589069611a92c482bb0b745a0815c8327102c237416380ee10b20afc15f0ee24f920afcba30ed62e920adc9cd20f905462ee8690820f0c4c08340a380621e7405141378c760a8c1138703053504ce87180e880f7006403d41138bbe2432088c45108ae07bc568410589a61082069c00f002e01ea027c04f01a5040e28386ae81f70304587406d805601b207bc399072a2fd207acbc712ee1072079cec3017a3972078cb110e762c72063c1fd01420692062cb6d1d222e8a061c6f313d903062ae8545160d02b62a28cad162502ae5ff8c5c814b1bfc4ac408f81920092037c4f1126d006600c813d00de07ac00c808f015a2472047c38b003101ce31385b9062a177c1738a190d761502037c019011e01bc07880a5017e06c4481406f811e05c4047806f0422006403986ca811f023c00c80ad0201023e04780ad0031029ea088a62811f023c00c924324c2082a047c019026604ec00c80ad055e26f203cc7c707f1016e29e8ad88033023c00c81f10492288448f4019811e01e409b82110156140c2858019018a47fc345915d18160f4408283cb25ba05c41c98119068603cc37640198156142c281808f00f20064037807302d6016c07889030972029c51b834306821c144ea91d70b7e511c46b40a78032016c053817100e601bc055808f00f20844060824703ca23a2060c01900b603c448181770156224409b92a302d6142c281808f00f2402c078809700de04dc10882b306ae28444b686dd01ee1c5445d8fc1059603ea02dc0ab112204dc00c92a302e205ac039806f0a16140c047807904223af40818d4b01820d0c061824700b623a2061c34301ea152c8058f551e22422c4b6857d03360e3482e40198156142c281808f00f204dc1088101020a224405392510186031c471834300321c6a055c08f00f2084405580c50d16457408283cb02d605c408c85f3018a04140fa86ec81e70a84088905c815701e40478211022602ac079816b01e20544495822902c50546313933311ad03ce05580790c4e1632055c1370226494405580790c4e023c10880f300de05ac07881f902a21e0428084b90326057c0ad93df2919064e108831112560cbc0b1c1190795057e079811301e205ac04781510f0205c409b925100f2268c81f831928ca303a0a8c079146e4bcc09b807901e605ac047850d096e23240378113015603c412592511346058c4a4832f128a250415986bd125d03ce09b811324a201e4313808f042203cc2808151020a4a94a1880c712a2355ca7a415ba3e211cc9d3415181e614043c081370226494405580a700f2)) (q (ReplayFast.packedGroup 6 0x85e3ac86a70ca213720e7c047042d05d637d86b280bb141c907813d02ea017457381590b3a073c1b08242839f04f400c828506ee017418b8ae7015202bc42d85bf01a609240298e3f039d0c5e2dc817480bb05d42ce9425286a05d41bb80190412141c28085a3050a0c5c2ce805d027a142c42d80af01520e4c2ea8ca508860e2c0db8243088f019479b8bc51345110e00c885b15c90e4e89585c12256249c3e34377803212340ba4361871606da18bc7370d02111c2464285827a1b720bac13d0dba141c09e805f02ea2044711417582ea141c08292a300ba04f4280850b041200640c680d309660e2c14281bf09ee1d345164285a86a041428392a300ba04f4285805f04120e2c0df874d0f8628b440886bd147a0e9c732418d820a04f4104807100ee1b2a0bac50b0a0e017c1b094ba820b006442d8adc80df1b4c690939680bb1404037859d00ba07bc09e8285230d01761048501020a01bc2cf805f0aca0174385813d062e206a082c13d03ce0824037859f0a02017c2b28185020901be280820900de05d40f48445031905d6280806f0b8a168c09e850700be08240ba81f909ea01740aa84430f3a14b41bb870a82eb04f40f3820900de168c280805f030a061c082c70b00aa05d2037c5010a160824037816b00aa4d8474785c1072607e4225810480df08242d38745027a1404283817511c646640ab9387095a367c2e085c3189a01bc297912a87eb1f9c21043f18066364a176c2032819090e00c885b00ee01c4317418f8032216c22280550c5d063602e83f482c30064011406997c201a40b0850b17bd05860348891003229b46e78bcf09022f0c09594c90dda21a44428161014e2b84a898be50eee1a9c32386451236181c3334161977601a44488bc306ce44245f286a7297501a60348be302c22f3a034c3bd00d22f3c5f180191f162f5c5f086750a022f6a034cbcf17c601a40b0cbdf1b962f84306801914da1db49858869110a11fc7c5866680d32f8403483bd178501a600c8a6d179e12045f1876b02560b740ae83370666085459b8bb502b2140403494bd21f22b840a08135105221140c6824302c21cd41f882e305d20c0417e87c11776056c1ef8be4831b05dc0a0812b024a2b841d2801914da06340c7910917ba151c4f5406997c600645368bcf0902057419b8b3706662ed40ac812b00ee01c4440805f0c5e20a4176806891030064536848102ba0ccc5da82dd0c1a2b840b886ef177632fc40488850ccd215e35586a10c5121463b293048f370f9c023879a9067169427a46939f5a067479642859d1e4d842e0828519be112c3b0400180021a4a18cc00106310e5e000839682df00040b7420b8002082a045c0010115044e0008112822300040884079800201e2039c00100e503f600080fc80df0004037481d8002283a310c0010c41204600089fc9003000457f47e780022b4212fc00104bd1a0600086808f8f000452e47c1800225720d9c001036507ce00081f2896f000425b424f8002093a385c0010e151ebe0008a448f3b00044b041198002046231ec0010c791e5600089228f13000449f44f5800213d23c0c00112311d8600089028ebf00044a3475d8002241a3a9c00112150176000805c8e8700043e34449800211221bfc00106fd1cee00088d48d07000434147378002234238dc00111991c5600088ca8cf3000433c470580023362380c0011125014600080508dbf000436f458f8002163a0fcc00103f11bb616e848328ed1b761c585608b2b32ac65a8c4f0b2a2c5a36bc01914a9198603282a5091a198450e42638a16098a35eca5713e62d82359c00111a51a46006801d0c09183e006860e8bdf176c2f7466986f60b2a330c4a71aad190e35086ab0ba5190624990368c7f1674830462f80020824480460f803a30aa009c68b06ea0f1c14988351a8e03240c484a70a2a269c012830f00ee24840094609871a2b8a302c6b30f81058e94d823d0eaa0a04163806902c517ce306894c8b8f0e2c55e94e285db00041c594bb027a08243bf898105da231a2e2c43d156516fe000801902e6230a2dcc59d2849040e28581028ae7231449e80648a3712bc080442780322afa164cf4b1c220aa42f3931b1e96179c1e784271ea21ab416444279e96384415480190bce0f3c2b3856d0126124c28d42c99e96384400c8ed1084e10947a78f4d09260f7c164456f80e205d21e6d32b079a22a409287f913560c2a1acc6fb102d0b2e149835903d20b2a2a5c07100ee06322a2c23f17f107c616a80b910ad078e0ce8002800300040f881e30a8a2bb493280008a8b483c00045418032019229ec07100ee009229dc4ed086514e6369827d26d9114e41484528a530374a704261808e17c413092768a4f04343af452583363bc2290c1ff1bad146e51f8f4e8573193c15c411d9d0e047228cc5c327260942277c02318e62a5220dc08d1052106a265c03311e64d1450f87d288df07a4237446988d21cda0f2c0d103c90d761d2843a831306241ae44b9840e006458c44b78eaa29ca24bc71914c90ece89283b287470e8c5e0448b8b9a2ec20c5c701031511be42890c888cf1d9c29d41c5817e0712228c47b08c631b221dc01914d510b60318adc8833025c1a342eda2820bb445843e98c7e0a221e5cac705050cb661d848318790a160828d470cae) (q (ReplayFast.packedGroup 6 0x1f542758e0e810f01bc003932319d1010e236806f01f2216c01a80430baa537402e818f0911021600c826680d701ac3968085017e1bea035c5cd1a8e01aa042c3190e3a1b7a035c6fb0bc208e404885d2805f089c035821103a201bc01780f901060a94a6e81951c1e36d46d18d650492176c0428d8c805f0744017408580de03e442d803500a605c40128d3f1aca04241f8406b83a20a3c70281d1010a33a404388190f26205441281d1000e19f40378db5054a368c130806b1b1a37e41128d8b0c7217b429184a90ead021610881d100de03e4041803501620174042806f006a03e404180b110b6001c26485830b0a160463b8c9118fe1224643855709e212ac704882903650216037803501f2020c058805f0925020e04180850ec10ab612a824b11ad0a3e037828f007a17a4003428f855a0a3c69f42ad80de04342c3858500323594156803322220fc43e58195000a1e1c41f8043081e53742d88ce9008e0faa156c5db044e383a147c28f021e212442087d51026161c2c2817119d237746b2804704e200b41f585a9045d0a3e00383011b99095e0038257060213846e6425780de001c6d28d3e844f001c051c6e9011b08e418c8d4680ff1aac38c406f800e12bc003806f1c1e178423682ad0146089c18b8e0880df089c051806f00fe1f4412b407f9c121e3c00384db099234fc1478e0480df089c704846d00fe028c0378ce9080202346f9406f800e028c1b08df3102236d40378ac71b1901be037952d10310d86003846d00aa283440887230e3a01e4279858e851f12fc24f4227800e083e2f2872b106a35e4a6786370e56134c1bf88b0833715940c3820f038101fe03f81d11a7e084405180070b0e160c2c28581051e066c704819d16022c245838909090e10946fc84130bca4d3439186fd044d066e108859d051e001c2698581000e074403f8d3f01462c240cd872f1bcd0a3e03f82110b061604147859d190e061c4dd428f83a2084405185870b023824147837706c231aa1bbc1d11c12084403f80a30b0e160c10781c1030e31a41b0c43d062f10946fc428f80fe001c2c38583051e017c10781c103d2061c2458c68851f01fc2c185810aee321a108c007095e11b203fc00704220e7c051800700fe1384704808d884a02346fc42338032123203fc00700fe13846f9407f800e01fc108c4e108d901fe003821104661784147807f1bf20ab631c934d1af21c743968723017e1c0466185ed168e10fc3ae428f810e0d82119c2111c1e0f8c40c87d5051d01fe40a882510321f542c3858300fe0f0c2d582331ac90a3e7078257aa5636d2113c493091a017c21f8789160908462708006821f19dc087840e83a312bc00340a3800e12bc68b40918c6e1b7a043c5870b0a0f92021c089010e010a037c5870b0a2aea021cda300d637e2017ce0f080233a2003c09100de179c99d802f2a12483c00687e309a2131c003926121fe4d32003c0430122001c037802f0146179c99d9509241e131c10880dd001a1f8c9ba85850b02074427e8ab0842302f467741d189f24d341ef944b054645f453740a38146089c2f3933b19ae335468e80470c72161c2c2950921e600346808d0726ea218421f87cb000a4d241f58d2d0bd6044c651402f80de010c04890f3241e12ec0178d011a0e21843e5883f093a131c693402f80de010c90784bb21e600bc6a48d6f10c21f2c41f849d098e38aa017c06f0086001c90795090bce4cec212802f017a33bc2668cf4805f10942f390f3241e12ec01784c7270638ea017c07f0b0e160c24e884910861ed43ea882500d60f0c2d5802f1a6a09b48cb402f805e21846b082a31ab1028e2f3920f21ce12ec013846b0bba44443e5883f093a131c232406f88da0f4c1568377000e010c0e887391c1e37742ec82790da608441b182a31aca368c0188257104601f43e587d10b6616c43f0887d051e45b403785ad05aa028c2ae83cc8423010c00382ad1bba0f4c70783770122161c2c18de7062e38246b282a904ae208c3e585b30ce21e1c70282111bf201fc1e143d3855a0ddc00380431bba0f4c6f38317073e382218bc5830b021c3c0d0831710be157a1e9c5df07a638242128df90c72385a1e9c5df0e620e5c1e0c6490dc61bac39d43938c6e1acc31642ad8122345a113c227044a04ac68782ad1a110dde236839f0122010c0038d171c12130c69f85570ab237746b2826b04ae1f443ff8d431bce0a8c6d1807d014603741b0c17119d10c5e3ea8d6504af177413591968137177c3ec40078032024402185870b06160468880071aba026c6e184251b7636d431c926519aa179c90783d319c236e425d8d3b10c206743e587d3000a21741f3855f1b921c34651409b9a0a001a048c091054a161400c8e1108da0a9c249848d22c245f42808a6e812338446da4043808634c47088e14808735f40218e330c720d8467d8437043a095c6d580191b02024c7128e150122026c65c8e4f1946124c15183de84af01f410e8e150123010c719836119f600a421b90f3241e335408084bb1c4a0f040238257093e04349c640438b063854879920f020212ec6be84251c96540c720849f0086210c6f7882505460c5a046c4c5087a0234048883309110d869328e14862f01ac6d5428584da08ba12bc4c71c81082e046820a8493161c2c2825708a9) (ReplayFast.packedGroup 6 0x402c80293230a49088e3e882b31d323e1c111902319b6261c81042239f0e1f44159827711e504be09782232046135c805422385663a6411183c31f0d088e7c3900b0bba0acc74c802d0fa221f43e987b30f9620fc80e8671025e12ec26c84d11e72088c80f412fa03a0acc74c8359204619c47c3802d0bba0e8479c810d09820f4c3e587d30fa220fc3d9887d094604bc34b850f032a1524386857b203d0f4e7c3835920460acc74c83c384ca3ffa1d0d0f320150d661ac83a11e710ed6875900a87431384805435985663a647c3802d04ee3ffc8059179204213ac3e98799220601e480a42b3a0164d44805933f20463e1c2ee81711e723ffc01c902109d61b4c3e8887d05664ed480e424f8e3a093a114c2370e621cac114823905934afc14542298e4e1cac1148a250bbe11a20a8c0191a0a1cc4a8c82c902a20d6450e948905150dfe5508c9305ba30fa1accfff157e15b49078ffa82a31c9c38f87010bbe054430f42c98e4e1c7c16483590bbe1c6a1acc39f270a52244c142c98e6202fc3ac81518e561cc405f837f06b20b9c12a866f0592483c367870d208e05447c6437f8e3e1aca164c4d50c110a76a8a83d912d100de00c80d3003e4b141bf807b058600e401b829305460a7448b82c90a16124455288e920ba2b8c4df42c985860a8c48b829d05264b1434580190c4e287446b83a10a02141c0b083b507fa0b242d1863f0f3a28ba1dac9bf061e0c143bc829f0d050e8650e862709224f7c1fe89bf074e2d6459d89b516c61af45298b65159208142a790d486ff49941bf43938c1a41ba1bfc2e70cb21eb4345837f0c2a205a1bfc0190e92452c50e82e711ae1d5486c864b258a018c6ed837f01c64e9c24082dd0c1a319c5b1888923be21ac5b3850116d60814113437f80321d248a58a1d05ce007c9ef801925ad0dde2858aa4814b029411c436193ae410a090c12106150d5e65993a9189e0cdc5c7823704710cbe23c8cae86330b44a214317896a05949a940a5951a189a035c5e321ce004418b86fb00d60e4c1f0406b8bc6439c00883170df60f3c035800d23ca1e7c2fc85f50b6a1e5400c8d69014a124a18bc5e3079e33dc00c850509250c5618a8a9715362a8c524840b06d61f2218ac463160231a441d8c7086273c0477f8f05036e3b6a134c7450b4d07d62838877157d051e0da8147058d05be18a816f174106ce7f79169214903ee7168ba70aae2e32060c0c10a8e03ea060c0c1191501e67089385062643cc0fa84af0bce483c93290e700160c5c18c80f300f20a8c253832f04d2351c1fc84f909f606cc3c1828b076a37141b88b2714a109a612a929904d10cbe2f390e700160c5c03c832e8633179c873800b062e0c6403cc7290e4201e42798bef0f290c662f390e700160c64197cd470c920fe4279873a8633179c873800b0022483c0fa883d1a8e14ac1fc84f909f6244c6e28782862f26949074313862645e20fac4ed098e07d2189c5e30bee43bc30f800b09f64d02160c6530b350a3e2ef828a84df248416340e3949e29e4071426da5ba289a130c8470501095e0bd80fd0ffa0d3a121c26f0bb6265a0e7c5090a0645fa071ca6115260cc4540400581c63d14002853528360aba002cf3f1e52073c7678f3504863d249cd87cb000a3d1ca84800d084a095c7a142439e6a073c7678f4701c63d1412185df1e7e5424907800d002210947a1863926ea20f420e843f08821f941dc81130dfa170c2fc8701127a0a043bc835680d701ac34f883484af090c73180e31e8a33549ba8ce71e81073e7088f3e81c73cfc2f380e31d9e475479f40e381c6090c73140e39e523cfc07185dd0a35038e79a826d01c63d2400c885b1e7e073c2118f4108923d0a071cf3f08b6181c0718f34849f1c8c2c742498c1e3682121d2651e7d08de00c885b0b6e170419740e39e923d1420180e304f6018c43b828b14a9089e23e93d4842308dc4568741064103d60f488f880af03d402b41eb9732147428f824e83b7176413a84ca83a309ac99341c58cb6129ca1383e8826704cc9f7416f8aa22e6a01dc03b02dd06de01981b68383331428641b791e61f4c3d987cb107e2ad443d8549221906ce7408bd90366225481280dd1e4506ce77180dd1f11013e220804e83532fac5214197945e0b220c7c243297904a619281291ea904ae155812b0c65059e08683f0823b46548c981b70485001e0039330821f001c3e240fd800e076a07cc007114d0246003887080ff1a8403f40878032216c09d808729ae0a2c14180530efe08241c881a90e5607140b381c2810f0824043813b03d60e440d4801910b60e2402f872b0e461c74322829f0742124c40f88a508420a94330846f0e960b02043c1eb0352006442d805f0e561c7424980870d4a1a6c07e85031332065a043c05f00322afc09d849303d606a442d829f0e560e441c48181023a1fbc0cb856b0fc501be10481c1095a07a41219198808745f42e5402f8bc219e42e94007844e00bc037800700864c8c6f940438422010c03180070b0a07441cf8e0f1aca37747048275010e381426484ed0a760efc25a82871b1a4b346e683131691021e0e88e0f0086359413a85db010e001c0e88d3f09b6383c0218d6519b61f2c41f810f04ad021e08684bf2689010e0178007010e4cfc6f98d65008605c44138d3f1bba))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce1fd8914807300e4079412b8eba207208fc3a50765040e03593b881b3216c4d340d383fa036204dc25d0bdd013e323880080570ba419340239b9600640158485004600ac00c81710206013c18794bb05460a9c1ba8d050056499400c87ef02e2040c49a8a2326ea45f422089e1023e1d82027d2651ff5008e015926500321fbc06981710206013c2dd86470bbe124c2ce85070a0201748bf94dd11b6008c27b8358809f00ac932801910b605ac0b88103061e0c2c15182a706ea04ac04d9393145604fc032804e827f45f4246404f8056499400c87ef02d6104409f85a31cc2006442d8639009e4dd436288f90ec104fe157802a82570e7c015409ba6a6138c46d88b2805749940818171013604fc0e5812b02d60064187830b06ea0a8c01584a70dee4a6420885070a160c5c4e041cb907205c4081830f054617f446b413f8032034c0b88103027e072c46286270bf2334417b413f827e026c00c87ef02e6235c125802b16be239c55f859f0c724dd420e92dd03d504fe04d8019039e199409f41cf820605c400c80d3118a189c28581cf0dee0c2209fcb7d14aa11ec01f409b825600643f780d302e2040c00f8065143a00dc96e80530496026c19293f704d627bc3e8851905ee1fdc188833b0da64dd4516412b82e2040c711926502e2001400c87ef0206272c3e18f8d208e18e471388952081040e0ee813f0402261c99f812b0bca00640b585070a16140402e810313024d849d583bd11ae255c0f3866484031cac3918cc4827f04fc10086e70f060e0410086e7027e4c643c14201930e077409588d72296006437b802b03cf00dc032413f82561ab409f41e58dee00aa0eec0190256124c283813f102104ae02985e503ca04ac0ee85090dc2093c40841e5844a170c0f2825083bb179402981e713ce0804125816b02e64cfc0ee83f50c2e52820eec05303ce17941dd81dc84031794269872b03b9079e38e80530e461d7c39680bf053d07962e4867f12dd04fe3538019010e1fbca6e816b02e605c406992650d421cb405f829f0c8a546438e87230e5617943cf813f0926123428092c522fe111a09fc743017e070409f87891bca12dc21041dd8a321aba074c01901d1064e33c85ec81d3164455f40c78716126202dc05b174a0ef41f181dd16de2ea43b9805b174a080402f8ad903fe031c1d8880b01d214d441883dc81d3031c02d8ba50402017c56c81e705962e442ac920f20c1031e02d8ba50402017c56c877903ce2dbc1b28b5d0dfe031c39986ad1b0610e45c840c78402016c5d2805f15b22dbc1b28b5d03fe077429a8563173e05f400c8a6117d2064c063812501d210bc3d140e980b62e9488c80eb01d22cfc05d806305262e1c573859d12b5064e0ee805b174a080402f8ad916de0d945ae85350ac62e7c00c8be914c22ea43db87bd105e1e9c4168193223210ac5c38b3f08120a4c28081e483cf016c5d2838d03cd0b2e02d85071749080602d8ba503cf01741f041dd97522dfc24083dc80b72ea423b82cb15b2016c5d681dd03da2d720eec39b00b60b2c93183e080b70b2c56c85911752057c100837d003229842bc82cd07360f5c6fa817703ba079c5cf805b1a9e2194434913b0f4e2bcc063806322910e6e00c8ba914c20b2c4268ad8859b0b346ed420185962b641cd8b910a9e2d745d48201142a219489d801917d218641f5439b96ba0e6c1f5c3b916dd0e6e1658ad902f616440af8ba906ca11dc2a9839b024a0e344da43e582fa47aa1c2c6fd0ace0e12165c3dd1b962dbc1f28087175a0fac59f82cb10e50fae6e58b6f040e0f945d48087175a0fa632787f487cb372c1f1c0191bb50b2e4a483631bee0b2c8a982ef019a2ebc48843e1975a2b6400c8ba916de39dc53043dd803229821eccc1d18aa312a1e9c69d0d5218a2056cb15015a2c6a0c2c18505d222da1e1c38d293e514c36483dc82bb12040ae412b82563ada1d0c5c10c7a14ca1a1c45b07420d0a1dac4011a650e862d08abe86b33bdc8138425203620f48084351817229a4a64860710c6450c1a882868573193c3d087a92286222415c92a90cd50d069a6842085671244552803e8477124c01f4223a93e1e7a0fad3ed06ea26e2008c00b002200344d340319f3600c478841c797462db459d9126825f1ba4650411ba7e60d040e3410b88b607d2083c5e10c3d00fe8058223021621d4097402b8056140c3138358805704bc01f84bb06b212d41d08109002e046c08b862705663a6479c802b1fee0d64374823b20463ffca808f8704ee041c7e143a1807e12ec097835922fe16ec3428c9d288e1aca1acc10b044701e480541db8da621b2085c2b31d3240847c38cdb0fa61e6401687972206405201fc10b1e72076c805803f20423e1c7ff82230bd2408a111c5db025e0acc74c82650da61f443e6887d0f164ce429c8ff713e240520edc10b076a3ce2085c2b31d3200ac09782230f623e1c1ac9023025a042c7fb83a12042402c0ed84c7172a40521d0c3a1025e0acc74c802b04461ec4092812d02163fdc1e184b509e209dc281918f0a022bd48d6816511650f0e1e1812e87430acc74c802b04461ec41ac812d02163fdc811812f074213b425a83c3898e402a1d0cf8705663a6480a81db2042178c80541db8802076a1acc2230f620acc74c802b025a000c0858ff705fe) (ReplayFast.packedGroup 6 0xe2c24c86f702de03ac9d380a909fa2df431384930692000c708811a81d737145b680731756141c5d18019128a203c443836700ca2d6c334915325be0bbc0668bae8123315403240738a0e2e8c0bc8b6d0eea006452f807306c60e441be80eb15ad01ce2838ba302f22db43ba80730122006452f81c90dfa1bfc0438b9d16760f9456b4179870e32ec048407381222514039875881d753ac5ad40918032297c2838ba316fa057c98588690f4e1bdc06383b916da021c56b80a10122446459d83c7167902c60438ad681231dd42c881ff074a006452f8a3723e616640328865078e44ec1588b5a810705e405880191276020c578805d15d607f445980a1275203ac0098c1d10a227141c68091124206a4145409181062bc49d480191276017457581fd014205e405888b301d6004c60e8851138a0e34628876b17ee0e6435b806300e2268430681b70cc6222443f87a90122039c37a80b31896215c1ef41b7871a216c325864d0d22310c1ff81b3958e4b12075d3a902f202c462880191276020c578805d15d607f403494d301d602e432780630f5626820bcc019127611d44d040b18162006449d82dd275102c6058806311660a04358828a81634ea400c893b01062bc402e8aeb03fa39dc57989c50f421e9c8a18809197e47f4058838d2752006449d885b11661bfc009829900d205e429e80b90c9e0adc1468188833f14d41b191f2810706cc4598591003224ec42d80711342020c1c693a9036e067c34883ff0d1a215c06882b305ba31445fb86b70be5067e00c93a91276268423f8063040a01a4a6980b90c9e03b43d587a718a221a40cf41b79166006404189a10b221d243a886470e360f543a8874906d2071432d84910005020e4e28019127608149d4808300d2534c1f44083a752006449d89a108fe164404182dd0475020e4598591036e271400c893b134211fc038885b18a22fdc04186b70c1a0e649f7894d10c61a34048864b0c9a1a4462183ff054645f20d9c8b3003224ec9d481b305020a2c1208238836701a4a6983508353215c67b8ab6833f006449d930d134105e600c893b00d202e4459817915e211e40cf93a929a61dc415c81dc833f006449d885b01422b745754179a75203ae00c893b00ba2bac05081fd00d202e44598dcf08f603ac15c876b0ee63142094c2b9223102c6614833317e5020e37886f307b10206040821e8007000c3324081835237b2029ca67177a0b4454340038032216c6ab93df000600d404182ad04ce02c44ed819507160ff41d38053004a01440848471043204a2029c0531aad000e6ab800300a7014c14180228007355c0b880030c760a8c187802307965282001cd5702e20aa4001863500460a0c1c6896717de52849be82f51d820afc1aa87608007355c011828305520e341c5837507020d8c9ef832504d600640b889ef0fa21fdc3e587e110b6000c0bc825325ba541c3488421145a31bc2ed8967041e4fdc17b88f70da6042419e83ab075202042858aa915823d5409483cd112a06ca040c019154a15f47aa84bb010105e64bf82a88007355c01187d10fee006411e819f0006141c22f8d7527ed000e3e987b30f961f8400c8ecd14ee0d0c5388f551fd612e416089b10aa2219431886f3140644ec148868f02f2000a0cfc31127be1b3c19d415d886619ea056ccad015902fe05f8b2882a317dc11c41318bea08e2091c65504e609c472f40e981d204c2082c1510e6503ee0508850818f04140438105018e017407d40c782460414063816e82470174082c123020a2c84567855d1725048e08285070d8d04161c6815d020a06f40918535131a15645c680190dfa07240cf805b16f61bdc313849307262e8a0cfc6fd0a6a07240cf8b590e7e0ba40a28b25000906f6082812302ba26342ac83851719057600c83bd024615642a381bd038629645ba8b6502c22e3c05084750a16016c27b85011712057435a88b30666273c5ab817b06ca32fc8a8880b10061cf40e687f905ca0d320e1c1230ab2151c0de86ad030106f62838b8a8247041456a8123159e14fc56981bd0d4e06020decacb020a2b540918acf0a7e2b4c29a920f0a021de466286fd11ea0ee401181810d421aac298871b0b8a17b44cc86390036195c4a9898483030e341ef4123820a141c56a41059322154c2c8801914820814284805b0eda2b5c5658227278e21a432684fd110a2b345658a41092a2b5c249931d05a62b0a054c13d11b101460c094bb00ba06f45b581050032216c0ef803500e21dfc028813d01522ebc2ea8123010e22c20c0d4bb00ba06f45b584d3071606020dec05d00322a3c62d89fb08f608ea028c01900ba2a3c61d8c5b090201445b589fb047501460de813d023a0144043826280a30e2c02e849903e201742b58209027a140c0c381df0032216c1b181c30932467c46c80af00a2188ca5d83050d520a9468186e70d120e84a5041f183be00645478c3b24a211d4157905c837b142402e81df037a00645478c3b010e38444d68475055e422a0efc38b027a077c5a8818f0046461a0e6c8530f5213a40ec81cd01d507ae059841916a1079e55f803e836f1dd44ee406d808e01b20c2c3750309050e25e81b68017002c0a141dd890607c20abc1570add073e0058544839711d4228416b805a0a1209fd265145e418201ec03d0739)) (q (ReplayFast.packedGroup 6 0x6404c802b196a494c1c680a682630e9400c8aad18f204c4a6988e5026d04c6504814d0c3a186c2858caf02621ddc1c686a70c1604120a6c163181a041c653809f162e282408f8283196a08d493693b0826f142c65741078a06041a098ccb5013e101a083ccb30152202c435876f026e006455680eda61631e2054c76f074a0064556809f162e07f429093b1075e3e2c0988cb4813f021c04f94bb0a0635d204fc019155a3714627805d195e04b404f80090152278a04fc05d195e31e46538019155a37146278203010e32d43b4812d029a14d42cc886f101a027c6068d99193625ac034831906c6041a04fc019155a37146278203010e32d43b4805d195e04b40a685350b3221a43d3813d041243e404f806301da1434a6a8f8a829b05346e28c4e829b0174657813d074a021c65a814d02c20e2c08e414d80322ab423c80a9110d052e00c832f155904b600c812d1559046e00c811a827f1d9c2a884de82630f1c601412d88ea31e204ccaad2762201c3f9802b01321adc0ec80b901760c8403481a51935027e05c80bb00d2277c64d4099a762201c3f9802b0132074c0bd817d1c36309c65582e306ea1cfa04cc02b2762202c3df836b155a080c1ca80fd026205340a98ca7013247a409b4099940e282c04f80990f1a1ec409681a70aaa04de2808cae8263053c015c02b1819047e1c68216823702a458b83a506ae4ea4015cec102b22ab41d280691f16047c65a8131235600ac171811a826332d483e88032286202c3df80b9046a0ad4146813106ea04ba098ccb520fa202c3df835b025f2154613411fa72608dc504879e8237056c61340a9871628240438dc5189e046c08f8083181a0cc40548209027a31e4004807100ee140c8cf830f023a012c3bf8c0b0ba204bc6548d0d0005047e08d8019155a37146278087196a0614613836700ba058c657816110e5046e6e28019155a0e2c0348107989e282402e80a918f232bc031838281ff22440b040e184824b1206fc0dd14a903360a18f1c818b179c08583ce8163008ca7c404b827a08240ab882b00ee012a053c2e3060d00be01786e5020d0246001843a810b1afc130404f82e2028c2ef804f086a533a027c085004601d400c885b0efa186c371804f0f5d02160b880a30c5a04c46518795061d01d603a82a7010a028c18740758122008c03a827f0032216c05392c50c1e1eb465187a5010e142403b8071031615d2053c01910b6008c13f80750c3a186c04880a7055e0f0430d861d0032216c398804f00ee140c15485fb120a114c09b826c814f18e49a6824919be1aec3a98621089a1d82048c02300ea028c30d861d055e4d441a0838d058901d61578427004600fc13f93510032177c1cb8341084201d4124813b010204c4a39879502e2052a03ac3b9068101ce0b290d90e8e1b040e0400980e62e3c0048ad700ba2e8c0488b9d0a6e006452f8205027a03145b680b11756029c02d8597075a1a3c4338b5b113601d43778b4c814f002456b80a716b602445ce801914be01745d1820500e62e3c37b862b0a062e5a058c009016103160048dc515ad02460048ad7012237145b640918032297c0048ad700ba2e8c102813d0412021c5d5818701221bdc18d88690f4e06fc04b876700e62e3c2a6894522322cf48cf80af0baa07e40f580cd00c60932048c00907162b5a004c01914be065406f800916b605ec0488ba302be145c5d583b9167647aa048c00916b6046c5cb80df00b61ad40398b8f032a08541de8b3b01224e9c0628b9d0a86444c4f48125175643e41c68b7d0c4e0d24951863f07f9031606280df077a016c5b6876f032a002459d8b5b0032297c0fe8073171e03845d5855b01421622070c3bd01be02449d38945053e0602062c0df00b601cc5c7868d0d1e2eac0c080df00b601cc5c7868f17560ef404893a7272606540048b3b042a2d6c08d8b970d6a2e742589113024a43e41c68b7d0c4e0d24951813f0b3a0ff2048c0df00b60ef45b6876f032a002459d8b5b02362e5c35a8073171e006452f81fd075e22849b3880b17561a34410818109422e72004c11b172e01cc5c780c5175600245d1902901222e72004c0c51756046c5cb80df00b61ad40398b8f042a0ef45b688a106d64e9c4f48159132a00ac5ce874f0c02064400440c5818a2e8c3bc83b916da0de437f811b172e037c02d86b50032297c0fe83c302de4e9c701868d020903161dc8073171e037c00c85910a9e0f0c0b793a70189037e08d8b9700e62e3c00c850b1746153c0d880df03f6331c5b68b4d239a219c42780ff173a315403281e481bf2d6c0bd81b100e62e3c2858ba30a9e065400c8a5f0a2e2eac1dc8b6d16761dd48e4841701c2025c1c680df2546417208dc50102362eac1dc8b6d00e62e3c5d1854f0032297c0fe8195239a21bc406850302f24e9c08f816f038d05e608d8bab17460ee45b68775032a006452f83c316b62ceca75416f878e019208dcba30032297c0fe851716b601cc5c793ed169a140c02d938903764e9a048c1bb00e62e3c2a7801916da0dac048919c81d7140c02d40738236084c2838ba300e62eac075801914be145c5ad836f076d046e075807317562db41b5850717461554284801914be10549f0919d274e019491a8b5b06ea0a4c1ad40eb95ae082409e8dc50a1201cc2838019128a) (q (ReplayFast.packedGroup 6 0x6401f801f253201947588fd711ae011400483b91b8a0ef47cd8219005a026c12d82d50c1a29440fd805a806700dc01a8033003223ac01f4037a07e00d40198019007e42340018279080a295201ac033007e372c048804f05163ac412a801910b60a3c051908f1f360a049b2802d0bf21b3c37586e30e76174c337934f0fe100ce96e82ab20ee3e6c0238033211a091c758903f006a05c47aa4035a11a13ac3e587e100d900ce81f8f9b006e145402392dd20ee00cc758828100d608f43e580a30fc2423c01c803500223d54471889521120d4c1558feb21f608849fd9080806b028c00c885b134e00d201cc2ab052a02240244035a11e3e6c7aa88952112006442d8121004900ce7cd805304aa0aac00c885b006a09fc7eb860f0be201342ea8725007200cc0b68f5480db0a946b680499fd608848404037808e00fc024824b006d01267cd804720ee3ac4123908d05ce0a942ef88bd0585011e024804700da189c001406d808e3e6c01f903f04d63c4400c806d01be3ac2036c023008f01247cd803f207e09ac0188f11055641dc00c8047211a0864001806d1d820a2c141823103b61b544b186d10f9e1f343f4878b19ba197c0b885e51eaa01bc16e8dcb19322b1c60d8c4113ce001c37990891152059c38981a10e2101be16f83a511f5011e01f826b0556011a024cf9b007e40fc13580311e220aac83b86cf00da01bc023c053045e1f2c3e987d70f3236547eb827f1d62011c06e804880df41dc96e803f1f3600c481f826b0d9e01b40378891007e3e6c81f826b20ee0064281800907b60b7446e406fa07e22447cd8031007e3c4400c8a1d007e09ac1558053045e1f2c3eb8d951fae09fc0378eb080a71774029406f84d6011c06e911a80db41dc846800310d901ae13280538146423a01ec23f22f500e696282ab0032216c7cd8fd704aa00fc81f8281251641dc6ca87db0fae1fb43e581d11eaa004404580ef205e22fc844402980a62ee45418053183d006e09e806e800b272c5118639000a006442d801b194604ec249848d0ef210fc21e81131dfa410c2fa87010b4a1e5437e8ea1206606848998bc70a523fea00dc01b000b006451180051395009e5858a4905ba2bda002c027088210fc82184930b4a168c1058639083a008c42d8efd22663fec0b8800503360674040824921f609041518193061d009e10593748037288c4e580271dfa3a840148a230c72272c06a8db321da3a848228431087a40ec00d879b04f63fea013cea1208a123401388190faa336c7c64027886210f41f3903a801b4e1400692651c220314013806b241e54242638039007a041c05e8ec51cf609cc752403d80d604a2013c00d24ca38442f3920f21ce131c632400da41e009c01e926521e601e470884bb098e1344a84800d00da3e44289812880db3944080806d1f6602747da41019e623cbc04ec27d025101b604e8ee11f5e3e7c349827d080201b204ec8370a4e3ec428785110fc63e8a013c03d21e638448bc887519e643bc03584bb021600340138fab1f4a3b7c7958fa7084a149c7d0850f0fc500f6932803d013a45e4035810b04ed0276289803d8bae483c932803d018e0a2c01e810b097600b48798e1100d608ac3e987b3013a04040028143209504060808ed51ece10944608f630e1a20f2080c14303c63c7204ec10103c63c8201ec4d1021600f4081811b013a42e403590b4823742dc03590ac82074154035904c813b19c42ee84d1021612ec01e90f31182099438687d110fa1a54367809d21663db40819344813b179c5e6403d805a499487980791c22181c13a85db025a175c90784bb09a2048ca84803d023619c404e8265267a0b8204ec00506260274206412d84ea181c93281298516031a091d05721460ed4080411b807a046c0028f5f0802076a08dc21d11e6046c3e5403d807a41440ed90a082370f1408688370f0a011c824410782462aaa07fc2ef0dfe0a6429e408b822a23fc0458bf8815323ec0508ae915ed029e26784b5060d027e3b980b9025102660f481e104d214ba034c3610009019e02782808057029c0548ca702a60264659802b00120cd40338cb501fe058404f8b17189e41f440387f300322ab44019143042201a440587bf020e315409741078056019c07f8161013e2c5c00c8aad0142165207fc3bd013232cc0158009014e00645568caf0b7a31e2054cdcb013e2c5c0338cb50a0232bc2aa8099196600ac00480a7066a313c0b0814b1171029e6e58c0d013232cc0338cb50ec600ac04f8b17189e058405380a9298616543848c2681db018c57340a9813e2c5c00c80a11559029e04f855d162d019e04c802b0772313c0b08cb3025a31e404f8b170056002419b852110161ea400c8aad00ce2bca04ccc79013e2c5c2858caf0aa6006455684790056002407f81fd00ce49a4579402b8056313c04c83b9196902660158c4f025a027c58b8019155a0ef498c8caf06e249ac613402b8056046c04c8503194d02661d28019155a02646578775014e01a4a6980a9101621ac07640a98056046c04f8b1700322ab4504831920fa0d9465a8c270d4e047c32282f10f49029e04c8caf09ca00ac08d8019155a53546068c79181636644b48c9a813300ac285811a805704c4659876f0152201c44d8107194e4bb434686b50db6181c3f9809f162e) (ReplayFast.packedGroup 6 0x1da41d28017008a28741ae885b0076014c63680470c9600fc9578055298a001c431850b282a323201fc90f057a00fa02ad2af180a531435c8064808f216c1ae83a5143a003c16e80410076014c00b8045004a00bc64a86f3008e025c3b48055255e43eca62892106ee1424031850b153232342a6834680ab1bcc14682a124ba0d2c58582e3028e0c12029d2c50cb603844ef917d047e1a44a6282970542269c30a830e808f02ec336865b18d900ee1d2800f002e011416e802f192a1bcc012835d008e0d3c146917d18da02ec1ae83a5143a003c00b804505ba00940178c950de6011c1a7828d255e45f495e82e304061da41d7880b072a03f401d8c810a06015418285010716323455289a9004d011e00782dd074a005c022802502f6011c5858c8d071611e43204047801e0b740178c95074a005c022802502f605fc5858c89071615942b090390292155c54c4041874a011c0138041001e0b740178c95002e01143b482032436156c2aa8a990a0e3232024c17b0de6497412b87fd02a61efc64091e90a023232023c3a5031a2872020c0a1001d00ee00782dd074a28741ae815302c63012017c00f074a021c01380a1074a003c00b8045010e009c0bd838d05ba009401782a9051a00ec6448547256a485a01dc00f05ba0e940438027002e01140bd8025071a00bc77d83ab23d6323437e8563041a3c2c2ac8a98805f0e941c6800f05ba005c02280251c2200bc1d59032805f0e940078017008a021c013817b05ba009450e835d23d60134024850b191900961b38365192a021c5854017801e0b741d28a1d06ba216c02383c7133a32640578052801f01ac1d28a1d06ba004c542800f010e0e2ca5d805d027a0474551868d153a14d4379821a801f0d741d28a1d00262a140b1806b153e009c007809722462144551838d009a0bec350803b061d003e1ae83a5143a004c5428163153e003c8be82a9152e0e342308aa303da1bcc2ae8a9d05f2142c47d400f874a28741ae885b052a003c0088017134d003e1ae83a5052a216c50e8013150a058c0178017004a003c551838d009a18244da830f26a60bcc47d8a991aa60f44034402f80ee535c020828122f21424017400f82c60e9442d828d052e49743fc8803276223ec007806d0506090415d892902e60462036c61b0f4a0bcc494400f851618740074017802e01c4302890f039d01ae10381ff153a017452440658a06320202ac3a506fe00440928a1d06ba216c0298055008a080c16e94c5027a009c1b2817b292e202c3df80a1034501561d28a7b11f6015409e8a4880ab216c1ae83a5143a00440298a8506fe1adca3c812503fe0d941fb94970a6a200c02a81350c09015632587490cb2001c551838d0f722caa029c29306ea06240e7808e809b0e34183830511be215a024c3a506fe0b741ae8a1d02c6301435b94c504060b4416b82e3078e0e34022817b06ca525c4038803063e1fcc3fc8153063a320c3ee828d094e40d2023c2dd06ba011c62a8c88808f0dd428783a50092009c16e835d255631b41498203019201341af81e921f6366c023404d85261bfc64a87690359012616e835d255631b41bd914f1c320324383841f1912011e24681cb20cd011660d82dd184100fe0278282807b306c611833317e100e6033827f00722a94248885b087608fc01e861d0c12142456e850301462a6401f800f02b900fe2be80aa801f00740078921233205549948628807b019c13f86c28073004403a80a500ce224421d8039036a04e45f694a88073189403a80a50bbe00e4322838d074600ec154403980ea029442d883502e900de37f8ab6806b1834308805a8067212c08f400d895e0032018d0f3003d00be2f192f6805b09dc00f935113a500a60a088fe803f00cc0148839003d00a6019801f010a00a401a917d052a0a5c87e865b0066007c0168eb1007e00c47cd805302d61f2c41f85f70032216c272802f211e00e432e8109006e045408b902f211219cc252850f19f100de0188029006a45f4019801f1f3617dc00c885b0cb60a5c0178037211d00e6019801f0bee006442d8029006a196c8be8297005e423c0188f9b002200de7aa8895077e422201ac033003e00a401e80318066007c0148281005b06bc9454029803e013c6e5803f0032007c019903f00ca0a046ce83111f3609ac0298eb102d61f443fb833b0d9e054200fd08d0066006401f8029055600b4788903f094e09e4151905d1f3608641d3822d0fa21f3c3ff87e905be0374758801f00aa0a0c018870d01420db2018c2bb04820a8c14a885b01b20ffc35183d3059d00b60198259005340fc0168255211a00cc01f8f9b050636744238311221e00a41d29319054e00dc7888429273500a60148033005a0a0c6ce8847221e3e6c8468019007e00d415182a71fd63c44018807d27361f2c3f080371d9a090c27f85af14e2252c1c5829114ee07b4040403785fe2be201ac029006600b41418d9d108e443c18882450516015410c8f9b207e095400c885b007e41741d3822d0fa207d411182eb0fee276419c8baf0b8e1b3c6ba8af8805300cc01682831b3a0c4410c8f9b207e0954846803f1b9610ec306802920ba0e9c214822c805300fc00c802d1b9600cc1418847211a10ec3068ecd09fe29c46ce81f512960e2c0148a7713120202016d08d0066)))) (q (q (ReplayFast.packedGroup 6 0x88a03fc02b00fd022600c8572810b00ac20d4081803213ba03ec01915290096015802480f300ac079407580325372039c02b105101be015825e80db0064577406b8032038a034c02b03e5019e015849680cb00ac4a9406380561e2202ac02b0e05014e015879e80a300ac2f6404d80561c62025c01914b5012600c8a40808f006452940458056174a020c019151100f600c8a968073006452340338032292a017c019091d00ae00c885a804f1afc4238282802740c481684011d3d003e009850b001d004e00c8abf0071003e0078b0b002600cc61e4013877a00f40158c93001e2c2c64683b9192a1a3c2bf81bb1841003e649805d001e004c98c8c8d000e0112009c03d005601746468019153e0d8c0cc8040801f01740038013192a0e2461e8027001e266c1b1802e802700f40158c9300ba323400c8a9f000e153400983630ad246743798c3d06e63082009c02f2632004a017c9e502b24c640178c3c808b03a461e4041810e325201fc019157e08ea01ec507055e141c003801903cd00ee7328082805b00ec76f8f2100623b54788920f005a3c4426884c7019a3c7a01dc4af1e2100e600c8007047500ce00c83a5032a001c0198c8d157e139c2a98365133a22e461083c3001d00cea3c8019153e02841d28195000e00e401d8365133a30841e1800f05da02e4019403b807251e400c8a9f0142001c8cd922700672f4c05d803318d900e6a3c8c93074a006c0ff80071bae201c44d8019153e02842838501005632042ac86b5131e228436c8c21192a1a3437f83790ef20412019c019153e0284a3c80070a0e00ac2ac94c325563082017c38b001e324c19b813d041252f45be919f060a0bac29e4027884e006e00c801b005e009c550402f801e006c3b7805d0032001c0178aa314920dac83e81ff0aba20144478a9f0e2e0f2439e86d326f100be02e8033005e01740ac845b0a6a0304662850700e61d1c3a481cb0a02211c1958457096a0262019c47b161500be02e82150032116c003802f067e1c24a2881f502220c52017c2030ede001c1d8880b0f7e1ea405080d30356039409280ec804f325c02e8b0d1cee324a00dc01b0032009c017847b192500be19b847b16f9009e52a83371541006e22d800f0ef208a4662400f803223ec007801b08f6531200dc027001e006c0438ae8803700e40ca8033004e003c00c88fb23e2001c05494c528f2530c01e83c7005e027c00d4039871a009a019c027001e47c429a803303ee2ba2019c5530ab223c42838082804f006447d800f119e004c5748e772989006e4988bd48027003c00c88fb00ba23c400984790035004e8f88209027a055c00c885b004e004c0c7402780ba23c40598038802705545d7400f987a47c40198bbf0026006447d800f119e00ec0138af701f600f201dc00f00662efc61f8bf50d6e006447d885b23e2014402e813d041200ec102848302ae02cc0ec80bb0eb630cc14e8c36801f006447d91f1000e30f4007805100ba04f4104838f023a012c29a8571012e35140319428801f006447d800f08f630f2007c01901522bdc47d802700662efc5fa80f723e2001c0078c3b0a0e140461b81530082043c05d803f186501060be817b1872306c2b183790ef5003e5fa8c3f136626dc00c88fb180e001c3b6855327de04cc2c9886703aa02d405b80db109e51242278127021a020c43c800e807f034432d801910b60e34962869110ae08fc1ff403b803223ec46791f1040a001c09f8097031900ce0198c3c8073006447d8205000e025c09f40338c9e00cc0288039010e30e400c88fb040a30fc5fa86b701ee119c4674039803223ec102864f000e15ac3fa88ce8067006447d8c3f0ed63bbc57b402f8032216c2a580ff2301006e8f8800700ba012c00d819f11e1009e0fe820315ed009604a863b0d31005e00180078032001a007c4fd186d001e42d8dcb08762874009800f004a0dfc3b58007002e2fd407b8a8900662a64017805d0a02009c6058c370a2a054c01d838d0072183c14180a307fd00ee60d817b03fa310419f86f30d1e156c2c581d7115e035c07e402f9b9600cc54c8007087628740098c1b004a0dfc5448c3b065a00bc102803918821bcc347854d135d00e61c68ac70d620b22019cdcb000e10ec50e80131836005c5fa802506fe1adc5448507028a13f461d832d186e4fbc0a988670fe600bc11a832305c601341828c41071607b4013402f80ce0a0a012cdcb000e00bc60d8a89004a021c09e805d00a2310419682050de621640c18328804b372c003802f1836005c5fa8a890876003c01381fd02f600e4012917d0a0630cc61b80bb0c9a00cc6208765018500966e58a1d002e10ec0128241047e00bc01c8297052a0aeca6b8bed10b60a2c06c892902e60bcc0004039800e372c5448027005e306c0128a1d087609fc30e89210a1618a461d832d007217240f6917d07463102017cdcb0876004c50e40259b9628741418dcb00ce287200bcdcb0876058c50e400f800e372c61e400790b60e941ae8a1d001e080c16e8017008a00940178c950ed21bcc0208097000e1ff43fc87fb0f52200c44e805300760a3463680bb004a080c1ca885b02c63014a62804906ee2c2c21680e6807731b405d8203072a4abc02a94c501f20ddc32580e721f6018c49040078082003c16e802f192a) (ReplayFast.packedGroup 5 0x1de41c6809d07be1bf40128507241e191c322802100be163c032867900c61b342ff8ac700730a0c6e580170162235c0078acb0dae2d84a3c8eef166500861c6803300420f7c0d9823280430e3401980390c8a08cc9628021068a00f404b808a807300cc11985010fd500b6309802c806f1c5403a40338ef20e3404e8507198a004c6d3830e80630ef428085070a162b9c25a803a804b178438d40218126010a00cc50700f50046008801915fa0b5c019401985b60b6401c4015813a0292009c141026a004c00a863901090056009859d0372142c09a814121e600c400c807321fa1f7c02b88e68027142c009862d0146177c11c8ca30c4e33dc70b87790e6608dc01b4013802643cc0b8800705161634063900e8027004c4bf80130b8216dc04f81b902d2142c09a814121e605140b88501042a01748b08015108e2744041828100a900562e080030b460254039865703f2116407a806f0c020182009c0a1037243cc0a2817100ba004c01280150042250c4ff80030342168c2f280f10f221c3c5958b1a802b009400981b902d204d40a08501042a01a442383f907e600540284055930a50e403540518bca0c1c9628a30804b028404f850b21e605140b8850105fa0c0c012884705460a1c8d58059077a005c5c28082804b000c1de82a305160244a7c40138142027c0dc850b21e605140b8802505fa0c0c0288e75002603c43c8867310460e349a6849a80a3140442382871cde46ac02d80090c1a2c741de8082804b02840dc81690a1604d40a090f3028a05c4280821500ba4584028884707e601543bc80bf060201fc012812a80ab140402e88350c924d3498d80670c2e02b41418091201d014601089ff0006168c119807300aa014440880f1133d014605f86a100fe014422c4055a62e015405687e70e6601fc22c40a1828a140405389670535027e0dc90f300090276285807a811328ec591819681031bac044400b80160f8a02bc2f5002d00f686b8056806b002c040402d806a002200fc02d24a2007a00cc019007a003a044c6e30f5d01ee21382af001a007a024c65b28b100be0058626802f372c2a0400b801622442a0401180920022005c00b0a06302c00881b125b900462858503001a302c0178016801701ec0448011022a002c1738a00801701ec04482fd06020a5414980290016231455b40899122177c01188bd11c6022203dc07b01460c2a03dc0110bbe0b9c45e807b04dd012602482dd1591026e5348b3101330abc96e408599be02143c0403d8396118401e409787da329204ac2330032007a048c23322fa1502015c02b0a79006600c845c811f00ac321408b8056)) (q (ReplayFast.packedGroup 4 0x58401a878103fe0dac004804b0ab605dc0d387bb0b9d007616b82dd0011004e009803e800b01ec28580230c4e1634002401988e611ec020400580422dc40438019008e00245b08481000a01b400f4005804a2d9c004801d0d9e1af40108b7100022dac0238a691662122400283ef07da191432380450a324b12012c009003a1b3c35e8b6100422dc40008b6b008e29a45988d6316c6196c06884e5058e211c04c4021808e00245b08481003a1b3c35e807b00422d9c02e8ac9004a141c5b240258ed61a3c2ad931f1132227c447888525ea1c42010c50100f5007604e805a800b03ac5b080470b22026c367802c800300cc2ce87790a0e00ec1c686450002107400e86f91c7e00cc11984411b1600f4029920f1b96027402f820b0f020014573808311b6023438e80890eae0a244c240018c8e00cc119803d009a00840008459004a013c00988e280031bfc38e874f00660e34119803d088a00a42d2800100260c32014c03d00a6180c86c402580421c743a7864700660e34119803d009a014c3bc807908b207bc06780cb004a091419580230052238a012c6ff0e3a0e343434021871a00f40298507241e008404e877900be1ccc01287570e8600e201ec38d0c8a1de42e1808f165500ee019838d0466191c37e83df007610fca2d804c8077) (q (ReplayFast.packedGroup 3 0x19fc03d850b00f6000428388b08007001417f807b0002000c151800b000e02548be801700120a2a005c07b000600c47fd4003800a4994011807b077a013c005850b0a02009c1418071042a000400182330026055400780d10e0a0d12009c071009201dc6a38c44801701ec2808027042a01741de8001009e05642858ec10a0e00dc001800b05d600466ba830a801708cc280802700ee00ac039820b08b2015c5f340038006002a007cd4704a5002e0038ffb000e003c805801b003100166e58171000a0054145400981020292002c07b0026005c0178007000201f4002801d0016049409e8171028a248428080110b1a) (ReplayFast.packedGroup 0 0x1ec00080030a0e00142858010800700340028003061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31929 : (runProg 6 (evenMask 217) (s31929,get4 s31929 0) p31929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118 h120
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R Z7508 u88 88) u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4656,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,(R Z5610 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R Z6544 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z7741 u34 34),(R u1 Z213 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4836,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2049,(R (R Z5776 u100 100) u120 120),Z2049,Z2049⟩,⟨(R u113 Z2952 113),(R Z6763 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4142,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1324 90),(R Z5149 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6031,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3162 127),(R Z6978 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4432 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5276 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,(R Z7549 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4694,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),(R (R Z5669 u100 100) u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2695 u120 120),Z6588,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3864,Z7783,(R u38 Z262 38)⟩,⟨(R u86 Z1110 86),(R Z4866 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2107,Z5827,Z2107,Z2107⟩,⟨(R u90 Z2998 90),(R (R Z6819 u34 34) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨Z2331,Z6070,Z2331,Z2331⟩,⟨(R u118 Z3212 118),Z7021,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z691,Z4484,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5306,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2493 108),(R Z6310 u34 34),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3392,(R Z7265 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,(R (R Z7646 u34 34) u92 92),(R Z87 u82 82)⟩,⟨Z950,Z4751,Z950,Z950⟩,⟨Z2007,(R Z5716 u100 100),Z2007,Z2007⟩,⟨(R u113 Z2743 113),Z6671,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),Z4903,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6866,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4238,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1452,Z5235,Z1452,Z1452⟩,⟨Z2354,(R Z6132 u34 34),Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z7109 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4530,Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5456,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6375 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7311 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7693 u34 34),Z139⟩,⟨Z976,Z4782,Z976,Z976⟩,⟨(R u38 Z2033 38),(R Z5750 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2878,(R Z6731 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z369,Z4028,Z369,Z369⟩,⟨(R Z1204 u22 22),Z5095,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2182,(R Z5975 u88 88),Z2182,Z2182⟩,⟨(R u108 Z3100 108),(R Z6911 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4340,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5258 u100 100),Z1499,Z1499⟩,⟨Z2375,(R Z6191 u82 82),Z2375,Z2375⟩,⟨Z3264,Z7144,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),(R Z4574 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,(R Z5491 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2569 113),(R Z6460 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R Z7404 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R (R Z7523 u34 34) u88 88),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4662 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,(R Z5616 u100 100),Z1871,Z1871⟩,⟨Z2652,(R Z6555 u34 34),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7748 u34 34),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4849 u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5780 u100 100) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z6772,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4150 u100 100),Z406,Z406⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5153 u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6039,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3166 127),Z6985,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1542,Z5292,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6252,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R Z7211 u82 82) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7563 u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4704,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u54 54),Z5691,(R (R u38 (R Z1945 u34 34) 38) u54 54),(R (R u38 (R Z1945 u34 34) 38) u54 54)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6604,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z281 86),Z3873,Z7800,(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4881,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2121,Z5843,Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6829 u34 34),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4204,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1389 u92 92),(R Z5190 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨(R u118 Z3218 118),(R (R Z7041 u82 82) u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨Z1623,(R Z5310 u120 120),Z1623,Z1623⟩,⟨(R u49 Z2509 49),Z6338,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7275 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R Z7656 u92 92),(R u1 Z100 1)⟩,⟨Z963,(R Z4758 u100 100),Z963,Z963⟩,⟨Z2015,Z5730,Z2015,Z2015⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6692,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,Z5062,Z1181,Z1181⟩,⟨(R u108 Z2165 108),Z5865,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),Z6880,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4246,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1468,Z5241,Z1468,Z1468⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7115 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z4540,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6391 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7333 u34 34) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,Z7708,(R Z162 u12 12)⟩,⟨Z980,Z4802,Z980,Z980⟩,⟨Z2037,(R Z5763 u100 100),Z2037,Z2037⟩,⟨(R Z2883 u54 54),Z6740,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z376,Z4036,Z376,Z376⟩,⟨(R u90 Z1262 90),(R Z5117 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2212 u44 44),(R Z5991 u34 34),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),(R (R Z6947 u88 88) u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4350,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1510,Z5263,Z1510,Z1510⟩,⟨Z2381,(R Z6198 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3268 63),Z7154,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4584 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R Z5503 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6496 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,(R Z7444 u34 34),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7528 u34 34) u88 88),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4672,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1897,Z5637,Z1897,Z1897⟩,⟨Z2666,(R Z6560 u34 34),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7755 u34 34),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R Z4856 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5785 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2987 u26 26),Z6792,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5169 u120 120),Z1341,Z1341⟩,⟨Z2300,(R Z6047 u88 88),Z2300,Z2300⟩,⟨(R Z3198 u54 54),(R Z6994 u34 34),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4460 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),Z5296,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2454,Z6258,Z2454,Z2454⟩,⟨Z3325,(R (R Z7234 u82 82) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7594 u34 34),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z4716,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,(R Z5706 u120 120),Z1977,Z1977⟩,⟨(R u49 Z2718 49),Z6620,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3879,Z7822,(R Z295 u102 102)⟩,⟨Z1141,Z4890,Z1141,Z1141⟩,⟨Z2130,Z5848,Z2130,Z2130⟩,⟨Z3018,(R Z6841 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4212,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1399,Z5211,Z1399,Z1399⟩,⟨Z2345,Z6099,Z2345,Z2345⟩,⟨(R u118 Z3223 118),(R Z7050 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z705,Z4508,Z705,Z705⟩,⟨Z1630,Z5432,Z1630,Z1630⟩,⟨(R u49 Z2515 49),(R Z6358 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7287 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z7674 u92 92),(R u65 Z116 65)⟩,⟨Z967,Z4772,Z967,Z967⟩,⟨Z2024,Z5736,Z2024,Z2024⟩,⟨(R u63 Z2826 63),Z6713,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1190,Z5067,Z1190,Z1190⟩,⟨(R u108 Z2173 108),(R Z5915 u34 34),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3080,Z6890,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z530 15),Z4318,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1473,Z5246,Z1473,Z1473⟩,⟨(R u38 Z2362 38),Z6156,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),Z7124,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4548,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5469 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,Z7346,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3765,Z7719,(R u76 Z175 76)⟩,⟨Z984,Z4809,Z984,Z984⟩,⟨(R u38 Z2041 38),(R Z5767 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2920 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨(R u90 Z1268 90),(R Z5128 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2219 108),Z6008,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),(R Z6952 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4358 u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u86 Z1528 86),Z5267,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2393,(R Z6207 u82 82),Z2393,Z2393⟩,⟨(R u63 Z3272 63),Z7171,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4632,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1810,(R Z5588 u100 100),Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z6534 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z7470,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7539 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4682 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R Z5650 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2671,Z6572,Z2671,Z2671⟩⟩,⟨⟨Z249,Z3859,(R Z7765 u34 34),Z249⟩,⟨(R u86 Z1057 86),(R Z4861 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2087,Z5817,Z2087,Z2087⟩,⟨(R Z2991 u26 26),(R Z6799 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5176,Z1355,Z1355⟩,⟨Z2326,(R Z6064 u34 34),Z2326,Z2326⟩,⟨(R Z3202 u54 54),Z7005,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z682,Z4472,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5301,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z6280,Z2478,Z2478⟩,⟨Z3357,(R (R Z7248 u34 34) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7639 u92 92),(R u65 Z65 65)⟩,⟨Z939,(R Z4724 u120 120),Z939,Z939⟩,⟨Z2001,(R Z5712 u100 100),Z2001,Z2001⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6651,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7850,(R u15 Z308 15)⟩,⟨Z1154,Z4894,Z1154,Z1154⟩,⟨Z2135,Z5853,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6847 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4226,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1416 u26 26),Z5216,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u38 Z2350 38),Z6108,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3235 63),(R Z7088 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R Z4516 u100 100),Z714,Z714⟩,⟨(R Z1655 u92 92),Z5443,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2526 113),(R Z6367 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7307 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R Z7688 u34 34),(R u65 Z127 65)⟩,⟨Z972,Z4777,Z972,Z972⟩,⟨Z2029,Z5741,Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z6721 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,(R Z4012 u100 100),Z357,Z357⟩,⟨Z1200,Z5071,Z1200,Z1200⟩,⟨(R u108 Z2177 108),Z5958,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3094 u44 44),Z6900,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4326,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,Z5254,Z1494,Z1494⟩,⟨(R u38 Z2366 38),(R Z6175 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),(R Z7133 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4562 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5485 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6436,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7359 u34 34),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3794,(R Z7735 u34 34),(R u76 Z184 76)⟩,⟨Z988,Z4827,Z988,Z988⟩,⟨(R u38 Z2045 38),(R (R Z5771 u100 100) u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2940 113),(R Z6757 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z392,Z4130,Z392,Z392⟩,⟨Z1280,Z5141,Z1280,Z1280⟩,⟨(R u108 Z2269 108),Z6025,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),Z6960,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4366,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1533 90),(R Z5272 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2398 u102 102),(R Z6220 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7181 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4640 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),Z5604,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6539 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R (R Z7501 u88 88) u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R (R Z7509 u88 88) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4658,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1837,(R Z5613 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2636 113),(R Z6546 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R Z7742 u34 34),(R u65 Z221 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4838,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2050,(R Z5777 u100 100),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z6765 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4144,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1333 90),(R Z5150 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6032,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3163 127),(R Z6979 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4440,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1538 90),Z5285,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u120 120),(R (R Z7204 u82 82) u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7551 u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1928 38),(R Z5670 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6590,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,Z7793,(R Z268 u22 22)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4867 u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2108,(R Z5832 u120 120),Z2108,Z2108⟩,⟨(R u90 Z3001 90),(R Z6822 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨Z1367,(R Z5187 u120 120),Z1367,Z1367⟩,⟨Z2338,Z6072,Z2338,Z2338⟩,⟨(R u118 Z3214 118),Z7023,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z692,Z4488,Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5307 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2497 108),(R Z6311 u34 34),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3393,(R Z7269 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3701,(R (R Z7648 u34 34) u92 92),Z88⟩,⟨Z951,Z4753,Z951,Z951⟩,⟨Z2009,Z5725,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6672,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),Z5058,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z5860 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6870,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4240,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1456,Z5236,Z1456,Z1456⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R Z7110 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4532,Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6387 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7313 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7694 u34 34),Z141⟩,⟨Z977,Z4783,Z977,Z977⟩,⟨(R u38 Z2034 38),(R Z5751 u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2880 u54 54),(R Z6736 u92 92),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z372,Z4030,Z372,Z372⟩,⟨Z1235,Z5098,Z1235,Z1235⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u108 Z3105 108),(R Z6913 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4342,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5260,Z1500,Z1500⟩,⟨Z2377,(R (R Z6194 u34 34) u82 82),Z2377,Z2377⟩,⟨(R u63 Z3265 63),Z7145,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4576 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z5492,Z1786,Z1786⟩,⟨(R u113 Z2570 113),(R Z6466 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3519,Z7412,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z7524 u34 34) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4663 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z5634,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2658,(R Z6556 u34 34),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7750 u34 34),(R u65 Z232 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4852,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5782 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2961,Z6775,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z5154 u100 100) u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6040,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3175,Z6988,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4454,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5293,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6254 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z7212 u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,Z7581,(R u1 Z37 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4708,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z5692,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z285 86),Z3874,Z7804,(R u86 Z285 86)⟩,⟨Z1129,Z4883,Z1129,Z1129⟩,⟨Z2122,(R Z5844 u120 120),Z2122,Z2122⟩,⟨(R u90 Z3009 90),Z6832,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4206,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1390 u92 92),(R Z5191 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨(R u118 Z3220 118),(R Z7046 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z696,Z4500,Z696,Z696⟩,⟨Z1624,(R Z5311 u120 120),Z1624,Z1624⟩,⟨(R u49 Z2510 49),Z6347,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7277 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7667 u92 92),(R u1 Z102 1)⟩,⟨Z964,(R Z4765 u120 120),Z964,Z964⟩,⟨Z2016,Z5733,Z2016,Z2016⟩,⟨Z2806,Z6699,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1187,(R Z5063 u100 100),Z1187,Z1187⟩,⟨(R u108 Z2166 108),(R Z5869 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),Z6882,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1469,Z5243,Z1469,Z1469⟩,⟨(R u38 Z2359 38),Z6140,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3251 127),(R Z7118 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6410 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7336 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3762,Z7711,Z164⟩,⟨Z981,(R Z4803 u100 100),Z981,Z981⟩,⟨Z2038,(R Z5764 u100 100),Z2038,Z2038⟩,⟨Z2884,Z6744,Z2884,Z2884⟩⟩,⟨⟨Z377,(R Z4038 u120 120),Z377,Z377⟩,⟨(R u90 Z1264 90),Z5120,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2214 u44 44),Z5996,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),(R Z6948 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4352,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨Z2384,(R Z6200 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7157,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4588 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5506 u120 120),Z1791,Z1791⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3553,(R Z7446 u34 34),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7530 u34 34) u88 88),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4676,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,Z5639,Z1911,Z1911⟩,⟨Z2667,(R Z6566 u34 34),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7756 u34 34),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),Z4857,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5786 u100 100) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2988 u26 26),(R (R Z6794 u88 88) u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5173,Z1343,Z1343⟩,⟨Z2312,Z6050,Z2312,Z2312⟩,⟨(R Z3199 u54 54),(R Z6995 u34 34),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z669,Z4464,Z669,Z669⟩,⟨Z1553,Z5297,Z1553,Z1553⟩,⟨(R Z2475 u44 44),Z6260,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3328,(R (R Z7235 u82 82) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R (R Z7633 u34 34) u92 92),(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4718,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1978,(R Z5709 u100 100),Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z6627,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3880,Z7827,Z300⟩,⟨Z1142,(R Z4891 u120 120),Z1142,Z1142⟩,⟨Z2131,(R Z5850 u120 120),Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R Z6842 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4214 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,(R Z5212 u100 100),Z1401,Z1401⟩,⟨Z2347,(R Z6102 u82 82),Z2347,Z2347⟩,⟨Z3226,(R Z7052 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z706,(R Z4513 u100 100),Z706,Z706⟩,⟨Z1631,(R Z5433 u100 100),Z1631,Z1631⟩,⟨(R u49 Z2518 49),(R (R Z6362 u34 34) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z7289 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7675 u92 92),(R u65 Z117 65)⟩,⟨Z969,Z4773,Z969,Z969⟩,⟨Z2025,Z5737,Z2025,Z2025⟩,⟨(R u127 Z2846 127),(R Z6714 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,Z4004,Z349,Z349⟩,⟨Z1191,Z5068,Z1191,Z1191⟩,⟨(R u108 Z2174 108),Z5943,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,(R Z6891 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4320,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5247,Z1478,Z1478⟩,⟨(R u38 Z2363 38),Z6158,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R Z7128 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4550,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5470 u100 100) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2539 113),Z6418,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3495,Z7349,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3769,Z7722,(R u76 Z178 76)⟩,⟨Z985,(R Z4810 u120 120),Z985,Z985⟩,⟨(R u38 Z2042 38),(R Z5768 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2921 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z383,Z4048,Z383,Z383⟩,⟨(R u90 Z1271 90),Z5131,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2223 108),Z6014,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z6953 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4360 u120 120),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1529,(R Z5269 u100 100),Z1529,Z1529⟩,⟨(R Z2395 u102 102),(R Z6212 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3273 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4634,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5591,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6535 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z7471,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R Z7543 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4684 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1920 u102 102),(R Z5653 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2682,Z6576,Z2682,Z2682⟩⟩,⟨⟨(R u38 Z251 38),Z3860,(R Z7767 u34 34),(R u38 Z251 38)⟩,⟨(R u86 Z1058 86),(R Z4863 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2095,(R Z5820 u120 120),Z2095,Z2095⟩,⟨Z2992,(R Z6802 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5177,Z1356,Z1356⟩,⟨Z2328,Z6066,Z2328,Z2328⟩,⟨(R Z3203 u54 54),Z7009,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z688,(R Z4474 u100 100),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5303,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u44 44),Z6282,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3359,(R (R Z7250 u34 34) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R (R Z7643 u34 34) u92 92),(R u65 Z66 65)⟩,⟨Z940,(R Z4726 u120 120),Z940,Z940⟩,⟨Z2002,(R Z5713 u100 100),Z2002,Z2002⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6659,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R Z4898 u120 120),Z1167,Z1167⟩,⟨Z2136,(R Z5854 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6855,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4228,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5218,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2351,(R Z6115 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z7091 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4522,Z715,Z715⟩,⟨(R Z1656 u88 88),Z5447,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),(R Z6371 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7308 u88 88) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7689 u34 34),(R u65 Z128 65)⟩,⟨Z973,Z4778,Z973,Z973⟩,⟨Z2030,(R Z5747 u120 120),Z2030,Z2030⟩,⟨(R u127 Z2852 127),Z6724,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z359,Z4018,Z359,Z359⟩,⟨Z1201,Z5072,Z1201,Z1201⟩,⟨(R u108 Z2178 108),(R Z5962 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),(R (R Z6905 u82 82) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4328,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R Z5255 u120 120),Z1495,Z1495⟩,⟨Z2367,(R (R Z6178 u82 82) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7134 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4564 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R u49 Z2545 49),(R (R Z6454 u34 34) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3503,Z7380,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3799,(R Z7737 u34 34),(R Z190 u100 100)⟩,⟨Z989,(R Z4828 u100 100),Z989,Z989⟩,⟨(R u38 Z2046 38),(R Z5772 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2943 113),(R Z6758 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z394,Z4132,Z394,Z394⟩,⟨Z1287,Z5144,Z1287,Z1287⟩,⟨(R u108 Z2271 108),Z6027,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3152 127),(R Z6971 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4368,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R Z5273 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2399 u102 102),(R Z6222 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3294 127),(R Z7184 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1817,(R Z5605 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6540 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R (R (R Z7502 u34 34) u88 88) u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7515 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4660,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R Z5614 u100 100) u120 120),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2645,(R Z6547 u34 34),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z7744 u34 34),(R u65 Z225 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4839 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2055,(R Z5778 u100 100),Z2055,Z2055⟩,⟨(R u113 Z2955 113),(R Z6767 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4146,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5151 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u108 Z2280 108),(R Z6034 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3164 127),(R Z6981 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4444,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1539 90),(R Z5289 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R (R Z7205 u34 34) u82 82) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7553 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4698 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5671 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2697 u100 100),Z6599,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3868,Z7797,Z275⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4879,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2109,(R Z5835 u120 120),Z2109,Z2109⟩,⟨Z3003,(R Z6823 u92 92),Z3003,Z3003⟩⟩,⟨⟨Z459,Z4196,Z459,Z459⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨Z3215,Z7033,Z3215,Z3215⟩⟩,⟨⟨Z693,Z4492,Z693,Z693⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z6316,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3394,(R Z7272 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R (R Z7649 u34 34) u92 92),(R u1 Z91 1)⟩,⟨Z952,Z4756,Z952,Z952⟩,⟨Z2010,Z5728,Z2010,Z2010⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6690,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3982,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z5060,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2163 108),(R Z5861 u120 120),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3057 127),Z6871,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4242 u120 120),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1464,(R Z5237 u100 100),Z1464,Z1464⟩,⟨(R u38 Z2356 38),Z6136,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z7111 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4536,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6388 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7317 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z154,Z3759,(R Z7696 u34 34),Z154⟩,⟨Z978,Z4800,Z978,Z978⟩,⟨Z2035,Z5752,Z2035,Z2035⟩,⟨(R Z2881 u54 54),(R Z6738 u34 34),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z374,Z4032,Z374,Z374⟩,⟨(R Z1259 u26 26),(R Z5099 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,(R Z5982 u92 92),Z2189,Z2189⟩,⟨Z3108,(R Z6914 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),Z4344,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨Z2378,(R (R Z6195 u34 34) u82 82),Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z7151,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4578 u100 100) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z5493,Z1787,Z1787⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6494 u34 34),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3522,(R (R Z7424 u34 34) u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7525 u34 34) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4664 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R Z5635 u120 120),Z1885,Z1885⟩,⟨Z2664,(R Z6558 u34 34),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7751 u34 34),(R u65 Z233 65)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5783 u100 100) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2965,Z6776,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5155 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6042,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3177,(R Z6992 u34 34),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4456,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5294,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6255 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R (R (R Z7228 u34 34) u82 82) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7588 u34 34),(R u1 Z38 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4710 u120 120),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5694,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2713 49),Z6616,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,Z7819,(R u86 Z287 86)⟩,⟨Z1130,(R Z4886 u120 120),Z1130,Z1130⟩,⟨Z2125,Z5846,Z2125,Z2125⟩,⟨(R u90 Z3010 90),Z6838,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4208,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1392 u92 92),Z5209,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨(R u118 Z3221 118),(R Z7047 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z697,(R Z4502 u120 120),Z697,Z697⟩,⟨Z1628,Z5312,Z1628,Z1628⟩,⟨(R u49 Z2511 49),(R Z6350 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7279 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7669 u92 92),(R u1 Z104 1)⟩,⟨Z965,Z4769,Z965,Z965⟩,⟨Z2019,Z5734,Z2019,Z2019⟩,⟨(R u63 Z2814 63),Z6700,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3998,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1188,Z5065,Z1188,Z1188⟩,⟨Z2167,(R Z5870 u120 120),Z2167,Z2167⟩,⟨Z3068,(R Z6884 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z4250,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R Z5244 u120 120),Z1470,Z1470⟩,⟨Z2360,Z6142,Z2360,Z2360⟩,⟨(R u127 Z3252 127),Z7120,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4544 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6411 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z7339 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,Z7714,(R Z165 u12 12)⟩,⟨Z982,Z4806,Z982,Z982⟩,⟨Z2039,(R (R Z5765 u100 100) u120 120),Z2039,Z2039⟩,⟨(R Z2885 u54 54),Z6747,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z378,(R Z4040 u120 120),Z378,Z378⟩,⟨(R u90 Z1265 90),Z5123,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3119 u92 92),(R (R Z6949 u34 34) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z602 76),Z4354,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5265 u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2386,(R Z6202 u82 82),Z2386,Z2386⟩,⟨(R u63 Z3270 63),Z7167,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4624,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5507 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6519,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R Z7450 u34 34),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7532 u88 88),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4678,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,(R Z5647 u120 120),Z1912,Z1912⟩,⟨Z2669,(R Z6567 u34 34),Z2669,Z2669⟩⟩,⟨⟨Z244,Z3854,(R Z7758 u34 34),Z244⟩,⟨(R u86 Z1052 86),Z4858,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,(R (R Z5787 u100 100) u120 120),Z2083,Z2083⟩,⟨(R Z2989 u26 26),(R Z6795 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5174,Z1344,Z1344⟩,⟨Z2318,(R Z6062 u34 34),Z2318,Z2318⟩,⟨Z3200,(R Z6997 u34 34),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5299,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u44 44),Z6270,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3335,(R Z7241 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z7634 u92 92),(R u65 Z62 65)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨Z1983,(R Z5710 u100 100),Z1983,Z1983⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6631,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7829,(R u15 Z302 15)⟩,⟨Z1150,Z4892,Z1150,Z1150⟩,⟨Z2133,(R Z5851 u120 120),Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R Z6844 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4216 u100 100),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨Z2348,(R Z6103 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R (R Z7083 u88 88) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R Z4514 u100 100),Z708,Z708⟩,⟨Z1648,Z5436,Z1648,Z1648⟩,⟨(R u49 Z2524 49),(R (R Z6363 u34 34) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7291 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7682 u92 92),(R u65 Z118 65)⟩,⟨Z970,(R Z4774 u100 100),Z970,Z970⟩,⟨Z2027,Z5739,Z2027,Z2027⟩,⟨(R u127 Z2847 127),(R Z6719 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,⟨Z1192,Z5069,Z1192,Z1192⟩,⟨(R u108 Z2175 108),Z5954,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3089,Z6894,Z3089,Z3089⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4322,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,(R Z5248 u100 100),Z1479,Z1479⟩,⟨Z2364,(R Z6170 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7130 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4552,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),(R Z5471 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2540 113),Z6422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7353 u34 34),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3774,(R Z7733 u34 34),Z179⟩,⟨Z986,Z4811,Z986,Z986⟩,⟨(R u38 Z2043 38),(R Z5769 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2929 49),(R (R Z6754 u34 34) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,⟨Z1273,(R Z5135 u120 120),Z1273,Z1273⟩,⟨(R u108 Z2224 108),Z6015,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R Z6955 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4362,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5270 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2396 u102 102),(R Z6218 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3274 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4636,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R Z5598 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6536 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3582,(R Z7490 u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7546 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4688,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z5656,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2688,Z6580,Z2688,Z2688⟩⟩,⟨⟨(R u38 Z256 38),Z3861,Z7770,(R u38 Z256 38)⟩,⟨Z1063,(R Z4864 u100 100),Z1063,Z1063⟩,⟨Z2104,(R Z5825 u120 120),Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R Z6803 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,Z5179,Z1363,Z1363⟩,⟨Z2329,Z6067,Z2329,Z2329⟩,⟨(R u118 Z3208 118),Z7016,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z689,(R Z4476 u100 100),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5304 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u108 Z2491 108),Z6290,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3375,(R (R Z7254 u34 34) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R (R Z7644 u34 34) u92 92),(R u65 Z68 65)⟩,⟨Z948,(R Z4728 u120 120),Z948,Z948⟩,⟨Z2004,(R (R Z5714 u100 100) u120 120),Z2004,Z2004⟩,⟨(R u113 Z2738 113),Z6660,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z4901 u120 120),Z1168,Z1168⟩,⟨Z2142,(R Z5857 u120 120),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6862,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4232,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5219 u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2352,(R Z6130 u34 34),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z7094 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,Z4524,Z717,Z717⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5451 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2528 113),(R Z6372 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R Z7309 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R Z7690 u34 34),(R u65 Z129 65)⟩,⟨Z974,Z4780,Z974,Z974⟩,⟨(R u38 Z2031 38),Z5748,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2855 u120 120),Z6727,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z365,Z4020,Z365,Z365⟩,⟨Z1202,Z5090,Z1202,Z1202⟩,⟨Z2179,Z5966,Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R Z6906 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4330 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,Z5256,Z1496,Z1496⟩,⟨(R u38 Z2368 38),(R (R Z6179 u82 82) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),(R Z7136 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4568 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R u49 Z2550 49),(R (R Z6455 u34 34) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7392,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,(R Z7738 u34 34),(R u1 Z200 1)⟩,⟨Z990,Z4831,Z990,Z990⟩,⟨Z2047,(R Z5774 u100 100),Z2047,Z2047⟩,⟨(R u113 Z2946 113),(R Z6760 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4138,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R Z5145 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6028,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3153 127),(R (R Z6972 u34 34) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),(R (R Z5274 u100 100) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2400 u102 102),(R Z6231 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3296 127),(R Z7185 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,Z5606,Z1824,Z1824⟩,⟨(R u113 Z2633 113),(R Z6542 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R (R Z7503 u88 88) u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R (R Z7522 u34 34) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4661 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1843 u44 44),(R Z5615 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,(R Z6554 u34 34),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7745 u34 34),(R u65 Z226 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4846 u120 120),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2065,(R Z5779 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2956 113),(R Z6769 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4148,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5152 u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6035 u82 82),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3165 127),(R Z6982 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1541 86),Z5290,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6248 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7208 u82 82) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7561 u88 88),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4700 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1939 38),(R Z5690 u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6600,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z276 86),Z3869,Z7799,(R u86 Z276 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4880 u120 120),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2110,(R Z5840 u120 120),Z2110,Z2110⟩,⟨(R u90 Z3004 90),(R Z6826 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z466,Z4202,Z466,Z466⟩,⟨(R Z1388 u92 92),Z5189,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2340,Z6079,Z2340,Z2340⟩,⟨(R u118 Z3217 118),(R (R Z7039 u82 82) u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z694,Z4496,Z694,Z694⟩,⟨Z1617,Z5309,Z1617,Z1617⟩,⟨Z2504,Z6318,Z2504,Z2504⟩,⟨Z3395,(R Z7274 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R (R Z7651 u34 34) u92 92),(R u1 Z92 1)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨Z2013,(R Z5729 u120 120),Z2013,Z2013⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6691,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z5061,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2164 108),(R Z5863 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3061 127),Z6878,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4244 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1465,Z5240,Z1465,Z1465⟩,⟨(R u38 Z2357 38),Z6138,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),(R Z7114 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,Z4538,Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6390 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7321,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3760,Z7705,Z160⟩,⟨Z979,Z4801,Z979,Z979⟩,⟨Z2036,(R Z5762 u100 100),Z2036,Z2036⟩,⟨(R Z2882 u54 54),Z6739,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z375,Z4034,Z375,Z375⟩,⟨(R Z1260 u26 26),Z5116,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2210 u44 44),(R Z5990 u34 34),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6920 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4348,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1504,Z5262,Z1504,Z1504⟩,⟨Z2380,(R (R Z6196 u34 34) u82 82),Z2380,Z2380⟩,⟨(R u63 Z3267 63),Z7152,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4580 u100 100) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z5496 u120 120),Z1788,Z1788⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6495 u34 34),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3536,Z7437,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7527 u34 34) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4668,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1891,Z5636,Z1891,Z1891⟩,⟨Z2665,(R Z6559 u34 34),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7753 u34 34),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),Z4855,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5784 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2977,Z6778,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5156 u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨Z3196,(R Z6993 u34 34),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4458 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R Z5295 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6256 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7231 u82 82) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z7590 u34 34),(R u1 Z40 1)⟩,⟨(R Z887 u22 22),(R Z4712 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u54 54),(R Z5702 u120 120),(R (R u38 (R Z1950 u34 34) 38) u54 54),(R (R u38 (R Z1950 u34 34) 38) u54 54)⟩,⟨(R u49 Z2717 49),Z6618,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3878,Z7820,(R u86 Z290 86)⟩,⟨Z1133,Z4887,Z1133,Z1133⟩,⟨Z2128,(R Z5847 u120 120),Z2128,Z2128⟩,⟨Z3012,(R Z6839 u34 34),Z3012,Z3012⟩⟩,⟨⟨(R Z484 u26 26),Z4210,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3222,(R Z7049 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z702,(R Z4504 u120 120),Z702,Z702⟩,⟨Z1629,Z5431,Z1629,Z1629⟩,⟨(R u49 Z2514 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R Z7280 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7670 u92 92),(R u65 Z115 65)⟩,⟨Z966,Z4771,Z966,Z966⟩,⟨Z2022,(R Z5735 u120 120),Z2022,Z2022⟩,⟨(R u63 Z2815 63),Z6707,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4000,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1189,Z5066,Z1189,Z1189⟩,⟨Z2172,(R Z5872 u120 120),Z2172,Z2172⟩,⟨Z3071,(R Z6889 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z529 15),Z4252,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1471,Z5245,Z1471,Z1471⟩,⟨Z2361,Z6155,Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z7121,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4546,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5466 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7340 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3764,Z7715,(R u76 Z172 76)⟩,⟨Z983,Z4807,Z983,Z983⟩,⟨Z2040,(R Z5766 u100 100),Z2040,Z2040⟩,⟨Z2912,(R Z6748 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z379,Z4044,Z379,Z379⟩,⟨(R u90 Z1267 90),Z5125,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2218 108),Z6007,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3124,(R Z6951 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4356,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u90 Z1527 90),Z5266,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2390,(R Z6203 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3271 63),Z7169,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5587,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6531,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,Z7468,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7535 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4680,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),Z5648,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2670,Z6570,Z2670,Z2670⟩⟩,⟨⟨Z247,Z3858,(R Z7763 u34 34),Z247⟩,⟨(R u86 Z1053 86),(R Z4860 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2084,(R Z5788 u100 100),Z2084,Z2084⟩,⟨(R Z2990 u26 26),(R (R Z6796 u34 34) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z5175 u120 120),Z1350,Z1350⟩,⟨Z2319,(R Z6063 u34 34),Z2319,Z2319⟩,⟨(R Z3201 u54 54),(R Z6998 u34 34),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z676,Z4470,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5300 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u44 44),Z6272,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R Z7245 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R Z7636 u92 92),(R u65 Z63 65)⟩,⟨Z922,(R Z4722 u120 120),Z922,Z922⟩,⟨Z1999,(R Z5711 u100 100),Z1999,Z1999⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6640,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,Z7837,(R u15 Z305 15)⟩,⟨Z1153,Z4893,Z1153,Z1153⟩,⟨Z2134,Z5852,Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z6845 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4224,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨(R u63 Z3234 63),(R (R Z7085 u34 34) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R Z4515 u100 100),Z712,Z712⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5440 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2525 113),(R (R Z6364 u34 34) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7293 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7684 u92 92),(R u65 Z126 65)⟩,⟨Z971,Z4776,Z971,Z971⟩,⟨Z2028,(R Z5740 u120 120),Z2028,Z2028⟩,⟨(R u127 Z2849 127),Z6720,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z4008,Z356,Z356⟩,⟨Z1199,(R Z5070 u120 120),Z1199,Z1199⟩,⟨(R u108 Z2176 108),Z5955,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3092 u44 44),Z6897,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4324,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,Z5251,Z1490,Z1490⟩,⟨(R u38 Z2365 38),(R Z6172 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3258 127),(R Z7131 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4560 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1763 u102 102),Z5481,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6426,Z2541,Z2541⟩,⟨Z3498,(R Z7355 u34 34),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3793,(R Z7734 u34 34),(R u76 Z181 76)⟩,⟨Z987,Z4812,Z987,Z987⟩,⟨(R u38 Z2044 38),(R Z5770 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2932 49),(R Z6756 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z4124,Z390,Z390⟩,⟨Z1274,(R Z5138 u100 100),Z1274,Z1274⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3149,(R Z6956 u88 88),Z3149,Z3149⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u90 Z1532 90),(R Z5271 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2397,(R Z6219 u82 82),Z2397,Z2397⟩,⟨(R u127 Z3291 127),(R (R Z7178 u34 34) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4638 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z5601,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6538 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3585,(R Z7494 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7548 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4692,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5660 u120 120),Z1923,Z1923⟩,⟨(R (R Z2694 u100 100) u120 120),Z6586,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z258,Z3862,Z7779,Z258⟩,⟨Z1075,(R (R Z4865 u100 100) u120 120),Z1075,Z1075⟩,⟨Z2105,Z5826,Z2105,Z2105⟩,⟨Z2997,(R Z6808 u34 34),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨Z2330,Z6068,Z2330,Z2330⟩,⟨(R u118 Z3211 118),Z7018,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z690,Z4482,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5305,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2492 108),Z6292,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3378,(R Z7259 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R (R Z7645 u34 34) u92 92),(R u65 Z70 65)⟩,⟨Z949,Z4732,Z949,Z949⟩,⟨Z2006,(R Z5715 u100 100),Z2006,Z2006⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3954,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R Z4902 u120 120),Z1174,Z1174⟩,⟨Z2143,Z5858,Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6863,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4236,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨(R u38 Z2353 38),(R Z6131 u34 34),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3239 63),(R (R Z7108 u34 34) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,Z4528,Z718,Z718⟩,⟨Z1659,(R Z5454 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R Z6374 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7310 u34 34) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R Z7691 u34 34),(R u65 Z130 65)⟩,⟨Z975,(R Z4781 u120 120),Z975,Z975⟩,⟨(R u38 Z2032 38),Z5749,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2866,Z6728,Z2866,Z2866⟩⟩,⟨⟨Z366,Z4024,Z366,Z366⟩,⟨(R Z1203 u22 22),Z5091,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2181,Z5968,Z2181,Z2181⟩,⟨Z3099,(R Z6910 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),(R Z4332 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z5257,Z1497,Z1497⟩,⟨Z2371,(R (R Z6186 u82 82) u92 92),Z2371,Z2371⟩,⟨(R u127 Z3263 127),Z7141,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4572 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,Z5490,Z1774,Z1774⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6456 u34 34) u92 92),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3506,(R Z7400 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,(R Z7740 u34 34),(R u1 Z201 1)⟩,⟨Z1006,(R Z4835 u120 120),Z1006,Z1006⟩,⟨Z2048,(R Z5775 u100 100),Z2048,Z2048⟩,⟨(R u113 Z2947 113),(R Z6761 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,⟨(R u90 Z1321 90),Z5146,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2274 108),Z6030,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R Z6976 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4428,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R Z5275 u100 100),Z1536,Z1536⟩,⟨Z2401,(R Z6232 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4652,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1825,Z5607,Z1825,Z1825⟩,⟨(R u113 Z2634 113),(R Z6543 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,(R (R Z7505 u88 88) u92 92),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31929 ok31929)
