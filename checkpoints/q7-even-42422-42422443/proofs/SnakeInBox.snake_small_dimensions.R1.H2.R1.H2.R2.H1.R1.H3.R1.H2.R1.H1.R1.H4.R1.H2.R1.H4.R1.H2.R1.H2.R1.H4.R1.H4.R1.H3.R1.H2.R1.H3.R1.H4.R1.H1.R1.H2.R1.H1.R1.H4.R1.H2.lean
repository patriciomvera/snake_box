import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 909834881834975288) (lf 57349)) (node (lf 1826971) (lf 9298140881439586730008) (lf 1826971) (lf 1826971)) (node (lf 1941701) (lf 1117024657037197396) (lf 1941701) (lf 1941701)) (node (lf 16443662547) (lf 14495973384) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 3506557) (lf 9002920942854914785348) (lf 11476787339)) (node (lf 1581231) (lf 1134992876326518812) (lf 1581231) (lf 1581231)) (node (lf 1540295949585891350) (lf 81368088772628) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615731) (lf 945832893065134092) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 6715398548333900709904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 102260219002932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 193522637176864) (lf 1099000916571226162) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023663) (lf 7305757411287486660628) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 6862891440528599253016) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 9298023806540972556346) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 129756869156972) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 6936777505910978658346) (lf 3522845) (lf 3522845)))) (node (node (node (lf 873778601320824964) (lf 3440987) (lf 120960775323704) (lf 873778601320824964)) (node (lf 270353) (lf 819740897712701468) (lf 270353) (lf 270353)) (node (lf 16040714439) (lf 105013292728328) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 990899676335603720) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 95663149137955) (lf 118760544206918) (lf 10537246853)) (node (lf 92487031319406406267060242) (lf 1116988373152989230) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136903762043033) (lf 122606955348006) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732084845) (lf 8117450174931155845132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371656237060) (lf 1080943082922737680) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362575931) (lf 1080973869248479284) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 129757338239032) (lf 1990885) (lf 1990885)) (node (lf 1056833) (lf 972892978165727252) (lf 1056833) (lf 1056833))) (node (node (lf 33537050976269) (lf 9150368770466037219352) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834057990151) (lf 900825484228100160) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 801717702841434120) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 882798992432857130) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 8707746011679214305340) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 8855256896282189807644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63227623530515) (lf 122610311200776) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147479) (lf 1098999263142838280) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1117002666804314179) (lf 129756868477032) (lf 13892706439)) (node (lf 64325255864341) (lf 864786791604420654) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 129757338239014) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 81367618863124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893319) (lf 7379562399781945344016) (lf 10268893319) (lf 10268893319)) (node (lf 8389107765) (lf 1117012562409111604) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1004411581708681284) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 846774590507466790) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 819738700702728216) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 8043744292016778559552) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 945837291111350280) (lf 16175194319) (lf 16175194319)) (node (lf 3309881) (lf 1062947375842525234) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 1098997068951617596) (lf 9740205138888510980100)) (node (lf 7315365901) (lf 9150449837458353291292) (lf 7315365901) (lf 7315365901)) (node (lf 51132995624981) (lf 1004411577950584844) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122617) (lf 882782497342275596) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1543675923) (lf 8855121781696298680336) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1135002771931168814) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 122606955855914) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 7748434233061047418900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330428900450345598996) (lf 963849490866536464) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 9150512902146787754038) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 1004418179181199434) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 1062952873400696870) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 900803493995544600) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 9150666034429723279432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200706664) (lf 1062942977795899400) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227973) (lf 972892980178993202) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548869) (lf 3539279) (lf 107759119401016) (lf 548869)) (node (lf 1564815) (lf 783712100559470620) (lf 1564815) (lf 1564815)) (node (lf 1941645) (lf 9298140915524447191126) (lf 1941645) (lf 1941645)) (node (lf 16846315731) (lf 134148203675656) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 3408255) (lf 8707809066472044118084) (lf 13624500363)) (node (lf 1581201) (lf 9150566931048665137180) (lf 1581201) (lf 1581201)) (node (lf 119311441748119) (lf 1004410478975811604) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 1062926485121597452) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190509587) (lf 783705505637187600) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399648923) (lf 1135009369000722484) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 122608700391480) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 9002857866071852417044) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 702645110390882328) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 9298059835337991585850) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 122610311299164) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 118758664765482) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 120953259130936) (lf 4630585349)) (node (lf 12953329821) (lf 927827290380206108) (lf 12953329821) (lf 12953329821)) (node (lf 1695945) (lf 105014769303560) (lf 1695945) (lf 1695945)) (node (lf 112434676543674628493180980) (lf 118760543928328) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973575) (lf 1135002771931029550) (lf 1062958370959196230) (lf 1140973575)) (node (lf 133053390700723) (lf 7600878309163263246382) (lf 133053390700723) (lf 133053390700723)) (node (lf 136354006220952) (lf 14965735462) (lf 136354006220952) (lf 136354006220952)) (node (lf 68727329366109) (lf 891789699013197836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702645114753925252) (lf 7379517363785671557136) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064504349) (lf 981897974504865844) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 882810542942093372) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 990910675210174484) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 864774695634239512) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 9298059838636526469184) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484325) (lf 891789696731021320) (lf 16980484325) (lf 16980484325)) (node (lf 3522863) (lf 972892979642122282) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 8707755018878469062716) (lf 4764852231)) (node (lf 3154468875) (lf 7379535384781250838556) (lf 3154468875) (lf 3154468875)) (node (lf 102157552558725185994768402) (lf 134153237331976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 666609713215078412) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 136347495596067) (lf 1098999263142936668) (lf 9346855575561)) (node (lf 1499191) (lf 7600959373956556062766) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 105014769418282) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 990873288056291348) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642899) (lf 8043645186436697161744) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 1135043453861691444) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 122610043617348) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 108856349229094) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 7084387477402337886232) (lf 121506840682637) (lf 121506840682637)) (node (lf 1477237857281687560) (lf 9150566950839874437184) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911055) (lf 1062930883167813640) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 8117414167024857743410) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3424633) (lf 1062952873401057340) (lf 1138699)) (node (lf 1351139265865924620) (lf 8043681221830785957916) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 64327672045637) (lf 118760074739724) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 765688906225369100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422773267) (lf 702640710196887568) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023607) (lf 9298276001523035996206) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 122607492333618) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 8707664924895688933396) (lf 1007727) (lf 1007727))) (node (node (lf 87971199107220) (lf 1134986279256752144) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564847) (lf 1135007169977679926) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044872) (lf 122609103339594) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293461) (lf 107759119400998) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 927825091759816728) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 981897974504915022) (lf 13893197963) (lf 13893197963)) (node (lf 1974509) (lf 882803388063301640) (lf 1974509) (lf 1974509)) (node (lf 3162439) (lf 1098997068280528946) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 108858631045176) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 7379481341585722294300) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 945859281344233480) (lf 2007157) (lf 2007157))) (node (node (lf 1140957195) (lf 864770297587589136) (lf 1062968272469459012) (lf 1140957195)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 118760074805268) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 972880883000770572) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465157) (lf 819734300642934800) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001260109995) (lf 963875879145439284) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 14496030776) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 972885281584218132) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 9150287705672744402968) (lf 14698111115) (lf 14698111115)) (node (lf 11953868501719538221060) (lf 1080966172667183162) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584194667) (lf 129755190755432) (lf 7584194667) (lf 7584194667)) (node (lf 3211559) (lf 1098971775351849002) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 134148204068920) (lf 10000375941)) (node (lf 864779649611399312) (lf 1080949679992504348) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1974473) (lf 14965735432) (lf 1974473) (lf 1974473)) (node (lf 1135043461982863588) (lf 118761349333000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723147) (lf 131948912074804) (lf 118761349513298) (lf 5301723147)) (node (lf 33538930286643) (lf 7084387489496965791790) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 122608700391462) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 118756651892748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85772108734596) (lf 9150404794865009737744) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723570860061) (lf 117653516222516) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1004418178241675324) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 990873288862040084) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 963853888912785432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 8855365002464456196160) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 76972793364488) (lf 7584211047) (lf 7584211047)) (node (lf 3326259) (lf 1098971775352242218) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 972892980850081852) (lf 13355901063)) (node (lf 102266259726474) (lf 9150422815860589019164) (lf 102266259726474) (lf 102266259726474)) (node (lf 133605092909203) (lf 122604942049292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 7231790286609372577804) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 6715299469142098378768) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 9150485876150976970798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1004411579963850794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 6567806583544469602324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026202252887867526) (lf 900799095949033488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138551351550138) (lf 864791189650931766) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 1062972120760156228) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 129749620293670) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 7379562404179991855128) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564270279) (lf 9298276011418640646208) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 129749620146184) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 7305793456577180106802) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033287691) (lf 3539321) (lf 7748524331441874059332) (lf 5033287691)) (node (lf 61026049777679) (lf 927827290783072284) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 122604942589964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283609) (lf 801717703244398604) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 7379400270195359711248) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 963870381587218484) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 1004410480989077554) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 909808493555810324) (lf 2105591) (lf 2105591))) (node (node (lf 118757994471574) (lf 9150566924451595370512) (lf 118757994471574) (lf 118757994471574)) (node (lf 96718788228421268288241696) (lf 9298239977124063477814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 990900775847247910) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 963853888913047576) (lf 1319067) (lf 1319067)) (node (lf 1810635) (lf 9150666037728258162766) (lf 1810635) (lf 1810635)) (node (lf 7852679251) (lf 97863514603528) (lf 7852679251) (lf 7852679251)) (node (lf 3424585) (lf 909830483788398648) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1098989367538040888) (lf 1597573)) (node (lf 2214797329) (lf 8043564128240474112028) (lf 2214797329) (lf 2214797329)) (node (lf 1504262753983447054) (lf 122610311200831) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727597867093) (lf 1062952873400696840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946263557) (lf 83568521142296) (lf 9003002007648207601732) (lf 1946263557)) (node (lf 92484965266054652776169490) (lf 927837185984856110) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 122605479460884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 7305793435686459179020) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 927820693310439440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 1135012667535654964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 122610311200824) (lf 942115) (lf 942115)) (node (lf 1056889) (lf 9002893894868871446548) (lf 1056889) (lf 1056889))) (node (node (lf 15944730714125) (lf 6862972505321892069400) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 9150666026733141884986) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 1099008064269221996) (lf 8389501029) (lf 8389501029)) (node (lf 3375405) (lf 9002857878166480322602) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 7748515319844572790844) (lf 13221666949)) (node (lf 1876101) (lf 7084369465202851627036) (lf 1876101) (lf 1876101)) (node (lf 1728595) (lf 122609103093768) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 129756868476936) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 900825483422752832) (lf 9003002015344788996178) (lf 9731956871)) (node (lf 64325524299827) (lf 9150422825756193669166) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694859) (lf 14967046182) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 1062926485121990668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691175955) (lf 837748701165731856) (lf 3691175955) (lf 3691175955)) (node (lf 4362575901) (lf 138546787287092) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 105015977771068) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 1098959680724336660) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1134990677303001112) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 981890277923520576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 81367618715656) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 909824986230226994) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 9002956967253887303740) (lf 40133315338245)) (node (lf 1053944579064422538) (lf 864776895999770652) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970752647314) (lf 122604942196748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 9002677717688710758412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 7600743184681767469072) (lf 10805715085) (lf 10805715085)) (node (lf 104465887019158) (lf 963865983540953134) (lf 104465887019158) (lf 104465887019158)) (node (lf 8389369947) (lf 118760074985514) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 8117333085738890510356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301641) (lf 9150485859658302554128) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 1004418178912763974) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 945859281344233510) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 8043645190834743672856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979639883) (lf 1117002666804412488) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 891806189405683720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 882803390479368242) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 11745452175) (lf 963856087936303132) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 105013292875796) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905708437720) (lf 801717706465624076) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 8855139796094808195088) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 1135007169977434164) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827031) (lf 105015306682418) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 81370840236052) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 9298275985030361579536) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 864793388674187322) (lf 17248559293) (lf 17248559293)) (node (lf 7181262891) (lf 120960776134748) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 134154915053606) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 1134990677303263256) (lf 1826977) (lf 1826977)) (node (lf 15906463941) (lf 1135024762163740756) (lf 15906463941) (lf 15906463941)) (node (lf 8255332403) (lf 107756703383560) (lf 8255332403) (lf 8255332403)) (node (lf 3244363) (lf 103361072824376) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 945863679390810168) (lf 90117)) (node (lf 1237135) (lf 9150666008041444212760) (lf 1237135) (lf 1237135)) (node (lf 1613965) (lf 1135039055815114836) (lf 1613965) (lf 1613965)) (node (lf 16443662515) (lf 120952453529608) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 3539325) (lf 972892981386952772) (lf 13624270987)) (node (lf 1433745) (lf 8043744272225569259548) (lf 1433745) (lf 1433745)) (node (lf 1540295949585793046) (lf 122605479067668) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615707) (lf 118756651499532) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 6862972500923845558288) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 981886979388424244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193522637176864) (lf 105015977410616) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023647) (lf 972880883537641492) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 7084252369413516525592) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 900822185693216826) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 129757339123820) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 846770192461004842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3539291) (lf 14496366648) (lf 1089541)) (node (lf 532513) (lf 837755296490618908) (lf 532513) (lf 532513)) (node (lf 13893165199) (lf 122605478772744) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 107759119400968) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 702640716170477700) (lf 1116988373152940067) (lf 1098997069622706246) (lf 702640716170477700)) (node (lf 102816619585683) (lf 1135002771930906670) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903761928345) (lf 105015306240038) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727732019261) (lf 882782499758440460) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86321931657363) (lf 1116971880478572560) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026781) (lf 1117002666804314164) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 134148203733048) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 8117513229723985657876) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 9297942723055982067736) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217785703672605851654) (lf 8043681241621995257920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 76969572139016) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 8707746001783609655338) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 9002893916859104002108) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 9150404801462079504412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 14966128648) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 129749620686856) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 113255335444515) (lf 134154915053672) (lf 13892968591)) (node (lf 64325524299797) (lf 8855301942174068244526) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 134153237332006) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 846758097832951828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282175639) (lf 7600923328666862616592) (lf 12282175639) (lf 12282175639)) (node (lf 68723570810909) (lf 1135026961187029044) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007269) (lf 909834889686761540) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 1098976173398310950) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 8855256894083166552088) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 8855401031261475225664) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 118757188075528) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 1098976173398360114) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 990895279094595644) (lf 9740205143286557491204)) (node (lf 164930771042316) (lf 9298023790048298139676) (lf 164930771042316) (lf 164930771042316)) (node (lf 64327135158341) (lf 1004413776973873164) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 891789696731234316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 9150269686876188377104) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 9298122879135705120814) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 1062954526829281322) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 972875385979420692) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598984) (lf 981863889644453904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 981884780365381686) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 118760813355082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 1098981670956531750) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 8855337958876459368472) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 9298239987019668127816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194349) (lf 1098971775351734280) (lf 16175194349) (lf 16175194349)) (node (lf 3260741) (lf 945853785262669874) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 1062957271447273528) (lf 155655)) (node (lf 1826959) (lf 6715398554930970476572) (lf 1826959) (lf 1826959)) (node (lf 15906611397) (lf 9298239994716249522262) (lf 15906611397) (lf 15906611397)) (node (lf 16846315699) (lf 882808885621522440) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 9002956971651933814852) (lf 7453250302387237781643)) (node (lf 1974465) (lf 9298140883638609985564) (lf 1974465) (lf 1974465)) (node (lf 135804250415303) (lf 1004411578487455764) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 1098955282677432332) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004497941) (lf 8855220860888101011472) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 900825483422728244) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 122608834625592) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7305793440084505690132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 7895909108658213191704) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 927843783457488954) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1062970471157170268) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 990885382684344362) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1062970465587003448) (lf 1409392645)) (node (lf 10805780625) (lf 85767544537116) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 122607492284424) (lf 1974479) (lf 1974479)) (node (lf 112434676557187076642734132) (lf 990900775847247880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3154255887) (lf 105557411659811) (lf 1098987168515031110) (lf 3154255887)) (node (lf 133053122240658) (lf 819750795330633774) (lf 133053122240658) (lf 133053122240658)) (node (lf 1117012018962432152) (lf 105015977410598) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329366077) (lf 972892977628856332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85772108734610) (lf 7600878292670588829712) (lf 85772108734610) (lf 85772108734610)) (node (lf 68723570860085) (lf 1080977167783411764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1089999768121016514) (lf 1004410481660166204) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018049) (lf 118757188763668) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127537679366701088780) (lf 900803493190074392) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 927847081992372288) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416036) (lf 945832893064773640) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 118758665158698) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 9002902924058358759484) (lf 4764917767)) (node (lf 7181033515) (lf 7600896313666168111132) (lf 7181033515) (lf 7181033515)) (node (lf 102158438002440724053245970) (lf 134155384815624) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 6567707499954620760076) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 5756068777307456864272) (lf 9003074078436385194076) (lf 18143082815497)) (node (lf 31339772796967) (lf 900815588623450158) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 122606955462698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 81370840088596) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 8855301925681393827856) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 9150422830154240180278) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 14495973414) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 837753099212242968) (lf 121508719763613) (lf 121508719763613)) (node (lf 1477237857281671176) (lf 9298140903429819285568) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911023) (lf 1098959680723648520) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 846774593460338738) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 1098981670956892220) (lf 2885787659)) (node (lf 164933992415244) (lf 8855337961075482624028) (lf 164933992415244) (lf 164933992415244)) (node (lf 51132995510293) (lf 122610043158540) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 7231889365801174908940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 6715317483540607893520) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 864791188308672564) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 860290894866645042) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974959) (lf 9002812830075578630164) (lf 974959) (lf 974959))) (node (node (lf 972865490711134356) (lf 8855401004873196158992) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028488) (lf 1099000918181838922) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326229) (lf 1062957271447273510) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 8043708241229526974488) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 1080977167783460942) (lf 14698504331) (lf 14698504331)) (node (lf 2105585) (lf 891810587452260360) (lf 2105585) (lf 2105585)) (node (lf 3211591) (lf 8707854092572713254962) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1098987168514752568) (lf 1106053)) (node (lf 2214830097) (lf 7600842270470639566876) (lf 2214830097) (lf 2214830097)) (node (lf 61028197556295) (lf 122605479125012) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 118759872757768) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946263563) (lf 864770297789153296) (lf 1098997069488488516) (lf 1946263563)) (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 122610043224084) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 846753702739410956) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190509573) (lf 837748699420852240) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010609527555859234970) (lf 981890277923356724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843811) (lf 14497079352) (lf 843811) (lf 843811)) (node (lf 1056893) (lf 8117450179329202356244) (lf 1056893) (lf 1056893))) (node (node (lf 14698373275) (lf 9297861658262689251352) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1116994970223018042) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389501035) (lf 129757338239080) (lf 8389501035) (lf 8389501035)) (node (lf 3260711) (lf 7231970447087142141994) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1099008059235991608) (lf 1155205)) (node (lf 319523) (lf 1116978477548339228) (lf 319523) (lf 319523)) (node (lf 1646737) (lf 105015977410568) (lf 1646737) (lf 1646737)) (node (lf 1135043461982863588) (lf 990907372917112840) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 136352529055796) (lf 1062968273408983122) (lf 5301723143)) (node (lf 31339638579221) (lf 837765193840148526) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278171) (lf 122608834625574) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 1098997065730392076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 9297978747454954586128) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 119852807913524) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 118760075132988) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 8707854076080038838292) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736230924) (lf 981868287690702872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 9150512907644345892928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 1062926485121237000) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 9003074050948594499626) (lf 3424565) (lf 3424565)))) (node (node (node (lf 108861718642823) (lf 3408241) (lf 8117513251714218213436) (lf 108861718642823)) (node (lf 128655344124075) (lf 9297996768450533867548) (lf 128655344124075) (lf 128655344124075)) (node (lf 1089990970954113218) (lf 1004400582834143244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 7748299120674179547148) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 6862873421732043227152) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407757334) (lf 9298059828740921819182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004413778987139114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 765693304271880212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 7896107262643771342864) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730652) (lf 8043645207327418089526) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 134148203675686) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730829) (lf 7600923333064909127704) (lf 121508719730829) (lf 121508719730829)) (node (lf 14564270277) (lf 927851480038883400) (lf 14564270277) (lf 14564270277)) (node (lf 62129856946281) (lf 93462246801416) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440961) (lf 7453367409167124955186) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885902347) (lf 3187075) (lf 972886384317087812) (lf 2885902347)) (node (lf 11142112669538808283150) (lf 7896134290838605381660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879316) (lf 1062972117002059788) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284696) (lf 6936777489418304241676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013707411) (lf 7600761199080276983824) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 981884780365135924) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 1004418177570586674) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 945837291111645204) (lf 2105583) (lf 2105583))) (node (node (lf 118757994471572) (lf 9298140877041540218896) (lf 118757994471572) (lf 118757994471572)) (node (lf 11806492703664705601568) (lf 9298276005921082507318) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 122609640210514) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 1098993765584617510) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 981868287690965016) (lf 1319063) (lf 1319063)) (node (lf 1941707) (lf 9298276019115222040654) (lf 1941707) (lf 1941707)) (node (lf 7852679219) (lf 1062947375842476040) (lf 7852679219) (lf 7852679219)) (node (lf 3457353) (lf 945859281344233528) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 118761349333048) (lf 1138823)) (node (lf 4362346521) (lf 8855220867485170778140) (lf 4362346521) (lf 4362346521)) (node (lf 13893198023) (lf 14966128703) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 1098981670956531720) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 864776894657355804) (lf 1062957271447568452) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 95663149187118) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 1062972117538930708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 7453367388276404027404) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840616371656237074) (lf 79170474770448) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9224227823600260169882) (lf 927851479636181044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 12818645048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 972886381095862292) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 7084333434206809341976) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391789) (lf 7305793452179133595690) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1613957) (lf 3228003) (lf 972885284268572732) (lf 1613957)) (node (lf 1867908) (lf 7379517370382741323804) (lf 1867908) (lf 1867908)) (node (lf 50033618231379) (lf 122609640030216) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105316) (lf 134154915053576) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745222795) (lf 927847081589604387) (lf 1098993765584797778) (lf 11745222795)) (node (lf 64324987412501) (lf 9297996778346138517550) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 122610311200806) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 1098955282677825548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838659603) (lf 8855274904083629555728) (lf 5838659603) (lf 5838659603)) (node (lf 8389140541) (lf 981902372551442484) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 122608163815484) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 93462246801446) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 7084369463003828371480) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489704943750) (lf 1080969471202066496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 846758097832804360) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522871) (lf 118759201636402) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 990910677894529084) (lf 40133852274697)) (node (lf 4093992973) (lf 7896071240443822080028) (lf 4093992973) (lf 4093992973)) (node (lf 8929206034056095482002) (lf 1004406080392364044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 801717702841647116) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 684626313834856464) (lf 1187981) (lf 1187981)) (node (lf 135252682399922) (lf 981880382318870574) (lf 135252682399922) (lf 135252682399922)) (node (lf 6241869853) (lf 990896932791222314) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 801722101290909716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18143619751945) (lf 9298059812248247402512) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 900819986669961270) (lf 532543) (lf 532543)) (node (lf 62129454243913) (lf 1004423676470984774) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408145) (lf 118759872757798) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939724) (lf 8855301930079440338968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081278475) (lf 1135017065582329928) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657386792662171752) (lf 118758664650760) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3547567) (lf 8707746006181656166450) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 7748542345840383574084) (lf 10403029131)) (node (lf 16040452267) (lf 981870486714220572) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 122605478920212) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477912) (lf 846753699786588172) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 9150287701274697891856) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 864793387331960884) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 122607492726834) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 1062930883168108564) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 6420169582758764707864) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 8043645209526441345082) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 122610312216668) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 1062970465587003430) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 8043744270026546003992) (lf 1269911) (lf 1269911)) (node (lf 15906611403) (lf 1080983764853276756) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 108856349229064) (lf 7718199347) (lf 7718199347)) (node (lf 3260747) (lf 1062952873400696888) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 118760409694264) (lf 155653)) (node (lf 1564823) (lf 9298239960631389061144) (lf 1564823) (lf 1564823)) (node (lf 1941725) (lf 1135043453861691476) (lf 1941725) (lf 1941725)) (node (lf 16577880275) (lf 6979780616) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 3359103) (lf 8117513256112264724548) (lf 11476885643)) (node (lf 1974447) (lf 8855401011470265925660) (lf 1974447) (lf 1974447)) (node (lf 119311441748167) (lf 1004406080929234964) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 990868890009927692) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 7084333429808762830864) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 1080966172666970164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23623368736) (lf 122608163455032) (lf 23623368736) (lf 23623368736)) (node (lf 2023615) (lf 846758100785922068) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 7379400274593406222360) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 8043681238323460374586) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 134154915668084) (lf 16040943787) (lf 16040943787)) (node (lf 3408159) (lf 882798990016839722) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3244381) (lf 129756868476984) (lf 872488965)) (node (lf 10805813401) (lf 864776894657495068) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717255) (lf 12818104328) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582258228) (lf 1062957271447273480) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1171471) (lf 1116988373153112110) (lf 990900776652734534) (lf 1171471)) (node (lf 133603213631667) (lf 6863008546213539004462) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221000) (lf 122607492284454) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558125) (lf 8707745985290935238668) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321931657349) (lf 1134986279256490000) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311931) (lf 1135017065582231604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 134153237332024) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 945837292588253204) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 819738698689445912) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 8855337980866691924032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 846753699786227720) (lf 16175177957) (lf 16175177957)) (node (lf 3457327) (lf 9002893906963499352106) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 972886383780216892) (lf 4764803079)) (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 129755190755336) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 134148204068872) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 117653516222531) (lf 1099008065946943596) (lf 7600842263877932630150)) (node (lf 11363716799950764785684) (lf 9150449847353957941294) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 121510733439131) (lf 134155384815654) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 882786895388786708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429659287) (lf 864770298930003984) (lf 14429659287) (lf 14429659287)) (node (lf 8389107741) (lf 1117024657037197364) (lf 8389107741) (lf 8389107741)) (node (lf 1876165) (lf 1004413780731969604) (lf 1876165) (lf 1876165)) (node (lf 3326211) (lf 103358120001574) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 9150404799263056248856) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 990873288056143880) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 7231970451485188653106) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 8707854098070271393852) (lf 9740205143287027277830)) (node (lf 164933992415274) (lf 900805693018800156) (lf 164933992415274) (lf 164933992415274)) (node (lf 46734814781461) (lf 945860934504169484) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621024313) (lf 118756651352076) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 9297843639466133225488) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 9150666020136072118318) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820701) (lf 1099000916034355242) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 8117369114535909539860) (lf 1056879) (lf 1056879))) (node (node (lf 119307280507029) (lf 1080943082922999824) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564859) (lf 1080963973643927606) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 122610043666506) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178773) (lf 945863679390810150) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 9150485864056349065240) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 9298276015816687157320) (lf 14698537163) (lf 14698537163)) (node (lf 1974511) (lf 97860293378056) (lf 1974511) (lf 1974511)) (node (lf 3293509) (lf 9002956961756329164850) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 1098986069003108408) (lf 155659)) (node (lf 8191210140627507527822) (lf 6862972507520915324956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 9150666044325327929434) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 891816085010481160) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 3506559) (lf 990910678431400004) (lf 1155085)) (node (lf 1974417) (lf 9150666010240467468316) (lf 1974417) (lf 1974417)) (node (lf 119311441649815) (lf 1004413777510744084) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 7231970430594467725324) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190542357) (lf 9150368766067990708240) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 927847081589604404) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 122609103093816) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 7453367392674450538516) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 8043483061248158040088) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1062972122370768988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 93465468141610) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 1098999263142838328) (lf 4630618117)) (node (lf 12953329817) (lf 963856087936040988) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 4228317192) (lf 1695889) (lf 1695889)) (node (lf 139104933028083) (lf 1062958370958917640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 105557613084724) (lf 8707854105766852788298) (lf 5301739535)) (node (lf 133053390676114) (lf 9150404811357684154414) (lf 133053390676114) (lf 133053390676114)) (node (lf 136354006106264) (lf 122608163455014) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727329235005) (lf 9002956940865608237068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83572884127876) (lf 819734302656217104) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124061) (lf 1117005965339246644) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1004411581171810364) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 1062968269248233492) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280084) (lf 927825091356950552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 7896134310629814681664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 118756651139080) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 8707854088174666743850) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 909830485801779260) (lf 4765048839)) (node (lf 102816082649227) (lf 837755298235498524) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 1004384090159480844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 666609714423037964) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 6420151563962208682000) (lf 1099008059235991656) (lf 1224988445433233416)) (node (lf 31339772698647) (lf 8043681231726390607918) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 1062930883167961108) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 9150449830861283524624) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 7379562420672666271798) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 107764958167108) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 120952453529638) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 8855274908481676066840) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512069) (lf 9150666030031676768320) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 3758407688) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 8707709977384637136946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3473785) (lf 9003074060844199149628) (lf 5033271307)) (node (lf 1433647) (lf 9150485866255372320796) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1004423672578670604) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259417144) (lf 765688909446594572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 6862891436130552741904) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 900819985864507444) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353243) (lf 1004406082942500914) (lf 16980353243) (lf 16980353243)) (node (lf 14093889000144529899582) (lf 846758097833099284) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 972865490711134356) (lf 9150548910053085855760) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 70922862567481) (lf 9298140897932261146678) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925227) (lf 118761350226002) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 1098986069003108390) (lf 3375385) (lf 3375385))) (node (node (lf 516111) (lf 9150512885654113337368) (lf 516111) (lf 516111)) (node (lf 8634058124478159274122) (lf 1117005965339295822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 945853783786012680) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 1098976173398753330) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 118760812396600) (lf 1138821)) (node (lf 4362346525) (lf 783712102706954268) (lf 4362346525) (lf 4362346525)) (node (lf 43435743043599) (lf 14965792806) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329415253) (lf 990895278289027080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140957189) (lf 783709901133471768) (lf 990899677141106756) (lf 1140957189)) (node (lf 32439150206995) (lf 864786790262145070) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798002144061571270) (lf 1004423673115541524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 8707709956493916209164) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801187861) (lf 864770297587728400) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 1080969471201902644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 14967046200) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 882786897804951572) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 783709901536215064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 1135009369000935482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194661) (lf 134153237332072) (lf 7584194661) (lf 7584194661)) (node (lf 3309863) (lf 8117414162626811232298) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7305793462074738245692) (lf 13221601413)) (node (lf 352291) (lf 1134992876326256668) (lf 352291) (lf 352291)) (node (lf 1974417) (lf 107764957872136) (lf 1974417) (lf 1974417)) (node (lf 138555110105330) (lf 1098993765584617480) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301985295) (lf 837769590745808950) (lf 1098997070428012626) (lf 5301985295)) (node (lf 64325255864371) (lf 8043618181331607306286) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978123) (lf 122609103093798) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 990868890815528972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 7084387473004291375120) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 131948912214068) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 1004423675799896124) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 9003001981259928535060) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1080947480969248792) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 9298086860234290741312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 1098955282677071880) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 846774590507515954) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 945859282820808764) (lf 13745036271623)) (node (lf 128654538793098) (lf 7379562406379015110684) (lf 128654538793098) (lf 128654538793098)) (node (lf 981902380672499858) (lf 76970042261516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 972858892767887372) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 7084234350616960499728) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 927837186387722286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 945860936517435434) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 6936741465019331723284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13745439023113) (lf 8043681215233716191248) (lf 13745439023113) (lf 13745439023113)) (node (lf 138551150198940) (lf 8855301946572114755638) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 882808885621522470) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 864774696976515096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 981894675970031688) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926084186217) (lf 846770192460890120) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473729) (lf 7748515314347014651954) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033385995) (lf 3219847) (lf 8117459212916736180292) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 8855364982673246896156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509764628) (lf 1098983321835044876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140754200477940) (lf 7231925394598193938444) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161191059) (lf 702640712344371216) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 1080963973643681844) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 138553297944732) (lf 118760075051058) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 118757188370452) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 9150666003643397701648) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 7379562422871689527354) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 1062972121699680338) (lf 7449960523) (lf 7449960523)) (node (lf 3490073) (lf 14496366630) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 1080947480969510936) (lf 1319055) (lf 1319055)) (node (lf 1663117) (lf 981902372551442516) (lf 1663117) (lf 1663117)) (node (lf 7986896947) (lf 1098976173398310920) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 118759872757816) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 990907372917112888) (lf 1204359)) (node (lf 270361) (lf 9150368772665060474908) (lf 270361) (lf 270361)) (node (lf 16040714443) (lf 105012755791880) (lf 16040714443) (lf 16040714443)) (node (lf 66528305913909) (lf 945863679390810120) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537246859) (lf 864776894858919964) (lf 1098986069003403332) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 981880382318608430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136903762043081) (lf 1099000914557960212) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 7748515293456293724172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840614172431630340) (lf 963849490866274320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 109956800512052) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 14966128696) (lf 1892581) (lf 1892581)) (node (lf 1056881) (lf 8117459186528457113620) (lf 1056881) (lf 1056881))) (node (node (lf 51129505521685) (lf 783709903683698712) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834058006599) (lf 9298276008120105762874) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 666609712007053320) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457325) (lf 7748515309948968140842) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3260771) (lf 8117450201319434911804) (lf 1105927)) (node (lf 56628540137479) (lf 819740899725983772) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834460741651) (lf 14497079304) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023543) (lf 120953259130888) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 927847081589628992) (lf 120960775422044) (lf 13892706443)) (node (lf 33538930286613) (lf 7379562416274619760686) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374874) (lf 14966128678) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245789) (lf 9003074034455920082956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 9150422809263519252496) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1080981565829988404) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 1062972120223285308) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 846770192460890150) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 7379517368183718068248) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 1116998268757901376) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 882786895388639240) (lf 16175194347) (lf 16175194347)) (node (lf 3178809) (lf 990889780730855474) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 118759873118268) (lf 9739988966106397196292)) (node (lf 7315365931) (lf 8043645193033766928412) (lf 7315365931) (lf 7315365931)) (node (lf 51132995625029) (lf 882810539720867852) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 76969572352012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319057) (lf 7895891089861657165840) (lf 1319057) (lf 1319057)) (node (lf 1107989974220161174) (lf 1080959575597416494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605909) (lf 1004423674591936554) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513899808129212) (lf 6936777493816350752788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 927820693713305616) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 8855337975369133785142) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 122608834904134) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 990895278289027110) (lf 3440913) (lf 3440913))) (node (node (lf 8117414155484147122316) (lf 9150449835259330035736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063694914) (lf 8855401035659521736776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723052) (lf 990885382684229640) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178821) (lf 9002893911361545863218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 909834883848290372) (lf 11476770955)) (node (lf 16040452239) (lf 1080949679992766492) (lf 16040452239) (lf 16040452239)) (node (lf 65426780905495) (lf 1004396185324437524) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754200461528) (lf 882782497342423052) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14161240211) (lf 9297861653864642740240) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 900822184887795764) (lf 33539064487979) (lf 33539064487979)) (node (lf 23623368796) (lf 1062954527366152242) (lf 23623368796) (lf 23623368796)) (node (lf 2056415) (lf 1098959680723943444) (lf 2056415) (lf 2056415))) (node (node (lf 3959644171) (lf 702645108243398680) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 14497079400) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 1098999263142838310) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 8855401009271242670104) (lf 1269903) (lf 1269903)) (node (lf 14832722061) (lf 1117012562409111636) (lf 14832722061) (lf 14832722061)) (node (lf 16577896691) (lf 111055640920072) (lf 16577896691) (lf 16577896691)) (node (lf 3293515) (lf 1098981670956531768) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 990899676335603768) (lf 286725)) (node (lf 1826967) (lf 9298275989428408090648) (lf 1826967) (lf 1826967)) (node (lf 1810573) (lf 9150566962934502342742) (lf 1810573) (lf 1810573)) (node (lf 16577880243) (lf 129749620293640) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 3383707) (lf 945863680867319876) (lf 13624369291)) (node (lf 16174817455) (lf 9150548916650155622428) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415315) (lf 882810540257738772) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255332443) (lf 76972793724940) (lf 8255332443) (lf 8255332443))) (node (node (lf 29139004465171) (lf 7379481334988652527632) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399648939) (lf 1116994970222805044) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 107764957872184) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 8707709960891962720276) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 7600761203478323494936) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 8855337977568157040698) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 134155385634932) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 909820588183715882) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 134154915053624) (lf 1409359877)) (node (lf 10805813393) (lf 900805692213329948) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 14965587976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 1098986069003108360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973579) (lf 1135002771930857507) (lf 9003002008747719229510) (lf 1140973579)) (node (lf 102266796662930) (lf 7084369475098456277038) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311374549144) (lf 12818251814) (lf 119311374549144) (lf 119311374549144)) (node (lf 70926889492573) (lf 9002893890470824935436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 702645114753925252) (lf 7084369458605781860368) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094124085) (lf 113255335444532) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 134155384815672) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 9002956945263654748180) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 837753097467363352) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 9150485886046581620800) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517101) (lf 882782497342062600) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 891806191687614506) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 891816087292264508) (lf 2617368583)) (node (lf 3959808043) (lf 7084387479601361141788) (lf 3959808043) (lf 3959808043)) (node (lf 63227757748243) (lf 129757338238984) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 1099008059235991560) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 119852807913507) (lf 1062970465587101788) (lf 1187857)) (node (lf 11363716799950966136852) (lf 9298023799943902789678) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120410684874907) (lf 93462716678186) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 945837291111497748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 7896071233846752313360) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 1135039055815114804) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 1004418178778546244) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 107756703383590) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 9297978751853001097240) (lf 103914654638221) (lf 103914654638221)) (node (lf 1477237857281687620) (lf 8855419045659984740416) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040943791) (lf 81370839941128) (lf 16040943791) (lf 16040943791)) (node (lf 3440955) (lf 972880885550907442) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277828) (lf 3375481) (lf 9003002003250161090620) (lf 9740205143287027277828)) (node (lf 164933992267788) (lf 7896107269240841109532) (lf 164933992267788) (lf 164933992267788)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 1098955282677284876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 6420169578360718196752) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 9298239972726016966702) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 97860763189298) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 801722104512135188) (lf 1007735) (lf 1007735))) (node (node (lf 119307817394325) (lf 1116971880478834704) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564855) (lf 1116992771199762486) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 1004423676739420234) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277077) (lf 118760409694246) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 9298059816646293913624) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 963883575726997582) (lf 15772278987) (lf 15772278987)) (node (lf 17248952557) (lf 846774590507466760) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 118759202029618) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 118760543928376) (lf 286739)) (node (lf 1318945) (lf 7084333436405832597532) (lf 1318945) (lf 1318945)) (node (lf 1062970471896088716) (lf 9298276025712291807322) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224480056519836713138) (lf 909830483788398600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 3539327) (lf 118760409989188) (lf 15944059559947)) (node (lf 131954281660560) (lf 9298239962830412316700) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415255) (lf 1004418175557320724) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 7748479264659274694668) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801155093) (lf 9297942718657935556624) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393259) (lf 105558753935412) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 122609640030264) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 7748515297854340235284) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 8855139800492854706200) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910847266882) (lf 981886979388637242) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 1099000919389798492) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 1062942977796014122) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 129749620686904) (lf 4630683653)) (node (lf 12953329809) (lf 981870486713958428) (lf 12953329809) (lf 12953329809)) (node (lf 16174932169) (lf 12818251784) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028069) (lf 1098987168514752520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 131948911951907) (lf 990910679370924114) (lf 3154239499)) (node (lf 1089973376620322962) (lf 9297978763947629002798) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 107764957872166) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 990910674673303564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85771907383428) (lf 8855256889685120040976) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389107771) (lf 1135020364117164084) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 1004413780195098684) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 1098997066267262996) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 85837127663781805736280076) (lf 83568521281560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 8043708263219759530048) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 990868890009567240) (lf 7584211051) (lf 7584211051)) (node (lf 3309875) (lf 1062942977796407338) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 8707773033276978577468) (lf 13355835527)) (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 105012756004876) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 6936642381429482881036) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 684626311687372816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 8855337970971087274030) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1004410480452206634) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 1098959680723795988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 9298023783451228373008) (lf 14429905047) (lf 14429905047)) (node (lf 105565801365660) (lf 7600923349557583544374) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449927719) (lf 122608700686404) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 6979780646) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 9297996766251510611992) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502125765) (lf 9298239982621621616704) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 103358119854088) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 9002857882564526833714) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885804043) (lf 3506553) (lf 7453376426261984362564) (lf 2885804043)) (node (lf 25841409253391) (lf 9298059818845317169180) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 105012756545548) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 9002776796880513089548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 7084252365015470014480) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 100061195714612) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 882810542271004722) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 882786895388934164) (lf 2105595) (lf 2105595))) (node (node (lf 118757524684948) (lf 9298122862643030704144) (lf 118757524684948) (lf 118757524684948)) (node (lf 11806492703664705601592) (lf 9150666024534118629430) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 122610043732050) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 118760543928358) (lf 3408153) (lf 3408153))) (node (node (lf 10551816850932691550222) (lf 9298086838244058185752) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663173) (lf 1135020364117213262) (lf 1663173) (lf 1663173)) (node (lf 7986913395) (lf 118759201587208) (lf 7986913395) (lf 7986913395)) (node (lf 3342663) (lf 882808885621522488) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 990902974870536248) (lf 1204357)) (node (lf 270365) (lf 7895990175650529263644) (lf 270365) (lf 270365)) (node (lf 1504262753983479822) (lf 122609640030271) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727329415221) (lf 103361072824328) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946296333) (lf 783709902542848024) (lf 8707854102468317904964) (lf 1946296333)) (node (lf 63225878437907) (lf 900815587817979950) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571222) (lf 105013293416468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 9002857861673805905932) (lf 16846250203) (lf 16846250203))) (node (node (lf 83417800140907063963435012) (lf 900799095143563280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 1116998268757737524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876579) (lf 120959097602104) (lf 876579) (lf 876579)) (node (lf 8658034801) (lf 8707745989688981749780) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 6715398552731947221016) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 9150566947541339553850) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389533805) (lf 134155384815720) (lf 8389533805) (lf 8389533805)) (node (lf 3326247) (lf 846770195413827626) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1220741) (lf 3162467) (lf 7453367414664683094076) (lf 1220741)) (node (lf 417827) (lf 6863008536317934354460) (lf 417827) (lf 417827)) (node (lf 131955221397648) (lf 122608700391432) (lf 131955221397648) (lf 131955221397648)) (node (lf 136355885498596) (lf 14496366600) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956875) (lf 900825483422728227) (lf 990907373722501202) (lf 9731956875)) (node (lf 33538661834773) (lf 8855274920576303972398) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 122609640030246) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 7379535378184181071888) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 136347495596084) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 103361072848956) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1062930883168501780) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 1116976278525083672) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 963875879145603136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 801722100888010760) (lf 7449960495) (lf 7449960495)) (node (lf 3424567) (lf 882803388063350834) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 8707809062073997606972) (lf 13745036271621)) (node (lf 128655344099466) (lf 7600923335263932383260) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089988771729391762) (lf 105012756152332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 666609717644263436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187983) (lf 7379382255796850196496) (lf 1187983) (lf 1187983)) (node (lf 135801968418967) (lf 9150512897748741242926) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869909) (lf 1004418177033715754) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 7231889370199221420052) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301653) (lf 8855337954478412857360) (lf 31337759301653) (lf 31337759301653)) (node (lf 138551351550108) (lf 9150449851752004452406) (lf 138551351550108) (lf 138551351550108)) (node (lf 135255904018630) (lf 1004413780866187334) (lf 135255904018630) (lf 135255904018630)) (node (lf 3326221) (lf 891816085010481190) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 7896071238244798824472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 1080973869248577608) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 882798990016725000) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506497) (lf 972885283597484082) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033517067) (lf 3375485) (lf 8707755023276515573828) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 9298086840443081441308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 1099000914021089292) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 972875385442549772) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 7895909104260166680592) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404404) (lf 1116992771199516724) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827035) (lf 1004423675128807474) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 990873288056438804) (lf 2105535) (lf 2105535))) (node (node (lf 1946378251) (lf 9298239956233342550032) (lf 1946378251) (lf 1946378251)) (node (lf 12953559201) (lf 7600923351756606799930) (lf 12953559201) (lf 12953559201)) (node (lf 8255266891) (lf 1099000918718709842) (lf 8255266891) (lf 8255266891)) (node (lf 3522841) (lf 129756868476966) (lf 3522841) (lf 3522841))) (node (node (lf 1564833) (lf 1116976278525345816) (lf 1564833) (lf 1564833)) (node (lf 14832722117) (lf 1080981565829988436) (lf 14832722117) (lf 14832722117)) (node (lf 8255332435) (lf 103358120001544) (lf 8255332435) (lf 8255332435)) (node (lf 3195211) (lf 990895278289027128) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1098993765584617528) (lf 1204363)) (node (lf 4362346513) (lf 9297942725255005323292) (lf 4362346513) (lf 4362346513)) (node (lf 13893197967) (lf 122604941836296) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 118760409694216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537279629) (lf 900815587818102830) (lf 9003074065242245660740) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 1080959575597154350) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441666201) (lf 105014769303590) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 972885281047347212) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 981863889644191760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 981894675969933364) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 129755190755384) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 891794097059708948) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 8855220865286147522584) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630687948871) (lf 7600959383852160712768) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 765688905285599240) (lf 16175177963) (lf 16175177963)) (node (lf 3506477) (lf 972885283060613162) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 882808888037507132) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 7896026204447548293148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 63228026200147) (lf 14967046152) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147507) (lf 1062970465587003400) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 1117002666804314147) (lf 1098999269853921372) (lf 11745222791)) (node (lf 64325524332597) (lf 7600923345159537033262) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388745191309338) (lf 129755190755366) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245757) (lf 801722100888158228) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893331) (lf 9297996761853464100880) (lf 10268893331) (lf 10268893331)) (node (lf 4094074909) (lf 1080983764853276724) (lf 4094074909) (lf 4094074909)) (node (lf 1941733) (lf 1099000917242314812) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 97860293378086) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 7600878297068635340824) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259987013) (lf 1135012667535818816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194343) (lf 891794094777597960) (lf 16175194343) (lf 16175194343)) (node (lf 3277113) (lf 97863514652722) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760533807327459983364) (lf 3178869) (lf 1062968271932588092) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 8855301932278463594524) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045651) (lf 1004410478438940684) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 846753699786440716) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 8043465042451602014224) (lf 1204243) (lf 1204243)) (node (lf 135252682399894) (lf 1116988373153251374) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398294557) (lf 105014769811498) (lf 51133398294557) (lf 51133398294557)) (node (lf 9335178535360133824700) (lf 7231925398996240449556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330320810210796666888) (lf 9150512881256066826256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 9150485880549023481910) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 1062972120894373958) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 103361072824358) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 9298023787849274884120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175256455500754599946) (lf 9150566955237920948296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723048) (lf 93465468026888) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195205) (lf 891810589734125618) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 8707773037675025088580) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1116978477548601372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540295949585891398) (lf 1004400583371014164) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2056315) (lf 909804095509299212) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 783705503489703952) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 927843783054671924) (lf 33539064422427) (lf 33539064422427)) (node (lf 23623073824) (lf 1062972119552196658) (lf 23623073824) (lf 23623073824)) (node (lf 2056383) (lf 7231970434992514236436) (lf 2056383) (lf 2056383))) (node (node (lf 6107127819) (lf 6715317487938654404632) (lf 6107127819) (lf 6107127819)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 14967046248) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 801734195918815274) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 8855419023669752184856) (lf 1564827) (lf 1564827)) (node (lf 1810629) (lf 1135026961187029076) (lf 1810629) (lf 1810629)) (node (lf 16846332147) (lf 115454224302088) (lf 16846332147) (lf 16846332147)) (node (lf 3342667) (lf 891820483057057848) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p36586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf52543c3c5078242824b6ca87012e25b28c5c991012e238a8c4ce8302ba39528c3c3c50a660e528c2c41d07d92bde4e29185230e2bac1798af6a30f0b9c1758b16a30b27144db89a505d226a28c1c037024d460637c86ef0cf545fe38886b4a2fb051424b517b86ca17fc301831aa2f300b48b9517783f605aa8bac3650bfe180c18a51738a6e0e5a3f2c8270fc945c60f881fb02e145be2a186328ed3209c3b4516d806608ea8b5c53b0da218ca8b4c6d30c69459e1be81a3220a1d2c8b2c7e70ed71f343b54e339c6639042318e20a2c704540d651618e4e1b728afc5b506c202ac13a515d90f221ec42943738e260d6c111833b06e5456e2da85970bb9140e38e8502a2b305cc3b25157a27a1c8c38547ab870e13ec27c83ba82e721cc3d5416f82de07cc0b9515581fe116a168c35f05a1454e014839300be454639b87dea2470d6c891514f80520e4a8a6c7cf2297221c3d051498a0606ac8a3c82b0ef721ec3bd5145845a450e0a28170a2831c742d984190bbe44fe88e8800a27b1a34345852aa277160c2e7513783d2033a89ac68f09e21b72899c2232246140c898c7d7106320cc418512384460dd2887c143201f08b40b8484b8d120604181484386ca1a643f4c5bd0e151e3e30680ff0555077e2fe852b0c9218da0eec1dd03e2077a3a5c2bb08de039408f473b8aa201341d2473790ea1d2a399c031039a04ba309d0231c02151480283c5201e1fa480a83810a5a14fc81283930fc21cec42585710c261e3c2cd46138a5a150c8138e01201e1fa480a853f204a151480283c507020e4c3ee8733106e1f7c39b88431e9608cc2a691330c26159a33ec6910e1519e633e86f10cf11e3e891853f204a38042a29005078a403c3f49015070214b41c987dd0e6620dc3c78543204e14848878f4b0ab2010c1219133059217cc89882ab1f75448e1198f4aa21f14b4700900f0fd240541c08545200a0f141c987df0e6e210c8918566a01f00a42a290048fd31fa41be900ea2171c9436b47e98fd2403e1f790048fd3443c70085230a3e0f1489a87dd0e661fa4885900f07d9442e1f88543204e442c70083c5226a1f8439d8825226e3bd41f984af2042409c81286a909d6068c89cc3f51d0544de25783f12042150c813910b221e38041e291350fc21cec41287df0e6e1d2c3ee8733101644dc06f913101ea113480d51379c02150c81385230a7e00dc81280210d5200f42758063032e054c093510b88de11a42318ef52042406c07a910aa26b14b41c9510b8a461484231910aa2670e042b8851aa26317c42f9901b01fe3eea897c197023d44b6112816ca257028c0da81c1041944a6186820ca24f1f84892c8651095403e208841b201e152c02283a28e7f1cfc4308628a24715347a551218cae053c16e51158a42444e18382aca21f022403f8f891d06097c29f9024a217406c26084588feb1fd443987dca20b14e4017846f072d440e23380e7023d43d632b814f092d41f610b81ef0a021e0c44388288ecf213c3b34caf897e07bc40f887b0f091ff633687f78eea20cc43741318d1e133a095c131002e04aa3f6c07d01451b8634c831480b303c4077820c800f016405580070dc2100c3fe8029004608ec29685430a7e427c80586631ed6153488a87978ace1e46889878e8dc3442c87a40078156016402b80ad018e029400391028dbf13ec2e6842680131b7c37786e0800f001c2018029004e0024001879707ea3c342b883e10fee1cdc3c891151d891e5e011823b0a8600a400480030f2e0fd4840857107c21fdc39b8791222a3db23cbc02300521e5c88781b5039a070404e87ed09f610a42918caf1eaa3d1c10682bf21d626aa3f6c523196232bc7aa8f47041a0afc87589ac8f2f14bc00480030a9a44543c787910e661cdc42087f70ace198c1fa91052001001e20180068e8f1d1c3cb423f904e1fb2003c0230476009c0148f150012000c29083f5201241f42b883e10fee1cdc3c88f69000e000411f82c9059618ec7ec51038156442c881511f8dda177c442911d910e214288dc79110ea1fda88cc8730fe9440e02c90f58052009488190f4a22f1ccc3f45115800e00042a68240a22721cc4205103a2063982888c1450419443e01480270046028c00f8ec5004604ba407c73f101d44362a583a2a217008c88351098e6e210a3d6c73f0f591fae39b87eaa20f151411d51058ae20f82881c001000e1534120878f0e6621040148025004639f411d852d0a86159c3318ea687330e141cc510190ea1e423fec0290ffa008c11d47fd8a8a14fc84d47438e861ff287fc7170cd51df63ce88590ef943f61c283d1073143ee439878e8f7b1e3c43987bca0fb151483e50f98a9a159a87ac029004a008c87a50f781ea04ba87ac23b0a8a3a8a879c0d321e320bc3afc8590ebd43be0a4814d004143b60a58147004143ae0a0813f004143a63478189099d439e05580d083db07b40f48685060a1adc3e1888710ed43961ad83728c7703cc15546358c76148431a49c5938a439417882e5137543964e28b5705c627724e2c2ef05c20bb44e250e3864e2de2870d00508ba406a86fc3b908520eea86ec0f321b7180c15550d983e607ec0ed50d7844a050c0b850d58dee1bd40dc81c50419434e234845d203d38a61df83c51c51434637b86ef030e0c5a867c031025d) (ReplayFast.packedGroup 6 0x49262728b36a48f0f945965245835e451c28052438fb22172920c7310fb91dbe3bd876ea47f48e428247758eea1f5a91ec1e9060948ee28092399062216a8b9d17301a148de400875884ef16e413b5235a2ba1ada919c20302e148c628086b7245f2184415522da44248ae87880d0a453027c0eb5227815a2cb2912c39323d31f943c551df826e05828e1c83b105146ee3a28828a3431d043c550f3a1e648828c3c1ef1079461606785dd22e71d8c42e51678a72482a8adc4e3166d454e38984e70a01453e4188500a293215c2ee51378f9620d2899c0ff0c1a0ab2895c013003a04ba886c4df23d1437e1099136911f00c489543898712470a446c3892309222e1c591ba911313948ef488787864682442c217229121ee1be915290f31c6428048758e22456a439c35b226521ae01491868fd31a343f4486586fa45ca42cc37d229d20ce0179166904f0dfc886474b805e1d2a14cc23705310dd61ad837484eb0d8413a4807843e439a1d2c37f07490b4e1af82d2848708cc12142418466090213bc36104ed09ce1b0827287c30e041f042d586be0b52150c23705410a7e11b829e853708dc14d437186b60dc21b7c35b06dd1f6e1c390de87270df41c9438f86fa0e3a1cbc37d072d112e1c1844a87470dfc1d14449870611223c3c7db0f0d1f663ed87d88f971f6c3e547bb8fb61eea3d4c7db0f511dde3ed87768ec71f6c3b141ef906607ba3bfc8330efd1f3641988068ec320cc3b0477590661dd2008c7cd00211d5e3e687568ea31f343a847b18f9a1ec23a0c8270e81215e42c8856900b216440247f390b21fca3d2c8590f491e7642c879c902721ac40947b390d61eca40cc86b10311fc643587f090c321ec43c481f90f6207a408c87b10211f1643d87c48f3721ec3cd483b910e20ea3a2c8870e892076443881c902b221c40a4801910e20023e1c8870f851ed644387b4909f213c43047bf909e1efa412c86510491fe643287f88ea721943a945bb90ea16ea3c6c8730f191cc64398730901721cc40546ed91161bb2426c88f0dd920fe44486ec907b2234376483b910a1bb22ddc84d0b75146e41e851a907320ec28d48379072146a3c6c8370a351e2e41f851a83df1e2c0f747898f1207ba3c3c78d03dd1e0e3c381ee8e8b1e0c0f740118e8a00423a0c74100211cf639e80108e731ce400847358e6a0042398c7310021488e20d83ec86030d74180430386ba0c0a182c35d06090f7e1c083de87c70e041f143dd87020f72226c383089947de11191f6a3ab0d948ea413189ee04c28d2c363234945f627c917ca34f0d948d3519d813e46728dac38b236948861108502a43f1c8489151558c1a4552882c37d2209212e1ae884a8e770dfc39d46e186ca1b82874c4f121d109fe1b4827e884f13ec21344cb89ee132a1f6c38907d90b6e1b382da85bf0d9c16f44538716114a18dc36506350c561b2831486270d94189445b8716116a22ac38b08a90ee61c383b8893713e424d449989f2126224bc4f9092d0b661b382d885bb0d9c16e43bb870e0eea1dbc387076d0ece1c383b2876b0e1c1da44598716116224ac4f909290dee1b1837a89a713dc26944cf89ee133a266c4f70999134627b84d0a3630e2c8d850f589f243d2890c367224148760e8812aa437058490cc82d0ee321ac3b852179cba3d4412f8f3a8f0b1e140f7521589c64772909c1b7041948460178394a41f149c319481b9066206a3dbc86b0f6d48360c381d4a417189c1ca92098fca218a7b9c0e5238d3b1e7638f72a40f3d8479e825f1cbd481613c920381020952900c76910c547fe2ce85a30a5547f6348868b055d02ee05f80bb004147ee8a391ca872b0df41ca51f986ce19340a182dca3ef1c8428051f1864647c28fad1f508ce118c78851f59e4211bc8414f658d1e13c436d44578716115a763d1f51d8e11bc7b251f588ce118c76251f3867247c627291dca3df05e40d651ed88ce42128f5c46f08ce421a8f4c17923b610ec40e881f110e21ec3bc8817035a479e0f18480a3cb1c648f1c4e52396478610b88350f0206b28efc7192396085c41a81ab0f031f6c3c041ab835a09840d551dd844647028edc1810d12476621d84bca3af08ac0b451d58d220c5289bc097226e06aa8e9c4f9094947462df85bd0a55473e1b3814305b14736416886990d621a28e5c21709ca14026d7d1cb1b5e06940d38d9c9b5f37140d08daea39736ec6d281a31c2942e679a909908ca42e28e4c6f10df21b5a8e3c37d005e04748b2839488af183422b4f739d9e3dcc2328f6ca38b32746bb84651aa9115e07f8456a3870f5420d83ba9d1f3a3c72784651d1947063908501226243928dfc0310fd90c5e1b28316a37b07c40fd8168a37711642298149093e12628dcc1f9040e05a28dbd1ad044a07ec0ec51b581ea11628d9c4f9095146c627b84f908a50a7611b829ca35f119470f51ad844a05a28d5c32d06722dfa8d4c38b01ea115a8d3c691062d1fa639287e8a34b1c9c1bd51a38716115a8d0c54b008a159c031919f908e1d3e413874ea23b08ac0b847a1a23a1e828cec227069613cc8cc431986ca0c628cdc3650d220c628ccc18703b5465e2c5808904ad4656387861b0d69464e2a1823aa32314cc2b3518f8b96171c295439186fa0e42839c3d508420eea543ca87211e0f0c839518da1be)) (q (ReplayFast.packedGroup 6 0x28ca98dc73d101e11323c4c789019d4a76110929d01a146ee09b91bb0a094c2e985818d054d4c660218242a62f016c0b1530b8f1e4c2c15453158a4245b2989c58904ad4c46085821103594c3e10b9152a61b1a0c35b530b8c16133a984c14705b14c1e20b9305900a20ba981c29310954c061498302a5ff138c10e92f6a5fb03cc15352fb829e12623d1c8610f454be62719260a5ef140497ad22f0d694bce16887bb10994bc605680ab15ad07b612381eca4631c4c91852eb848e457c9758304a5df1914168524787d60644268476f8ede06a2401d24710054bb63428683172d1e063c081ae8eff1dfc3e452eb8f8a1e8a930c59724c1452641786e922914ba6021854d23414b9e01880a2a5cb0a4416e52e3a21220da970c56725bf44243ef52cb86ca4b2a96ed22f0a014b6e19c8b448fa71dc43e98374a5b315541dc526d8d1e49b2968c77b035d4b0628f85290c6d49fe12a82510b1649fa955c53f0475492640c882ca2b71a4412283189693207c4154b45a1ca06bc3bf87d6968302b40674b378a8618da519c5b3015a4612439c8151052141221ac873086a28ca3d0c7a10bb92c5e0c18185004128ce5198223166e2c5a519c873168a2d045a48a33044e027c59b8b1724ae4b449604f65826a058a519cb45169228cc59b8b170672495a5a4c71d24b52cde1448872965b06240ed4b239eca076430091a88f131d7c3c44aa19002248e42885dc9167061c8cd487390e64aac491887308562cb42188b230bd208845a088b3136e1c841458b16936f088428248b38b7202b4414882f229620043af92c90832033c068825f0786096c834487395422d1438e892304424924439915b16922cdc58b92d9011a22cc11289b7253e2c8c2148b2d015a4a7406748b389aa248c110924906d20234050809d1682102400488b30a092c1e37882de916708845a088b3105e20d43af87d9019e495c05280ad06422cb458384fb030e469c0ec820d21da437296ccb450e3a2a84439915b16922cdc26a89230442492496d81f124b62c5c5a088b324ae487c1908b072336093c96c52db968221cc26a92db24912cde9248b4104521c9c96e8409226a2cda96ec4d516824b6e0ed8189166d21ce5508b450e3a248c1109249168222cc91088350fb20a0458b92d110e647041b9832116922c1c0c3919b049e4b6405084092326002296cc691030e469c86c9199044a2bdc16f82a50de2195436e85a90a554b5e20792c58a8218da550cb450e3a248c1108aa110134b5428247a98b6a02ac40488010ec61ea442892c4a5ab16d40558829105e452c3af8857258b457c96280cea5a71bc437c86dca5a3135427991c106762d22967c64f0e154b362dc8416a5971a5418b86078c0e1c2a964c5b904e94b1e1149198a58b097c2ee52c3806e08ea960d19906422c1a95fc58904b14af605585b523094aee91b80cea57302ac0675249a49228ca95bc7130a01492649192b7162e0ce449182132492470295bc21316820a2c1408b4515421c7404b80ab0b6a4a6c8c280cf160e163c2cb875f169220bc348922109aa458295ac1310f1e469a959c1790d0a0c12958c58104a54abe2a08398a22313e488847f38fe620ba956c12502460082955c28515414aa6123830496830c745a0925d162d2d061458b40a54f1f3441e52479032120a913c05b01a12d065a2871d244e491c1a68b1704460c7492d9262966f2d0426b8b36a5471a3c935c18924d9491e5a48b45244e0c749358289162e088c95184d509b22d040c492632486491a951cb1704460c748e05293a47e1772935cb49168a0c744918221252649ac58b5293a44e0c741a38b07247a0a0455052878442016c940c5052432058a913ca33063a085c9138b4505160a341428b1712462a8404b8721250d489e519821725260c74913892305060a241a78aa1162e1a442da926523821f5c26a84db0f9a2d049408193165a134405a83d7082d489e519871d2526085c18e92a309aa136c5a0868f254e2c5c04b9226a54f4a4c519828106922a8458392a5812e4a6a951ca3325430c74929475d8ee21d72913c34f24be4a04913529f80b6034c94ed0f10a094a6e0558247019e457c8a58758a533080c0b45297a1da0b7a94ac0b508314a4e5198b4906ae0a24140828b12462a845a28213012e02ac2da87112523165c8c2528f89ce494a946c69b09a5494e10b80972442494c41781e90ebe033a927c5b3249d4a2e05684190786177a944c52105554a1e055925fa1ca497c06752858f1e0c6a941d2430bb94a061f2927f83261342441c77b0f091e063c08882a4fb06043448304a4f7060425f527985460b6293bc14305bd1ee63bf87b8a4eb0f942665273826e058a938c18909a149be2d98416a4db0f942685253842e494a935d15b2381491e5a4871106a2165c34d85dd09a216cc9235255a4aa105a934c3e9011549863889261244148f634288750b6a091c428914b0f8648f413a41ed8d0a1adc0f68877229609d2933c3e50bc3064c34d84d08bb7178437285daa4cb08549315261905620bc430885724c1498e38f90e4a4c31adc37485dca4bf1d843eb525d84461c84872925b8fae20c42825259a1ca09ac3ce87d4a4af1c84872525587ae103a929d221228e06ba3bec77d04c5494641887a6a49f02b420b524d8ebe0342925c179035d) (q (ReplayFast.packedGroup 6 0x364c638826123ba0a2c5db544389f213dc26c84e317e9302627c84f717f2135c6045441a2ca04628a6c0b50b724532a1fc46f08ca365ca198d72a87b1c74910943ba472177a9cbd39718d550d627c84f70bda17c4633942b81ea116a9cbcc71285214cc9cb8c5b285a31340179435072a1f7c884942b0cb600bca1a83950fce1d443b591b302a650ec63b82c3238e002c0318c1ea87714ec31a86370d9e18043018c6d18ce314c0d280e7056e047aa1cc4f909ee50c2a1bc0f3230550d6237846518ee319ca19c601236150c607a8454a85f0e2c8aa5397a85e50a429983930fbe4424a158c590cb6198c9cb8c76a85f00bc626942d8a7e4b0aa15c53318a215342b39429878a307a35cc7130d71509e540942589b229eaa11c69b03260c622fcc5f90d0a0a7aa10c4e30c3221e4a0fd1cd0cd54d469a8898ca83b1ca433d467d8e4a19f28acc0e50be60aec08e9159053d506e1c79419a5be1592a0bd34923454bce02682408b6f090412185b70c864bca9e6c06d2799505628a844ca82717dc2fd8302a8230ab42948256a2070b0c0d09102a81f1a3c265540d82a612a2a05c01504a95026256864b094d501e2a68043048150160369400a807152c1e18045074550062b883e0a7ff1a4436c53fd8a9a4c629fdd1010e694fe63b5811ca6a7195c9a94cc386ca0d8c0e88cc2968b10ac1474215842a2d129fbc2cb1a3d4fd607685fb08994fce36793f18a7618e29f7c04327db0f1403153eb90e21f641ba53e9823e1d9c3f18396808f08cc037804700214f9e1b2836306a51d1e3a387e6a7cb143c14e53e38e621d929f0c36506ce4f7e15382a927bb005c290823a90bf217c31153db82ba0f148e353d986ca0d9c9cf405d8086057402e53d786ca0d9c97e53d585d20bcc4cb53d38cc6189a9e8c465072d4f3e06d9384a79b12c41f153cba79600a40128c5ca79730d40168c1ca7930f4c1cc53c78a9615929e2c60123454f0e5a682eb174d4f068a88394a77f01ac0368ccd2756350a9dec029072a45440304d9980521f9c3ef87512212018c17591909b1736642348d8aa7771edc3c153a1a74230723fbc7f702c14ee64278626a76f00a444344c18982114a7b9c46f1ee54ed60228062a767198c21a53b18a5218ca9d7c013003a04b29d6c04502ba018a2fac0290a960f0c022837f046e15c41c987dd0fce1f7c88b878d0ea217d29d5c36506d2209e2c5808904b117d68848827074a17ec2fc85f500c615942b385b326be1c5c9d4c81b10794b8e9718566a74f15cc3c653a58fd61cd29d1c8d105d223529d0c36906c617a406d828ea73b196c256539b80ee15e41f1538f890a129a661c6d306a532ae1b28367194f03fc30682ae99472f341758b54993f0d941b4938c98f30d941b492b0989f04749008626984b327c63c8c4f1956328c102836503ee0d8c6128169194e05744d48321134d313e64f8c4f040a0d9437b81f703fe0d9c3828363271e330c0b48ca7069e2bdc0eb86d30ce9330e37f83650dee0d8c8b6834f0a86074c36b4c4f86ca0d8c6618351198632fc6278c7906ca07dc0ff8363195607540d0939119470d941b38ca2998731e41b28367273a32ac9cd8ca385860adc6618ca3273f180c154539b997e313c63c939d195606840fb81ff03aa0d8c9cd8a24a73b32fc1b281f703fe0d8c36a9392a73732fc1b281f703fe32ac19c81d50642288a65fc53f22d9327e01b8c9f255632fa64fcc9f2732330c1b3836525fa328c37f86f706c6163c9cd8cab0db20ae43558b19146a0c8c584539b993e0d941b1834e993f4e641b3836525fa328c01b86ff0dee0da41b1823b0a3e14fc1298cbf193e4e6c0e886d706a14e6e2c78cc30dfe0d9437b8cab0db20ae435582fd16114e6601b9192a72f1b4431a5395839e433a9c9c1d7069d4e465128a23064a28d29c7c36506c60d429c6c07d04a14e2e1e1854b271301141d25387877e152c8c8538586d20d8c1475383890a46a29c0c0f502594dfe4d984d913714df657689ab05ce2c2a9bdc5f30c4d4de630091b4a6ef43c44db53758e3e497e10f925ea6e7289c592833115f9181e30586068d6f1a1435b53718c82199a966c0b525994c1e11080ad260e14129b7c0430052018c8a88390a6db08749b5c1610ee220b4282536983261a6c26752f78e264bda9b3c0b7017200829b2c68506054d8e38984d90a014d8639089b6968308845a0535f826e1904240535d8b6617729adc21702f6136c9225153842e454a9a5c2eb26954d6617582d3826a190c1695357834a069c72a53558b2e1ae29a9c14f09354d4626c8992a69f1a0c918534d8c8219aa9a5c135268d4d2607e80f904194d1e38c9281843a4a029a2c21b066e1c541768370a6870d940c3820ca683061c18c4f6580b63d9299fc71d0b2e1a0c26c86b6a4d302f493452ef827a4bba99ec24724f94cee0e18058a67300e409652578446091c19086890302495c18293378f8a1f4299ad2e107254cce2c08254a29b453413a48b3869622ca998c22324ad4cbe3448181265b1f0c182527b8d1249ea951c4ed25454cae0c391a6a6530b8449853278c0618da992c17b09be458a991d247032649fc18c52eb8d124baa8a9c1790d12136c182877f035d4526388821722a6452491849239076248a990c0ad04264c7e8a9931da1e2033a519c71d0442) (ReplayFast.packedGroup 6 0x4aca1cfc4f709f60e841cf87310f1a01a41ed856d07da35a2959c53d02a613e495954458a7a054c27c83bd2567129c6bf4d978a7a054c411c4f910452cee27c84f708aa46c400e85270f5527c639c87f92809208e1e984a6904312eca2247cba8d633822fcd1cd0cd9011e2f9876b0a720df415d874b01ca18a4313821102f617e414f829d09c212f419881351042208c3db87cb0f0e4d6402392b2918b20643c14765a4361402330c53d02a61bd43818b3a8a7b51b46b4853d0ae21d946a786611b1227c46b984b108ba000c4628d970be21134006800507c61fd443248c593e235cc3308d8928da35a425887651a9e117429e800327ea33ec4628c99288e4372001c571101a203c3fc87e307c6000c4325447840e1c0c16f48c58eca353c3308d8913e235cc22e946d1ad212c429e8571005e039c43287dd2232202c9e6844d18e217c446249f18cc2362429e87651a9e13e427b838b22aa33eca1c8c99005e11ac07288650fce1dac08c811d03460aec63888c5a8c6365a330c53d0eca353c27b840718e2198427a88c5287e512464c48c589ee198427a81970eca353c2038c71005a14f427c88650fce1dac1308d3b03a2326423d81191ae6037c22a46618eca353c2038c71005a51b46b4806d0a7a14dc2b888c518361a7c4f886d31b2e51a443287dd0fc61f8488c884f224a0f8ca02859b0b663474a238d730be212e431086410cc2447aa23c7651a9e51a429e8537118a13e427b838b22aa50e4a238cfb19320aec314546988de118ca348c9893e327c429e476587fe1d946b994751b2e14f42c7946d1ad21bf437a84f71b121b5c22f84b128ef1aa45ff4765a8721d9410384f903f213dc22a91b1002e14841cc83d302d551d63b28d7f237245062a080392791440e1e683988e7f1cfc3f1453d8a7a31c42048d928a7b364ca368d69040e1c0c27b853d080a36242008d4f286635cc258883308ba326468e8cbd05be43745b182cb19f520ce04681f9040213dc08181a303ae12c42308a7a8a7b364c29e8d89285a365c64c802b28ea35cc88187670fc64414419510381ce450401584f70232440c0cb8d3b0daa13d2a3ad14109f213dc1c5915508aa33ec06f82bb081604746a787670fc644128a0c46f1067102c6a7453d9b2620cc016853c9067365c419840128d2365c6a784690a720e5c3ee880b223251b46b4806d0be212c49e683df089a15dc0759140a8e7081c27c870309f60ecc16f94718a4e0aaa8a0d46d1ad212c46cb8d4f08d2231460d86f509f21c0c8a08d7f0cea12928a0c4f7086210cc5fd89630e3a08840568413228120ce64c88330a7b353c29e9470906711b40d18833220a33ec3f3945f0ed635cc0738118a8e300ec11d53f9a7f21f9aa36d46d07ea31c2a37c4f71502136c5ff546da8d633841f9825f1b2551ae27b84fb180f02242c583ec9403180c156447b8056039c1c18465288245e223cc6d309e9104e23d8479082a104c8c348998036028a3b2cd7f09f2129c44c8d690eca0f446ae489987e2301a3b2c8c50eca35cc5008d4f28d631c427c8d7f094e0ef46038899080a364a44cc06d005a0e0c29b857107261f743f29119280a0f8c1cf843b088622643c54a0187fe301a3b2c76528d631c23b2c4f7236214a427d84f908aa007c1f68d690702149c00e87ab1aba50e464c86011b2e115c67d82bb046e037c6038a010d3e13d40cb802b00da045c3b28731008a310aa35c407180d51a6a1c8d72a88f13e427b84430be635cc8aa8cfa9403301ca3584f314023264a348d9309aa13ec1f8840707fe35a46388d4f0ae200ac0368537287e0e5c4c489e90fce1f840d08757224a166c92985b3288d51ae5008c99180e27e4a1f83ff1a9d02c605880b30e61280646284f7287235cca358a01087627e2a35cc0709e604aaa34c405180d519e0fc820128cb50b465f81d6a8c7150c8b65461860e0d42a27c4f7289d517e27c84f7285d517627c84f709f60ecc1da852528b7006c1f65459860e0d3aa2bd42d28ab4e6436b545381e604b2900d2010c51301e37a8703180e2cee33a8b3aa6a34d4426d84e71401513e4f984db1311301e6c48c07289e2f062a18bc0a8a3180c31c544f89ee4d442a1916d18e2068c9618c98980f362460384f70a8645b4638812b1932068c4c684d71311513615e82b1193250dc67d52c9997e1b72603cb3b0c5e2f069cc8a82967713e42548d7e950707e4100916d03ad27ee05a92c8918b3474462944d1b1227ec6c486fd0dea13e427b944309ae13946048a831676100c2048d4f0dba50fc0e68c98967713e46c484d709ee13945419443181207e410081d703b650e4092834d1ae62cec5e0845d08be0bbc6a78d971afe301c2a084a3073127ee27c84f709ae27eaa26c3ff1a9e2314a1f8c99287235cc2318d9709ee101c2028c711b26512427a86d313e151260e889f184c234ea462c4f913e251244628d4f07fe512627b84f917ea1bf437a81f904023624a2184db181229e4a248d69096235cc8d894390c02075ca25c4090dad51266c484f909ee2fd426d8a792886302437e86f503f208041fa83f303ae1b5c0929192918b2314a22c3f11ad1231626a84f709f22fd427d8be7118a0f6ca228bf70b6610142038d9318e245e401687e70eae50f4a23c71d0136085ca1d8500a88b13e426a8405080e)))) (q (q (ReplayFast.packedGroup 6 0x366a2dbc54d198115d600f812688ff0ef4a2e8d5f0786311a21fc0f3024d02ce03483a301650e7e076829e816701b40358cd280970f1442c400f887e003c025839f287211fc1ff80b28a2f074427b84788167012428b8d51006e464c0598d210fba43ec6608c4727fa153402184bb878a36621cfc04b2872012429784bb17ce4e646b58d0d2586198c2a28d4518720e7c1e292e08977003c1ff8261009214bc007804b08fe50e41038703006e464c25d8d2b1a6234fc68280b30be2118c33187e3109e189c15a92c319da1484079856185be0aaa25dc04b001e11fc01b9193040e1c0c0e882df0dea1c0c33a857100da0124297800f009650e426a820709f207e4095812f02a605c4079853d07a20ef421884330aea16dca0283e3097612e42fa85610c7e190432f8a7d11ea28f42e985d524420d7c8e1465f812e246c4b2892d05ca17541af82170826342a31fca79012e25822fac4f9087625b438c888909fa2a1451f88290ba60d7c321883a8b6f1ffc88c87510fba02cc6a093b5186d15d62978c171a8e356461d85f519e5158653f809712cd11fe1ff847e8a2f14cc29893991aa911fe0168025186d10fe202800e882b35dc3318d0e8747160412b40b38dea1c0c33a839301660ef48e9439f9ac2351461c8d6b0706118c435413984461c841ba913123ed02ce6a48d871ade118c1cb404b801e323402583ff191200b40248533077e0e4c3ee9119080a326ca02841500da15c41f187e70ea2445c3fd8c1309aa02cc0bd80971846011402f83a5042204dc44181aa8167322401680490a660efc1c987df22121f9c3ab87fb09f2026c06380b30ba210c42b0865b094a324a059c4fb086e32241cd804907aa13e48dc8a830951012e007804b07fe3222025c00f191a012c63d8233070201243fd8533005a04e41c987e5080a326c2b8878b0bda46c4647843f001e32340258c7b046601243fd802d0a660e5c3f283810f161a1c0598139878a308a059cc7b04661fec0168533072e1f941c0878b0fba446403683e10fbe44242b28c7b0ff6304c2e985d50fbe44243ee90fb0ace18fc41e87cd083202cc05a824080970ffc6448049184600b42998c7b046601b41c087fb1826010c1e2804b072632743ee87df286643ec88c87312212323c12183e3027203b42b385651b3215dc38b85b6809714c4021802500da0f141c987dd0fbe43ec88c9109048609041f183df0ace159432180b50b6a15dc32f92a70831003e046804903f208041cf8661192a323460981d7193a0e040368531001e32240168469072e1f743f387df21f644643a8875722121fec02583e30a2e15d42bb8c7b1846010c1e2819f0e624644031824302721974331865f109a0582025c7fb08d214c401683970fc6213c3ee91170702304c27c84f7096212d4647838b22aa31fc11b85f30eda197432f878d0aea0f6441e881b14e611fc24083bf00960e8a539c4f909f6136c53947fb8a9a31ea3b6c5f30c4e0ad4641400f993a012464985310eda323c2f8845f07a61fec645854b001d1fee27c84fb0766151c007c00f080215c464d476d89f213dc8d884550a42005c9e4453d8dea1c0c29e46618eda0e7c3fd8bf5287219846c386fd0dea13dc6b7845f0962100436b94771b051f2e3e58d8697eb19846b24be78a9a32d2541c65b270d067e016819f0196026a426c77710990e8622283a10e61231e056929c8ff70234a16840e801f12c41c093cd0ff61d0c407878b001e1132461c54d1961208625b84b5230d1f2e3318d148edb0e7c046942d081e35ec330c6f50e060f4c29ec67523a50e7e9cc839e896716042d544438e3a4a4a1edd2390bb90e7ea19808d03f2080427b8c95191a075c64784b107b60e7c53d43db991a3254a198c8f0962023427b81a7012e32141ed896309ce2ffc368840f0866150401d839887b750cc647839f88ba3224649817fa372208a0acc4b127e901ce07982ac80e31f84892821d00e2104a024cd7f0092365c6a740498cc20124a1f8158809319840398049005e05669cc8c9880e714b429b8d93040e1c0c68e807319f60b740ac82b3285a32620accd1d15de0b2c65e40738cc214f40a981f90402180c31c93f3197e1b446c48c711a76076c0d3944d1455012633094331ae614f40a9804901be039c64c8037025901266bf944525660e543ee83db1aba198427c94331ae60e0c27b84fb00922fa44638bf501620e84398815900e601d43e5415989ee13e45fa853d043a306c8dd871d08622fea024cd7f288a0e543ee83db1aba1984a198d73009205fc29e821d0cc213e40a984a91a3a50cc6b98c1b073e12c420a84ff1052310c0ac8744873f14f410e880b222e1984a198d730706306c6b4946b19c208d4058839f0896143c2f685fb074a33ec22185f7009632ba221c66109f2135426c84db17f229e431788b3055a03cc541439f8706110c1cf40498a7a34740248c9902ba310a038c71d0e26166a024c661286635cc27d84f917ce14f409b8d7f07b6357410e8c1b020601c4024804502be1db43a2817f896620846c44071820614f427d84f917ce04dc4619445072a1f7410e8661286635cc1c18c1b0e6205fc9de815f0eda1d14038806f0f971f2c6b453bd89f613e45f3853d043a511460d93bd014e46ec38e872117d60a2c5d5456d809a15441d143db87a2) (ReplayFast.packedGroup 6 0x11260a98a832365104e2098cc500e232ec369833f195901c620980711989104e20683cf0f5632c41df86210a660e543f1884f0cba32dc5798cb90be2104c8e3862702a62db2209c2c119510676183835480e310341e787ab19620efc3108533072a1f8489287e70ed61f7440591190cba32dc5798c151066232465a84b10892113428a85f707c60f7403a8409198201c408c819d08261754353859a9193103432e8cb70f5632c431083cf077e14cc1ca87dd2232202c1fa883389aa2bcc27b84fb18a220cc29d8845196a15fc1f688c5802a08ea422c4b1282a4f32419cc511982103ca35825f19411eae081817f1971197665c865d0f560f4c65847ab8cba0ef427c84f7071645546528af3081a32e42998621286646c466285ed0576482c8e3865b281919762068cb9079e197465885330c420efc32e8cb109f213dc1c59155194a1294a1991b10cb633142f682bb2415197627c84f72362115429080170731188601784148a271194687440d881a144c658846f1989144e2899433196d144e2068465196110361ff810302fe1034a198d7b08da361a206cd7b08c235ba205c02727590fe637a84f90e0646e44b643f7a866040c230817f1add0f3e1e78533196200ec2988cc50a5e33042968415081a440c2058c5107f2356c6ab9433106632da1e7ccb3082a309c59d8cb707060f3c662854307ee1884009803b0f5632c4293886b0fbe442428986368c4310541e78cc50a860fdc59d8cb70706309c0139103196221ac3f387df0ea2442465c85132366054c31b8527147d144e61383c50a22196c8c843f7967632dc2328cb90c4232c21e7cb3b196e10542338b3b196e0e1c462841515e6309c0138c1509f20e0c1fb865b0cba32e48d984a502a60ef41e78cb10a2621aa1fbc387118a184437a87030cea0fda310c03b21f90fde28883f70ace0ef48e98cb887ef13ec5f684f717fa232461385111082211c422878d0fca213c1ec886b0c4232d465884d907ee32ea5f3c34b0db52db632d91b295e7039c0728af3196e18346524af389f213dc06f80e708b632da4f4c1cd25cd231627c84f70be217cc65b91551949230e0e6812a8a2315342888c268ff7007415545138fba1f9c405876b0ea2112c226811902f6019c0318213008200fc46284828a2310542a68ca9020646e40ae854d0ff6331465c8af311860f140148c150a0e144428984f709f650cc8d98cb70cb61194073839513d227cc3ee87e70fbe02c43b5875122120464031856b02f6136c020871d20f92bce20a810302fd1fee3fd82c108292bc601783950fba05cc072829d26b2471a411c7e1224a166a3fdc54d1972153465485070ff6517c6138415020646e465b8af11046230a578c0e708ca4f6a3fdc54d0a9632a453987fb19661534283854709f213dc27d83b30f56329461383bd079e0074072815d1186471c2328455196d29ce0818414947f13e427d83b30f560ef401e806292db19d42544889a1f61d22441c03102591fbe02185670f22090232fc07d04a9145e3a887ee806b00d41cc4415882a101c28b453d8cc20e3a28bc415001e313402482070dea1c0c62c82df18a2145c33a8c770a7a198c630851718ee50e463380370cbe2d9c1658c5301e604bc21a81d1057e316a32fc46318be31ac2a290fc8a2f50e463384f909ee145c86e8c5b18a60ac41658af315e210ec577453d873631640248c510a9a08cc32f8c730a5e50e463383830dea1c0c33a8c770cc650d463591b30a7a054c1de88890ace0fdc4208c630ae21e323bac22121e5197e9cb840b18bd11fe11a852f274d105637e86f508fe197ca2a865f08fe003c20a877518da31cc354939918ed1dd6103870305be00dc37a81f923264b0c2908883006e1dd2441c37b1106366c6c786af1a7d22266398c5f183e318429793b69107222435486ad18e6220c69e488998da36343558d35110707341ab44158cbe00dc00780490dea1c0c8c98675082a363c68c86631a32081c38182df19762dcc1658cf7109b03cc41ed2892585105637a8703006e464c33a8049040e1054961852d0a42151416f877518ee317c6288c1f28521534021885918b2198c6cc8b728eeb1bf410081cd06ae0d5414492e70fda007c3b6c2ab0635105637a8703006e464c33a80490eda1dd4a1c883d109a105426b8c04909b12c4024884d07ea35aa426c66308be301241ecd0f07ea12c4686477583f21bd41bd8037232613dc6078bcb287210543ba8d2708be2ffa3bac2070e0613dc17482df16d91db60fc820109ee31dc62c81db0cc6303c26d8a9086e30bb40b0877506e1197e64a847f1936197c64e86a90dfa1bd436b80490e061db426b8c830cea198c602476d993a012437a870309ee320c33a8663181d197e0079463189911fe007942d197e3132007c00f07e611fc32f800f28d6097c63e465f88fe003c1f8865e8cc34b7c8c8465f87de0124297946b0cbe097c66e8ccf06fa50e466b845d22f21f8c3ef884f221219842f8876c8cc351ac024866123224e1c1de945d19a11db635486208cc301242a693991989197e024939928d6097c6728663199518fe30e8c028beb0094443447f8092326c23f85310be916de28f92c288ff11fc0128c4688ff01240078c9b08fe16dc1c98d510a8a4b0a2dbcc9b08fe1f7c88485b70ace348433185f5a732)) (q (ReplayFast.packedGroup 6 0x482aa40c5270a52173a3fbc1350c861fdaa3fc2ed086951f60c78254a33f1c4c08584e723611e0e8cf8782a8eb1bec38082a528ea0b72a3dc3d10935172638785c8a8f3074436b45c9842e1722a3bc1790652458a3b2c21d021e138c3b2547583f60c6aa36c21d1965507e2bd85aa8b930d0c2e451b184221404416882b0ee21dec8d881608b93139c30d941f0a0117162e485c4a8d31c3c30c866aa43348640af4f1b9e223c6c1e08dc29abf04d410e82e31abd34d62af8d34a8bb00c409454558de61c04251867a87170e2c306852a9a6b0ba469a521b843a043490d91caa89b1a240c084bca893180431b544787363182a22c18903ad510e30c86b4a87f03141065435842e23baa14c4ed09a150863218d35052617e443381e30f6a0b42a0fc82d105621a4430866b0dce4652439c87309fd50661a586d8a56712649598494a82f468c269541597ca2f6c30e8b24a81b043c0868a08a7e705e43bd88c8900702d409e8802a7c7186430d89aea7a74f4c56f93db8c3e10d29e9c61b0c322a6a9e8c3d72599200e1ce864510054f3621c9352a79304340d853bd89e249c23fbc7f70cd54ede1838252a76b1c6428253ad905a204c23953a7803e00740625147a28e13fa96ed21b09fd1ae696e86b8a72f04f4240536ba72e4dac51853978216043459a536b821e29f28f0d1e10a014d66510810d15dd21ce8a388728a2f01149c5851700c14d560858160a69f1bcc3808674a6470d2415652ff847e47da97dc1530216308a979c71309c61402401c80308314b7e21d8480a5b70bcc1738b6ea567052422c4c39803e061461c52a7826a4a0294fc13505a11cde03087358e6e1cd2925c217065a492a949c4d1099606348d1528b8666353a3b7c10b0edd4a263208482a4db1c74282526b826a058270fc71d09f91dbe108876f02c12a1e5438e1ea4cb0cfc52f52558c860bac336523d8d5e1aac816520b866a3542541c523150542a60c9818b08b13ebe0a782de9f47390c84d83c1215137867d78de1078a3e8a8fbc55125e5474e41887cd09fa141426a81e524a9366607d8d98a38f2224a0351c3a69211623c0c17b0f024c328e0cf6509a106ce08a81b1836207840d951bb82f246ce08a91e4a363079c0d6519f8f6e0b428c3c92705ca24528bcd179230e233c17288d0a30f0bac1788910a2f324c421a82e311c545ae8aa843515ea0bac4da5155a2aa0bc417289c2a2ab2dbc1718a02a2a3276c1788bcca20740bc70383c52015359603d8d64a1fb1c642fc50f389da1b5a874c193063538de8a880668ffb190c3fe8ca88f23010c68e45658a9a501c3c8856496d704dc09a8b6a9c53186ca0f85048c7f186c31f4e1f9c6e38a470f50779c5e39141df8e269ecb064c0c483549b37014424683b89b330c241564d97843a190c09a87190a0a20b43b887b710d20b440b082bb0cd5364e3a480609b1b3c546138f389b13043c4a242c7821e18741634d878e1e186c3354d838f22090a6bfc643026a461a6b9c7191ad308742824899802622626b2c1bb014508fe3ca823f0e751fce3f985049ac30c3412b4d5f82164daa6aec10f02c1356e0b081e70351353e1118d4e9ab301640934d5787860f1483b4d51a3ee44c463f4d4f8e42496c63f4d41a33e018269fc663218934ee00f80a28bf317e42824d358c8619b268ec02900c234668a888589a1747342824cfb830e0c5a679c86910a9175e42b85d699cb1f940254ce1a7c6047a66bc88900c10a7e2f980e5053d334ea0c839299a31d1ca034ccf8e8e0e4a662c0e50f553306a199416997b08748dd4cb984324a7a446c5831119222e8d8888a996f14c49e9415988ba05624b6c4d712d932d601793d099671c3ca104cb189b24d3a657c71126a932b638992fe995308647b24ca58d364c8a650c32f247913ae10b84ea982f088460b4a3f89b628fa33ec3650cf9326e01683969813510c6044c99868a4a3a647c2212381323619c9264991713b49364c8989de49aa642c37d22f121ae1be886a98ff1c841b74c7d89ee43a263dc071197931de1a88357030e0c6a025c533009531ce01b81d1025d31c602c812e98d7195c97d42d18c860b42630c501260a106262fc189099d113e349844e98b701441da4c5383f607cc0eb444f8312113c27784ce98a3160c1f64c4d89de1162623c553076d310e027820c987304b40eb4c2788d211bc79848258a9a0902406c607055913ae26d850082b312c40ac84eb104a2032611c991021e29fa60fc4e51e51306e60d8c1f161e042c4ea4c1f822a04344d44c1b930628940878a588ec316cc05687d70faa1d843e68857251603422e2c5c50a55305e055931d2441305610b872125b5304e2cb87110bb92fe605685b308312fd637986fb0dad2db63918672967708a41bd4af38b6650f2541d0eb02d128fe0bd887292db476c5a484fe9193085c0d64873842e06ba419c71926991eae2f9829c8d4f1c6410e887326bd197626d89628c67180c3194621894618da2fbd165023d145629d916b0da214a42d544498e324d6a209c751276910363ee839280e3105420683cf0f5632c41df86210a660e543ef910915e632e40388449238d01c620683cf0f5632c41df86210a660e5457987e70ed613dc28a8119032e01c420984f51975145620683cf0f5632c41df86210a660e543ef91091972) (q (ReplayFast.packedGroup 6 0xb0465b556f8ae20f8aab6c02500c112ee2a680430fba12ec87d9318a20f00ec883556b894201923c1d26d2492120a070c0e301c203943c155698c5a18bc2e2556786ce19343854f9b8c9619d26ebcf9b1f420f0c6eb5313861e4c4aab2c60705515056a0a93db163a186c5ec53db8c324f6a302c6090c0a1c2aab1c5ff0bfa1c2a0d7c213068a025c0d755618a8618e2aafc6910635557610f955b8676439297ac21f0642439268ac71309c6187c34292f509f909de05a82769a273454689820c86df1c841b755598fae20c44db55578dd619b2aaac71f06dd32a632486470a551f4e10f82e70fa632a28ffc72923fe191c3168674aaa7193493b5289826e4a2298bc219262d2db6347868b0df212745b6862f25660eac89e55518e3a26da9f5c71905de4fac419554f8e461b5a333c717136e20b4417886910ae199c37585deaa9b1b540eb4067892201441dc40658c961262000c06700020192aa5c3b3297e55262aa870a959316cc2da8ac8aa8f15141cc50bb88ba11a485d5545824a048c1b480bb041a06149565543a32e09faaa0c04f076954fe629816caa7b087c8724761843e1c7c3b090e4a3871c5c8e1553b848e0482679c55f19e554e60a18168aa6f40e482a83c51c2154d684a8461210d4ec629d93b10b5554ce3008452a1c7438c19983211601438e8718b0eaa63548c84e552faa5e2c2c19d8b24aa5f0ccc1a08ba8a9ff16cc1c354f9815a4dd2966c51d0a4a16aa679ccf30bbd1e061098345012e1e02941c57d0b551e9e38b94fe86df088ca7c412193f64b343e687a682371c7c941836e800b0484002811a88830e0c1f087ff0e860044220878aaa5b1c743898bcea77b139426b8a5c99e733cc333405d804e017294fc2eb253d4a562dc9294a6571a3c9de4faf8cae3eba8c6c34b26550e861bf83a0870b0e148c65073870a41caa86d50d24d9311e2108c46aa57166c893838ea433087490c552994b2136c5dc552789b62e8a263c087098e0652a92c4671d39548e85d84651e7154860d1811f001a026a1edc71d07b6387a91dc71d24761772a8fc5710ae63e1aa8ec5530842173a96ec21d25b90e1e1c39262aa37368c1e28e7ca48711a41cb4da99b520efc6d850ab878a0f048554387a4860e1aa8cc46908ba38d28d0c04d23413bce7778efd08c63bca80fd51908de119480f5519a01a119c8014dc1aa3236f46e084631b955466a8c846f08ca38d2a8cce2708ce3872a8bc00327e954562f886288feb1fd41f05513895a12940a2849a937f0ba44df4425884a44eaa88d0eb02e138de42c80291c6d543e84890c508c642ca731c0450086398a8b3c02f08de459a9d1c60d2745541ea838a55065a2dd2a86c71d28751fce10b87f2aa17091c414914b13f5542624f9142aa0f0ce41908a48aa0b05a40b78145094953de1758b4e8fef0bac3fb487390e653daa81d34908a921ce1798872aa03091c4fd54ffa4da157ca1d51c38abe177a383c7090e0e470a791cf2308c63c4a464c17b09b623221bac71f06e953f670f9239a472176a754c3c11d5153ee10e8442983f043460f54f9a4b6487aa3ed1d528fa469a1c3c71f0bb90e161c3838507a953de52182e7132153d650382e716e518ce29d86328eff0ca4425877f264953ce30f92f69c531c64714519989aa4662685c7191a1620caa78c1fb0406022c87542d185a2079c18154ef8c32138c97b54ed929e0d0c48a54eba2664d4aa74c04d0485539e1d3849aa9cb0ca41958a62a9c70eb424d54e196320b945ac54df8d062deaa6ec2230a09536e25483d4a9b3218435845f98e3219042fc54d1a9a227429d1c0ff08b14ca699493a3129a0bc446a53a385da0bbc4715329886a245417988cea30f4ca48c3894ca6534ca417782e912214ca69948434926324c49d182f305d6249a498c94d11c60b9c49854d78e263182a6ac61b0c3a25a219ed4d5066e0cf447454d591fa0cd449254d38762014a6adc2110216356aa68c2f1161552361958a48a6b352349ac439f8be60e7aa67c60122dd4f1e1df93c690e7260c174897e8fe705e443943c98fe60f22a66c0f5025146c608591b0a9572c4457d8b1323b62c3a97dd4ab162a2df41948a5e98474bec61140b98172014aa65c9c305d2276a651d2db194553261118217043a260a58fcb2509b22c7aa63c34317a1531682e903b078a384aa61c4db09ca2f52a60c01f055945468a88b14a97f154c1d954b18a3a52c2a5ec01b002643b402954bb856e3f0aa5ccffd1dda0aec7da52fba5f604544fb54b78c3a4f8c4fc4a53863e0cd419b8a529edf15347b754b585e60bbc4d554b385de2d7a839d0730aa60f52a58c51f0b9d2e5e0bd8179172d52be29b8d1ca95b0cd419b8a90a95752ac5188323160952ae19a831f149d429685283c1212952a6301916ea94f01ec03c820ca2531c24383948f240644a2a52c013002a0312a51c04f076d52862c28254a93f0a4c977549d810a0832a4dc46510d552661e28daca92f289430e8a58a92b198c85f4cad8d0a0cbc656549380360edaa48c4db02f641f2942d36924fe4a12549c2eb1525523e2c28252a91b042c0878a3ca26f18d48624301842e05e493691370601522e17582f316a9522601987eca90f0d5c18b51e5a436079c08691e48ecb1c4c3b25485873a14149829294a907050c88e520b85de) (ReplayFast.packedGroup 6 0x31b26c2c9b505c2276a556c2e31559360639393fe9afb2bd44e182ed16a935ee75584631d6535e612a82510b120c5a6b8d3990cf135b601783929ac714e429990309a6700b467ac5330a9a334a4eac7a313a917de017846b0bee0e4a66cd13322413336982955099872074a554cab84424ed214ec5f3056a0a72330c3c50cc2012a648c22d2a7127ce2af89f298d340cc6668e8a8d331a6418d4447808a0e0c88b8731088e4e2a3f5c0450a960e0c012852f046a01ac2b988370f161fac3a0843d271530f620d8c5a954b19bc25240898112162c12a4a538c0a1162413c4a302dd189e09a93bb253d153e3959578897353ac890444b8a3e14a431c43a1a722294ca728a46823b0474883829485fb2c641908b08823b112c64883a1011a04746c0838d03ee07fc2a78d3303aa0bf40d08cf527b232ac6c291f5058628aa17ec11d1b020e84046844b0a9e34cc63c8cd905fa12e22a7c36503ee07fc1b1834f2a9a0d4225cc44b19220e84046836503ee07fc69981d51549112e08e942d1b010e8608e8d81197e31a21acc469193504761b28367023a36141ac939f19e90d661ac811d28c636121acc35919b2097c634435986b234cc64f826118d10d661b48365104e04746c2858f071a327c1ac93e70da6103a1acc11d1b0a0da41b28827193e0d640fb81ff06c6075c369835086b3358c08e8d850dfe07fc66184d11af24de46b684b108ba545a08ec11d08c635b42378c9101ea11a46bc8359272a31a21acc11d08de32442348d7908c635b407a8c7304c234ca08ec53706fa0d941b38369187a33644138d630ae2327c634802d190a01b43ee87e70fc644643b5884f07c650146b88c91023a0aec1618cf51a660aa429493b6823b202c2b88c2504660d6411e8cf5195635b42f880e70896545425c83a10f1a189c08e864125121a942a793a8847b05cc11985f301ca1e34398823d0f5535c6612823327ae33d42f98d70987b4f8467a85f30a6e35ec1cb8029187935ee2b9853706fa309411987dd1ae31e342a68d7c9acf13e49674d53a32e441c2074d4d8c0e0aba627c5f101ce313a66ec49307752d2602c812d025e059490949f987a64aba0f2d18d062e1a5431c40d39946280a066c0cd03ca034a4f9c71d284120461af81350f0d11d62808475102220aa25fc501169212fa3d1ccdd0512236c3d18989012e0a044ce8c99182e27e461a89f2994b0f4421349f39396135426d8349194a27ca6a5c5b929ad350e34891608f471e8c66e4d298a3a149c31c4d07868249823d1cc9513f21e8c4fb872b04520dec1a389cb050232844ce4cf7a4724882666c25f1f211e8e64a89f9135e0d049f1870f04520a24145828111b627d44ce87a313960d1c66647a38b2e1a1412386b30f46457a677d06d04be3e62168c32b05a1337614589f4999b16d42cb80ab044232848c292d50a02272c046919899771cac59d4c9584520d348d24c8784a20204a4e4c6d8c9a19ea62ec5b518831c74a1d955090131c744044c3584264a92261c4c308a5306680f8ef296974e8c9a949998a6e14cc29c90cc916b401480d84651de9188e32682dc85372c5c0ea4241a7f6090214bd3fb27f90a5661293e119de353461a8d070a9a010c16582430f261eb414a829705320a6c07285f3190e4e646a94297852e341c9f08cef056a518c6a94295852e30946a6854d27c233bc68382cb186a010c12187930f5a0a54a318d53056a1eaa14bcc251a9a15349f08cef1a0e0b2c61a804304861e544cc823318ba4f2c9df88b5052a1d041c08d43048e4eac6664295984a35342a693e119de341c1658c350086090c87d88410f26213c4cc8295052e039464393991aa6198c29886231942158a45acc5d277e4f2c6128d4d0a9a4f846778d07059630d402182430f2a08cc1b286f706ce1c1445a874101ca321c9cc8d530cea198c5a54aa5856e06845114999984a1bfc1b286f706ce0da41b18d0713324f8467782cb154e0c846948aa5285a4e641a89479069d2a9661a8d07040a07dc1b38369190e05a40ae89969333341c612820506ca07dc1b3836906c62a9455882cb05ce33bc4cc93d702d1200e2dc8802853b15341658567108243ec0b9824300160a720aacd7b1a9605547f28c4082ab055420a8d7b1a9632542328d711b1d05566208d7b1a9601242998415005e0e4c3ee8cf706fa32ec0aa8d6728d60fd466e8c6d0f1308d4035873082ab32ec6bd8d4b009214cc20a802f07261f7487d8cf70a220df460c8c7b04664dbc12087311a3a05540ad80ab00da01d43c451a18b660f6a6b8d4331ae144c601d95469dd708cc8d04d7b94e605fc6bd4c9588de118c7758c949977010c65d4fe5878a0122775d4391ae13b862318c9b241254526c3c0db25cd33de07380e519ee517c6b846b98e261ae2433c5f108991ed63da8eeb08c63b823dac46f08ca3f92168c2e50526190c34282d110ce361a168c7b50f860b422ecc6b30dd217621bad55122620dd2ac1c0ab0f11207e3258494902f207c40b558186d2172c3855245842e4912abbc4ed248d06460c89576a25b0514896557f8bfe180462f557b83264a3422b957aaafb064cabdc69b062d55e6116837aaaef063401047fd85d61ff2946c19325191a4e34986970a5555d601c8398aae70a2c5dc4575802a15d2ab8c0330145178e2f1870a996f))))) (q (q (q (ReplayFast.packedGroup 6 0xccc1bd8bbe873b13dc5ff83411665000ea1c84f709f634c420183f5081234ac6978d3d08ba12c40018be917fe4fd42cb8ced17f603cc2188bd528e60e74696561b92c6138c4b952c989aa07e410081db0dfa1bd4964561985160d42b0bc13726d90f3e0218045079d4a1e3899286a2ff1c4ca6b917e8bc7179c2f156158b4216a46545613805e0e42b08c2c102ba313ab07c53908d21aa439f8864ac1b064c34d9423062e02243c7928cac1709d437492a8a63f025c98f560989e21b5ab03c68f21e50dc609b837093e70b944f9522d815648b2b02c135026e08fab01c77b035d580618e925ca29b091c8a6522985160d5a621c4ef031248a23c0c051188513862708780abff064c34d936908ae0c5aafec09724bd4ad60c992b4a453089c91455fb844a46f40ea4b2384521c9c1a6818918fa13c459155f981820082afbc33923b953be11094eeabeb1b4c30090a9234d12fe0bd8217097d48b6110922cabe73254147444d81ce1132aa4c68f0db145ce54a8b0b161a2bac4018b108ad7086402d9173238515a601c9380847f08fca7445078ad6141c2b451e78aa655228cac64109ae10ec8f38878902f205c9cb4d8f8682465200cc0191b1d1a4e00c8692832300640c8429b80320a6a58bc019162d2db600c8b6ca3ff00648ff4ca9803232a2aa2c0192a894a5e00c9296aad30064ab4551180325442a78c01929e152f600c94bc8b8b00642e2536780324d9a956c0192559463e00c918ea3a300648e851578032455a0efc01903bd44f600c913ca1db006487650eb803243aa877c01921dd008600c80208a57006429553718abe4dc2af8c32b260557be30f84e30d6921ee29b887a982b136c60a55c1805a0e42ac7c1ff2b1d54b610b95c0a8bf0cbca2f437584460dd2a6ec0bf00a534d613d8d3499bb1c84a6e46098aaa3372261c609098550a6347942886b314e41ac511d82824472a90c7212a5905fe8a0817e8177006405d4d7f86be35fa8f0c02b2a4144a610b91e090e70dac4394d358b0a44a238dc71b1a69479638c91e4a33f0d0c8cf45178786145a163c2f1058d33063008cc09b2f0bc46cb459b8a6e166a975c18125d54af638e92bcabdb0bcc1b7422f845e46923d0c5b50e3a1e848af55eb88ce12f2af4c2db05b21bc40f9837a965b08a4596556b845a4692aaed121095153fe0a2956aa93b0f4ca4e53e3aabe0d3a8edc7152ab92206101827e9077087ca7f4817902e476a23ec17906ba084c342871127c6220443b87cd03de20ec23e8bf8abcf16ccaf2c223070d578e06d80a2abc31c442cb86b2a8bf1c44a2f531b8b8e09fa088c3472845041e08381112635577e1e0853900520b2c66794e8abbb0c5c18985890cbd576e4da85971371208e33786710e1514362868822abb311ac232901cabaf19242ab5441805e039ca208394abab04e45854eeb8aa23baaae9d5d31c160f0c81f55d387820efc70b55d18a720e52ae7c24705263dfa95ec2212579573638e936cab970f0c7ff5251a4a213faae4cdfb077e3812ae3c3c1078a40429cbc645272d57162138436ab87091c1498300ab831394a3b55bf9f36129c33c55bd8df61b6a7d3c3c51f4d56ee3958729051d56e630892f6ab6f1cac1bd81f32b6b193416f55b3868e2ceaad8c64d0ce956be11695a4ab5b00a468c546d8c8651b2829d03d08c6414aad5c6f90db51ed63da8fdca8db0baca3647358e6a018a3fec7170abe1ff29cbc43b272d56a641484fc9c7b09744fd4e2b9c4238ac1df8e3cab4f042c46455a5869246929f5c22327d5568e177928a9013088440455a1866e0bbc63f559fa6821bbc59d559d8e265564aae525b84461c4c92d8372a90b16e4a42559b8de249da8f7c33123dd56661e19070ab2f0c4c18a81f10dde0deaacac33b23b95366a6c882aab274c8c8d25177844a45dc0ea55918692153a9bcc17b26f1085604b8214ab1f08043854d7b9af63a7aac6c64d05b5562e0c38312a7ff4ffcaa85589a08a0efc82e435b86be0d6c17a55878e265242ac2c2611eb555e638e80971109553625d804a9a333464031554789624e6aa74c55129d1545e42c874723ed47d68fa90931e5e119485a55158cea53ae37c86d8a9cb088406754d7910220c427e531d84424c7428041ed865e07b2a55c5b52475458e19f9162a93b13cc2075479844248eaa35c71d02f6042c9bc545f8b2e1adaa22c71909f950fe1108442a8771a1496754218b66110a9ffc82f0ebe2d029fdc261168110f626a84fe827704ec21e848081a3088406893e78ebe20bcaa853e386621ada9ebc1fb03e607629dfd0b708ca3cc29ddd029078a380a291d0af211a118c85f40198a46006411d4feb8e423faa97ac46108ba36f283ac3c320e91b7e06186de9dc314e47704febaab24bd2799cf331fd60aec86553b5844a4d0a9d5c22528894ea6338872ea73f1a3c22c5391843a088c4ed45098a120f821e4c71d0abe0f22922c4e524894de610b84db23c14b3e273821724614abe39184a70cf5021e04383eca5131c4c94452a58af615f43855289816a48e62dc8c60a427529ca1f51858c3e46128ccc5b3015a31828c2c4e30d7145869b5898f022a26d27f2c7230cf536164009294826313b40984d7d9afa361417382e316293bce30084589d571c04379867a9b1f18b4317852a9a7f34fc8604c6d8e56) (ReplayFast.packedGroup 6 0x294e0018d58911f000c909484780064a92422c00314a5210e00193b4901b000c5a447e98006321a3e5c0031a991d3600195808e17000ca8147038006203237ac0032a8919f600194a68c0b000c30246658006558a303c0032a9517de00195668a27000c6384511800619f227dc0030c0d13e6001933a89ef000c9a1441580064d221fcc00325950f3e001888e86b7000c3f442cd8006455a106c0031085016600180588417000c385420780060832100c70f288507e6112953e833b000c3c083b682ef038c0cc811e82ab02242f040af8c06444a038c5510f19012629c84fa800729cc001819d0dea1c0c024867507f21f2c21a40038092105453982010006055461581f9040e29cc0b48415040205dc105800302aa50cc03883ff1a8d01c6038841502ba0f3c01380630e9243ec9fe82cb0e9a1d9c0ce800302aa13dc0738117015e065c29784f50d9e211467f417789f20ef489884a71a9102be073838302ba01c41e78027046614440ce800300c61d243a6875121f61cc43b387bf10924ff4a0380af022e0d6c2b382cd02ee199483e420b882a29cc100800302aa0ffc61b420183f2081c0b480710a2250cc27c802f0a66080461d8c3f08ca129c25483bd0bed080601781f9040e05a428884f9079e0f1410084a90cb64644423874f0fca018c435815d0a250806105820703f208046898d6f0976526a5e0c65f0a3e45b223fc5f108fd29e629386368bef196c970839487f714cc65a419d8bee2f04693819d1a0a0b0c20a419d8bee13dc27c8a7919d250bc6878bc11a4e17c41c1800302aa01242888531033a2fa420a916d08ce31646048ccb046a30c469083fb1a1a441c2bc8d090f1a1f7464d4c318bee2f04693851109ee13e453c8ce9285e343c2f883830006055423f87dd190a30ae1ff8d0898130c1c11d8351002a0a041284be98bee13dc27c8a7919d250bc6878bc11a4e441c68484630006055436a8d21033a012428885f1070645b462c8c850fba11fc66583070476005400b9410833b2f042fb8d2714f233a40ce800302aa1b54690851f0092144427b84f9285e343c2f88383082a151468491050fba11fc6658307222a2f2e00f8256833b2f0438186f50cea01242fb84f709f229e4674942f1a1e000c0aa820b040e07e410084150a7e15146908d09033a065c0e98c5908f6054c2548d12833b14442fb84f709f229e4674942f1a1e2f0469385f1070644143ee847f033a332a5e0c5f714f221146744aa18556005c8c94a7994f20adc20a4a798bee341453c80490bee0aec693800302aa45a432d85110bee30c433091071a1129e62fb8a731905219e46882e111a917de63d841505660b04539804909f213dc2fb8d01285e441c8e28d5510ce312a2fbc41505660af42fb4867897621aa2fbc543009217dc32d88450a22441c6788661185521162a18703040e0b7c30186fd8556005c11d45f7800605548b486370c0633b227dc2bb1ee512de88c880b10890fde88287dd02e603942f98cc50a72441405987e305d64ee21cec1a30bed0e5e017811f22ca0e420bfd56f001a219a0b5c533005e0e5a059d105005e4fe2001ca732372000a007ca3d09b62d8a001c0b30e06081c16f800f000612dc1ce82e326b21052059c16b00921444059800f09f23424299817f0952129c32d83bd0a7905fe0598d0918f60124007815318620f149b7416b8166082c10381f90402352468983f7187d02ce10380b303f205fc0b584b70416080461f8c9302ba344a25bc00f0006513a0bfc17f0166081c0fc817082ff000c09540b382fe02ca007c00f08c21052007c0b32866003c6a38d0f18760fde024954d18f5003e059943307ee100c0078c6687ef0fdc059c6f50dfa135425b86d707e602ca25bc003096e2a84a3744b789ae13dc27284e3151502ce0598a79096e50e427d846d082913ee64e846b09f529e622f845d09f710046aa44b79aee11a42008d468167163c00184d50dfa1bd427b84fb154251bc36d85a7063a02cc5e08a7114f629f425a84b70b665794a948349149a0d7427d8a710b661c7427c8a79040e1c0c2ee892310a219143e18a3d25ca0c0a5e0c003154251bc2d3858f09ee13ec26d821717d250845fd40b380062a84059946e9543000c27b84e7284902ce6b584d50dfa1bd436d80b30812318c0d1800e81670c742d3858f000613dc27d8a7d14e210242008c631a8a0d6401687e70eae258c04d80b306924974a9449638b661c74550924e873b000c27b8b3309b628aa001c4d50dfa1bd40fc820109ee29cc0eb8bc1073a258c0018bc1179635ac20a82c11a19000e26a820103f229cc0eb946309aa08040fc8a7303ae34bc001496396661364a258b38800734ac26a820103f229cc0eb809f011a000c18e86fd0dea13dc27d94670dae34b42588be912c62ffc05682210e263022696c4d50dea1bf4a3386d71a5610546bb8d750d5234b459c4d2f89f213dc98a84529a5b35dc1608d0e9a57135410081f914e6075ca31839c978313545e04c0997aa2fec92f957297ab02b42d99290979729cc26a820103f20fd40eb439d89aa08040fc8a7303ae1054236846b080635521b8c21b06e1000e10084d503f2076c0ec92c91812000c1ce84e309ae1bd40fc84f716860ccc1bd8bca873b080426a81f903b607649648c0900061bd41ce84d91672)) (q (ReplayFast.packedGroup 6 0x21eab27ce6904ba39ea907c51d241d59365568206ac5758aca885611804e5842a95c53708d21aa4a95564b8b12094a7abc04500863d5ab24cdd504be3692b23d00b1cfa097c7c24eeb86fe3baab22cb8319962e826a2c0031a8a081a736cd471f36181a735cb8919962ea26cfc26104ba39b47358d9eac87410470c83c520d139b6130825d1cd9590692e8ba0ac7f58fc130825b1f1d58fe7fd825f1f0558f66d48dd704be355ab1dcdd304be381ab1ccda91aae09846ba5637828a1962b1ac4d523b90e861d08339068a0cb45c0540ba81608eaa49c25304a21494a4956338e4a1b625afcb5f13ca26f417489d0ac630ccc19f834114c54f0e325815096bf4f0c17382f316bd58be92e89dc93d319f44f44d61a5960b72556c0851ac12a4e2368e20816711bc05949979526265c1788aac932f265c4d0562d83ee08140b4562b806205ba336c7170cd95036a06897b022a2652b14d1f50f45290e17782e11485589e5308a2505ca28e2b12c5971961587e37c961ea42348443f45623995219cab10c8470b55265e1728996ab031624ac0561f8b1a4b2ab0ec0f71a2543a634d90e8ac3715342a58f48abcb1cac3c0558f8b5216849655581861e094aab9c6052345559e5d48b0b0c362e9aab2c25104a6005428f823aaac74dac8b089f49d334b0c0db8e98aa973ac43318eb2aa8b19948b7553f812e28c2a93c72b2b61546e00183b8aa07007c06254ed8a3a4b0a3fdc7fb0476004c00b9471076d1fee28e85210ff60eda9a4c22703ad1b0e3619348a25b4b2c1054ea9893e44b274cc51d033936a674c8da9078a3aa2a65c5272345529e71c9091078a4302a4dc7230bed3a6674c8ea30786369a948d291219552662358c36a8e730dc23790b8a8cb07d40fe946482030404010546f928a236c173892c8afb15f434a852aa11f359c329852a9c53190c1728e289ecf424c8028fd7211e0a747b35467922a233c1738910a61b12b47cd84a696f71adc9868b7aa227444c5e843ab8756155a8c2c21d2309513e11094ef0dce32caa25d44b128922264448062a897259c174892c85a325a448d8967125a0b4449c42d3969a2e9c16989d0a887586c26b84d912d150e610e88d4a867138c918542f80324d3aa12c12b045a144a796cf2d1c7146268c48daca8233cdc78b83c51b914fd625387231f354ee624584a49d5b11942378eaca76b181472cc4152345394e7288e5908c6394a9a4c6cd04154d0e9a1846b08da40329a1d00708de40b299dc4691ded4cbe60284e714fd4c562718a90a5cb11bc236908ca5c32d241db4dbf9b7e3c546e383c11e3d36fe97083c5077e36fa970cdbd07863c2a78ecf1d1e260f046e252d9869e0d5c3658d132abd4b2e32a86510a554b261b4824d061a43ac10352a583221342157c529055d161e2c3820aa5334cbc4145219a43235a2948c46f08da425a247c48f0955484e186834ea4230c341035201891e05428f3c6c10d96082a735c3c51cd536ce7528db3078a3ae28e2cb4d05ca2e9a6b5ce931ad63a328dcc34513bd41f683e8e128927014424951919fea417433190609f4f08940ea4fa3805a334a716c6632085389614a8c33078a34e26efd05b08d63c0a6ecd201023d355e7d18d571c4a0efc7164dd79bae377c7d38dd89bbf0efc1e08dde98e331c47fd517da98629928b4cca90ce9459604b8a54a06b05940b382069aeb574c6ba9034a2af3ac4a4c8e9ea22b546c743429d8cc614c414e407b80f6028a889cb5905d6277a87cc53f09653c8e41384a31ae10cf619e8f229a7b34f47494d599ab216aa796c15d1e5941f60ae8f0298e331c48344f738e461b626a3c6f90dde19d20e4c1c91a8e29520e4c33b067229ba0dec1c9037a081a79ac4a30cb13c9e793833b06722a02793cbbf068a2962791d4ed11dd35dea938a549aeb411c1e28e0c9adf08948884d6b878a36926accca90599355636286649a9b23c41a2895a9a9319942954d47868a2ea26a2c48d0769334e2998cd29a7b198c74b4d318e521a442d18ca9041616fc8ff4d2f962e081a06cc0f30041035606c80d5040d34b66968d2f119e04544654d2f821a043c4744d2d91b6246c08588f49a57089c0c381d69a4f44f436b4a93886a2a4c4ca4d2185d210d2651c1ff03ee075a069cca32996034a5b0cbb305ce2d82689c4fb0555343e12d8ce29a1b161c1f644c98992563a684c69309a1203e119817e8a3744cc2f0942e82ff14d42b88381096217c441c851b0ff2203c0bf4d05831e0082680cfbd01ca3bda67fc4e709b229a2678c18f0316008233bc6770c8e0aaa249c49325b133b61a48089284533a632d93db09c642fa665c32124b933160fa9298996b19342518fe4816f02f405b8436993b089c27b4c93828a089437a8168840313a41004c87817609fa638cf072092386463887510fce012c8208c8320bd31c602283c318e1320e1e9913098f714c487c4c7182ba009c0314c67895e116a631c5392421316615d8cc4989711bc3a591652ba130fe00f812c8293125c8be8149025930ee32584a10ced30de61b8c3b1e4e11a47874c3b88ba117c78c4c379e463cd2618c69106921b6a615c085040d30261148187068e07525f4c53b27e2112c2fe85ff0bc616aa3c0c64b093a19ea001c0030f012d2600191e68bc7000c2f148238006208a539c0032ac9) (q (ReplayFast.packedGroup 6 0x12ac01983f5080e518c4f0809d252e1be48e49271282a54bc85f925d2d3927865af94631f5e0d9cab880d5003e55cc8fa8bd913c20bcc5d04cd399a63a1ab7fc4312e0612b4b6a55cba012572c6fc56fdadfa3fbc12e8f84adfb5bf412e96ff1bed5c0e21884ad2dc15c0615d8fb6aa5758fca95903119ea3d4ab70c5d12dc15bfe1e28ff8adfb3e341e28dd2adf7261452a95ed14d95be6055931eacbf080cb2f56f790b230ca669cda31cfa00a472e854d1d0e334c73e47b19aaa1aec5a487b0adbb401c8148e032dba3d32b7ad10b2de71a441a7450dac8e5b8cb2796e52c7e097c28656f183ba4e6400456ef9d1a3e4c12f90408a1b143474356ed9f5e12a2b75c03728a53b6e15c82c31db55ba64ef82f117a14f5611092b916822afc9ea8ad6adcf41a48208e1910b23d82b71cf8d1f0a5b8c79d56e5a05e402c7a896e3ac7e33d2b70d0231c023d2cb6e9004adbf3fe46fb8fef1e8a5b760148cf48a1b0e4c2868cd2adb74d0c776518b8442085c46549cfa316264450389cf11c55b661968b9cadaf0d141978a50a24f449c2cd49cfa64227b24e4c9cf13be0cbc4e456d5a04638041e29004ada718142295051a0c240ec2319050ada3107c0625589ab1240eab67c5890d393c1e6ab8da904c2531276ac76d0555393e76a8e4f04be3c1aaa1d2c9069d1cb6116872d06f5327e0fb820502e10f3e018807d193e43ac1e7523386f23e7eac0820a9d6307d491943ad875a014a74fc5cd0dbe030caa144c98992081a6edd157298a376c732825b078a3e7a732ceb120ba096c7d543b39f5e0ecc62d855505bd36b66d68eb11d3e399442cc53310b15b36a038ce599ca1e52304c2db0c120b6242cc4bb10b15b162e696c4ad97192c1dc56c985b6124c16c4d339c02408c80283c51e96408c7418d3320095b1e146889908560edab62c0c304fd5b0e21583b2ad834bc498f442f87aa10bc1dd49cf86760c844e756bf84162d2432c56bd83e64692b5dd2cb05b55ae621680dd0339017e014805eac9f14cc29b902eac7f00a40178db8a8bb3be4804903100923efa769cefb1da6097c726462b8b2e281a2bad63f2c9e3a2206ad45d0aea03c407780d525cd189613091888a1718ac2858624a27f4d7489f8bf889c3165c38884e0ad6f215cb56525f8666497ab5ac25f24f95ace2a68660a5772fe405692baad6359c49f854a184f65282b57c33323b957861a095e118255ab62cb85daabc31ba4af056ab8682165caf0915d0bb55aa62da8442ad4f03ec18c56a58e5a2ceab51c76d0559376e6d68e1304b6376ab50c32906862e72545c4e509c62a2ab4fc7a50ee53c467888f2108ba3ca26efcddf207559c62949670ad3b2ea426c8ba2ad3704e45d0503988c240e2b4cc32f24615a5e8c7827e80cb1274032569588ae30dab49c30f06a15a462da85b314255a3e36286bb225958460fd96108397072c0df8206ad1b071c0dd8206ad170d9c3b69308ac3f1c04b0f4b4b969612a285cc2ad29021c0a3b6c0f70ed90eae1d5913ca11701640964c37a17230dc236908aad131c1437b8674ad0f14ec42386bb0b55343635e868f1a1a103a306c60d26a513262648844ad0b436c30194c381f603dca6182a8ac3b152c7d14d8d8e4619d2613cd8d184e5872b41c9e1163a042c53256518e4e5942b40c6390b0f520433245838b06161ab3fc139161d51fe179947eacfb0d1419c8b18984f3634613846b219159ee3919168a25b0d9c8964eaf9d5e06847945679a34647d21fbc46f07ed59de27284e314dd0d4e2f08352aceb117485a5673834640f2b11c7232c4553ee2da94faace314842d556578df21bec2ab561da13a11b484a561183e607521fbc2bb07ed57f619c95fcabdf119cb0844bf89b612faa20c46528814e7e38995ee9abb08746ae468b8d164e7a37ac2250de9584e1999656ab3f0814b0e4c4b805e312a0bbc02b02ed53762359612a6e31c5c9b85279828e49e2618c7271861531e38c91caa9830504a6e460980a21822627c3070a42147ca6082568f63168c2ce852a808f1ec4023447d815a11f2120c2330481189e2338c4e8a330d7c31341e5830e0792223c519088d03861af80e0a7f30d1cacf42158672085268ac32b1a290e4601793f907214236846909308da3c42988c179262152664e8810b14a942a6a638a60a1171184a4c908a8c1b18348549132acdf4b2c16f566d85e22ef2a59c2ef05da27da4f2c2ed13c947168e282e1296559ae17982e9138d51ce4ef8b5905c62c624ded37d05c20bb44de476d81f6081a0c7c01f031e1db28f6cff91bee0f147f74259a1de125a042c08504b142e685c947323da30da422c4151089536638994d90a0159a63258fe4a11f423c105543b866250eab11cca92c461aec1054c9d86ae32741a856518d1e082aac3c6fb0db94f8e05a95868b4b4f8c1ab459f8b3e1694b285667a6d2115c87456659692546ab31ce0b1fde057477f5661a77a54a2b2fc1fb011643b2b2ed631144a0cec51a565b865a2892b2cc45723e9595e19083391445179e2d1859d0bce32a48b486bb0bc5595618c818b1a260c52b29c69b282d2f162738a6490072ea45da8b59178a200c563565197d245a235cc2ab18ed18c633286308ca7139c35c42a181da0a821d5c6530755530e1b2820699ff33fca618a6e9517135c545487b808a) (ReplayFast.packedGroup 6 0xd4c146828504cf0d5c1338aa9067a098404b8d5707360884669833b06da29dc50f80ad24712aa6ae991dd1552025c669c22114c6283c6698a569553253c48288ef1286085c94442679b5236b46b583b3048a0cf411084ff105620bc3cd875f04ce4fec95c8aa915ae0ba455f520f86a60a3414581c922b20d5c9c951bf84424c7a8acd1dd22c93e5eb73964904be3e5c7c988591e79352e0e497049a4b17441a98449051610c41ab94b5039209848814cd3815a352a224d11519a50d4e2f4840706a60a2c9cc8449101f5bd40044449828e0d4c146803100f64b9c03c828b086246fc1ab8449206a0d9440783a12ded30868788caa901f0a5437f8d1b185e0f14692444986a6051c146803100f60a2c1ab85e50bd60a1421891bf1a76327c9ea8449239e49dc37c83190e0511261ab8aed006201eca6283a12bba0fe431d4353880e051c0b784312bde0d4c224961d051a5224145880f2dbe35d4a3196f4901f10c4b4e96c688930a340a3957100fe10ac2188033291205bc44c8d3b0ba2112467591032d8e0ed4a8f8547090a464c40744498ba25b94a8f85d12dc65b74b72814702a6518c885952b23fa40247778df91e8e40347db852f2686009c2b2824722b10d4e0a3840702de10c4af782852c5a33148de835318420a34215843100665224145889908925b7c1da9193090a30dc7934449851a55c403f828b08920d5c6ba4449851a10ac2188899011a3514b6383b5041e121490784cd186e512cb7c8bff1502112460256f9a4ba2b04b7c8a5898430d4c14684072ae201fc21584312912051c0b788990ba233ac88196c7076a547c2a38485241e203e61b8c211e8e401c8009003101e40321a9c28d028e101c0b794892ae201fc21895ef051617441a9961d851610c457653cb83925c1c7354353adba53441a98cfe9a4b587418c9506954b1c94b19820b09162a9268bc2952796332468f8d171a4a15cc3724fcf8e424de2784c435161e0ba45774edd9e120b0415a8edc9e133c241598fce833b108c0ce4ca7994e1a6c9d15713805e00a46dd5711a27a1b62b87d5132e17000c103819d017a0082b7fd0eb00a5471687591ac95db47145764c2b810230aa576c43515da0ba458550cfa19e34ee00b8d3aadfb480c90856fb8142027487556d19b6a097c6f155ef9f5e1292ae5c1652b9319f497355c781e61c0aa0ed0e901124a328dcd1b92df6260a8dcc33923714eee33185312bdd27de4fb89d505de26ba9c9ce8d1cbe3a4c42c8da490cf219ca3352e1910256d2851c3b3150d33aeae595c72b9130869dd963f0dca38241e290308dcb11a435490a283ef129c970849a828f30840fb86e50e525634ada864d028e19d4b7e8a0083ef1b940fb96fe8bcf0074062876c83ef1b942f3828b0bca3084a3191932732004c21889bd283a07dc1a883652e2107de33786d32e1a14440ff81f7272530863728c210c9a1ca4b68958c984317a42f386e5050a0a2cb8785e52e16360c31793990476004c00a80171b06436c31687290cb61744218842b1a1a26f436e941d09e613b43378823094e11642888205052a33ac24d9613076e306c2a38c970cc23082b88c6e50bca5c42a0ed41d150e5b2e32496caae171b942f3828b050a5c3c3948431085626f4b8596891cda58e2b85c6e50bce17949cc970b2e231ca42df570f8e5245b4a31851d0a3e3e6c32f84312d8626f49bed6df1ae926f69be89bd13a20b8c5a656fd861617942fb56d18cea56d40a38a0122f65ace3019560a2f716f4288418f81120d4463b86b9031e0074b68876c8bcf179c372865b2d660a1414586e50ba245ec2de96ff28c65c34699517b8dca1ca42e8970f1a665bf4106c35706a2061c39485430cde464c106801504aa45ec31c570f8e5245b4a3196fd0c255c3635f88228bcf1b9432d85d12d665c342de85e71b06518c3178d33047619bc4118015059a575c1d48d0cae1b1794372865b2d661ca421885bf2b7d5aceb5982948b7f1994ab045bd8b7a16fca174d839a8e58ca675cc251866389469c8ceb0086141c2a682cb1b055c2eb7b836503ee07fc1b183a12e13076420381d4adef0a546128d391c4a5bdab59cc25185e5acc68d5707a4ba25045cf932114a90ea61d483af094d5c1614685d119a6353c8b2d16512815c0e19d9214a457016c110922b1ad15bfe39486792dfb10c4986523da47a40cc356902aadf70cec4c956cf86225b3ab70ceff0cc23c12b6fcdd704ba355aaeec07b2bba0e82b0ec5d12969534ea69959da206098488a54d399a60984b7254d1a67652d4b72825d2dc552d67fc8fef1bee0f14b6f53d5adaa5b829b0c089081d4ceeb7e91028183053406052f1890a52fa893c221256d279697894b513ca10d2851d12710c9030606094d29b674d0c777933b1df91b962f48431095a1b92439c09710e628e44c182eb14c11b963728a8705165bfc2188af708560eca6d6cd6b1b3e36ca372c4312dfe1b941458b5f1f5e12ac1b3828d0ba236b42f585e508560ecc99480972df6428c27996f1063a4974978d4d1174d428ea0a95452186428cb0e909293c32544ace8ba08dcb10c4256828b050a278404696ff08620a34543842b07360ecc49893d50eb21d7c400882f26c226dc65586e525e210645d949e1adfe10c4146828b0bd617944f0569d8a3a45b24f0cb5f1f5e)))) (q (q (ReplayFast.packedGroup 6 0x4d3c6a386472cca063c2cf840f03a213bc0b496d32b3e1df43b4cdbf0ed230f61608bca8efb0a342e8877d18773704763850d004a010c03187511092141c541d53123d63c942318f148b3f08948b68033039a027454143f986ca021c1fc859f0bcb1674698459f87f2021c1b287290b3d0fe60a3808708920fe42de8d830cde14421fcc087028e0d9439495531876061c2f285bf07f2351c18b959f0c7646b261dc0870e52051c1b29553051a0a142f2960d09ea16fc6a3965529124d82431d25d12891da66d48d571b7e2f2c01585350c4e30ec00287670ed21f8c4318c8526f63f5261dcdc123d611bc4439070979741dc855907907864272554c28d011a226421583b526fa4f2a4f0c58906222f2c3e5477d93c22f6a133c5e904cd10be34984d284cf021c39481472aa60a2c1428449085e099c9cc80372586059c0b296890cea351c28f8521101a18ecb7e81fd063631dc1a7833d83a24722133c147010e112421784a11e460a1414582670e5246f4b16833d044a46b40eb813f09aa1794ab9877d0cea30642498ceb2d351df6b86820c867b051cb168087089210bc79187290bca0cf4675877d2e1a27a62158e6c8efb0a2c1ab842e867b051c0438f23050a0a2c133833d1a9511266b8816e885f174413394b5028e021c791828b085e4e646c1959d2a5d10be2e8826729a652d2133c267010e1ca40a3828d0ba24e6461d96890cea19e432484a302ce0594b6195c913d233acb5294b51b0654ba133c1470cbe0a2c01980870e52099c8c9867506ae101c8e44267851a52242e894d0810f021ca168448810f099c0438c95028e112409181251552335414292c3273214742908c9f18e6472488581b70dfe1a3cac091b5085e059411284312e1d10be112914302e210bc3be94f1187a58f266ac449028e099c64f8225010e2aa41a592c30a4207449cc910b0d1e46d42e882852aca345c8e4843108563a64a898d32993f099c043844915525bc413384f3010d2aa60e781cd154b518c004480f89e6075a32fd6fb2359021e552942d028e099c552880f077a08941458087036e07341a88365050a4b0c28e85210cbe546c2f585e51552129486b4aa98cb23e7cb1e465f954a021c0a382670246049414581b72586147c28e828506a20d940e6880f077a08940a2970b2dfa58f2043c14704ce2a9440783bd0cbe4b0c28e8aa9094a051c5528267101e197c961851d1552059428f8285024a048c1128cd5193e06e40c48b170182021c2074cd586ca3894ab28d9f1a1e36b264fc3bd22225c2c901937c95530ef41128c9f22e2450ca8d8f068cbf2aa41458267028e2a9431a81250246203c1de8225039e06d4142916d0a3a147c290865f1a4a57bc0b283bd0e4a4df4b859383052a38946c5825d19b6117466a4d25877a089464f94c52286546cb6f4aa98516051c1338aa5101e089467596d502ca349455481d1036e0d441b284f700064ab4041840e9553203c69291151552440a692c80f04ce051c55281230e660a148b6851f0cbe4cea552caa5101d346661b87258e4a3c2417782e116cd2a960a38267044a05bc1de962d237a331488884a4901f17a4218880f028e099c1458aed2bde435a407c1470c6a054c2189415206640348188f531c1214bc01480431a311feea708bd08efb089486b842f15d911260a38267044a05bc8de84488a1b143472947259e122d441728bbc8a1b3ab4a928ea688933314b16911108621292217d509193e0f54001842e86db02ec81a42678bd2099a1a9c1fd04125992133c28b08920ef4133836d0a1a57bc133828b06da0d4c207844908561c941de8147050a203c04491bd0ff658f2286c147101e05ba1b6c44908560ef41b682670e4a13541a98449063a3494146828b077a14346bb85e50efa36a48c3809723ba589a286c2670e4a0c74692828d0516051c0b7917125861484286834e8e4b3494133828b08920ef43928353028e0a1421585e5154a103c96980090dba203c04492770a861a3c686816f227a006c2ab8dad076a12146ed82611bc1376ea9b8e4f1bb611840d18a3d2a520ba453f4ddb9f2a097c8324aa58bca10ac142826706a634941458449077a1c940a38ddb094a3ebcb1c83bd094a1354146848b090a1444a498dad154a5abc8c38ee1812e589a552caa51b3e3782552c3bd0d3e3894a9b8aa50d7a3b8412f96429dc33e4c7708f989bb705bc9cc86d90d22592c6ed4d259a4a1124b6a82670bca33ac1a9828b077a051c21583b3050a35dc3be840f101e02248de87fb869e1fecaaf4d7786ca0d3a692c449220611241a991151553174413094b48efb4ee436145a784a602241288529003e505a286c103230e18ec8ee955f2c4e091404b877d03611126145844904ce051c2d3843115da3ebc93b86510a1a0d3c93c8aa9101e12940b74cd3a4ba35da554c4a518e605ba286c6f90b4e2cdcb19444984ce0d4c1458285067b1a7c14685d10b4e1124218833d09aa103c044850d101f4e64407433d82724592133c5e91a4a0d4c19e84310856103c554828b051a0a14044826719a60c746cf8dad1bc3096c6f04cd386ae35ac92e8cd30442025c53184e32df1334e4a784e711dd2aa61a9833d081e10c4692828b050a02241ab8a7783923e5c9c9433d886210ac19e436d9f5e0ecc2528a86867b1354692920f0516) (q (ReplayFast.packedGroup 6 0x47d45448bed14ee52cc7cb518b880a32fca1681dca2b34ac461884b29a63213c2854a89975650845dd46e18dc22a4426c8a88939f0bcca7b45178a2e273c8ac82111a625aa4b6089749a632fcca108c10834f44440d381a51c992fb64b38c011a622fb27c8ce8b1ffa096c7c8515995ca24344d08ad7043250825c9cadf172630146508c00a1073ffc97f8f46a07b45641474f0186c6349461887270e0534f651583451671291e19f9613064e291a440c88105bd303e70a903d1eba5b348314b81a942082a528c333064e0d045c046e189ce136c6074517951a23ec4048a1c830750b4200818287570aacb5382a8865714fc37e4183a31610142548281065610d4204818308ee163c84183d123d6145c1a291b50b520eaa28bcdaf2222598c69e815d2e26025c78085171e09060e0ee8c9501424f5c1148b3b2ce20764378818303122c5c22c94e286570a0429f823b22da00540ee8faf26660cac1d5c3630b42349439383aa865714fc11d80172ce216ac15586e11dba294419f832aa3ff508454c51eb936a233c4048994a36b2a8c5a388091249420e51890831411462e254840514e73ebc2148af714e610d46d98a7694e72bdc2c7853f22da0774539833f222129ce8c583332db629ca8c5cc1b14c2525c77e51598a7e43e4a0f827ea2233bb47fb81a31cf5442e077849a8c1703cc30550bba1a64032305c63b0c160a9a716ce2d207d42be36f828ea1571604a3e92b093c3278410550a986de2ef2841c5b520e2110a83cc097110b221483bc1e9263941c610e918a81f70aac15480fb2335414eb09965b15f5412e13e828e9e133c24b3f4fe98cc631ea6c1cd830869394e1b78e5315290ed637883b49fab088448a4b4b87a22d2a719c221286915f62be83188a3302ac28c46b98d7238ca7cfce091bf2118c6ff4dab9b4e36ac2318db49dbb3b74a5c4f99806e144a7cbd0271fea0b0c77a4d83828e0bcc4ca4b31944a0bcc4be4a458eda0a9a51bcd8308690d4e0fa8352902f2bec5898aeb102e2c424c0cf29217e119c8574973927e25bc499881712e513262448487099116e6036824088fb2c9c5808a9b16722cd45988a2b0b7211f229ec5330a7915561b282a68323064421745118de214442aa87da8657291419589811b2e28da1dfc3bf1bd5013e02780c49f2b38ec2318e309f275bfc0104a459326365c5224f078dd248ea75ac2b920c23cbc15b8fe894a35a84548832b14a13ab610b85049d434cbc272931485730ae416182bb1f8d0ae677182b91e050eae1d5908e9d331c5c2ee466b8e3219aa736d12b0a26540c0974e53ad522c52727c5870c6d37865878b79065229626edcd4f161d1d1e3a393fc9b5b07f40fa81d49b3f108c1ea4d8b9a9e2e8216ecc3b025a43b407982dc97134dcc5c4948d14dd2e261a183291711360ea5690a89aef5a442214d4b8e321c4c38e8c10817b02f4afc4d33908e54741054d3184425082692c6f32b79345e37895aa9a1f3a8472884611d39336e21485ce98eb0ed424b4c65838a06e41034c3f9b822a0c9fe8ec69877005461f4aa998ca118c63a4a77935e57b4587460b8c164d02539ca7d14b223d441d8a7093d3068475a43ab8df60eaa443ca4d06562a023d8c60523511df670a903d078a418a291d0bb0ef9099e13385228efb421c22f909c8ed3432484a8463216d1c2682990668d73546470e845f1c4d179659c84d91665099e2f2846904cd1796b3a90928ba3135c2718b428b7f1bc428845a3831213322cfc3f32b89144637c8701211d131e9d19423226503f607e84c688930d84ac143b58df21c04382908e86b7530c155426788be420a0dfd2ad2359063e21a89ad05e62c320a3ca95158a0bc44cd4087828e021c394859f0b7a063c8ff85a30b3a575c8b485110f61063e14580870b3e16f4394818f04ce051caa9865b02a6174422484a109460d6cb4486751a8e360c8e48a730c8e0d3c20381bf03a2065c1128cc52cca39643b48c3b2c890d6e043859f0b7a051c22484a3094219bc317939928c658b4411835b059a1a3c35e95d70856103ca2d83b4864b0c9492e459f8bd2051c043818f0b7e167c9a796192732518cafd459f831e58642cf45c1836e46f22cfc0870e52167c0c781472d12112425182852aca17940438729028e554c0c784490b3e5a24539854f0946099c32d81532a5e591473585c10d723b7430f92c3208641ac70d904b005214b444346b9a4ba2c2a2e0c087028e112425187292d1227a22dfc0870e52051c22484a30942063c13383550a9e1ae437d87090b82170c9a7948f0c0e4df4a3185be8d73021c0a3818f06aa153c394844909461284133859f2d120a14ab28aa90b7e17964f4937c8b7f0d5453b459f810e051c39485bf0a234e64b1643f9a4924e5a0c7c365010e1ca40a3955307f2063c2f292292b6650b429f8be9235a45a46a3813f0a52160435c418f87f20c740a3808708920d94aa9818f0b7a5c341a583490a221a448e4864709aa101c142877d010e1ca42de81470892128c25082672aa60a34b03842b2da639b42cf8bcb19ab36fc1608c9fa4ba45ca2cfd1590a1a167a3bec36502ce4b0c01b8c730c76147c40680f124060c6a2cfcb1d041b5abc5d0418f810e1ca41fc81470892128c250836504ce554c32d8153051a0a2c1428357041a065c11281870cea) (ReplayFast.packedGroup 6 0x4d9c632420d82de0064afd909b094200641158cc5237a4d24202842d188613cc1ff870b198a08ac21991bd1a8a128414682890506083433885872ac108361418019237a4d2426a822b2a720c741468cd50c4e1ed42cb909d041a47748b9420d841a2a0c6e08ec70c3e553484f509d9832362a84dc43304565412843c6f30df61b62833c6e70cd1006683380190239411683090451c263f1c7fa903b2bbe3d6a833c019045605bc7588f98a07319e47f286389fb710cc8984fc996920ee2747c0431bed19b68e6866c9c6f01b4ab74cd38b6a334a6ebc2bf05623f72669c2170f4d006606d801899833fdc7e48f5d20ce0a748314b6188d640e202fc05f14f33fcc7fe84631fdd2666a11888b09e9169e2a09574855f401caec8ef680330a0c00c82af09a74ccc29f88c4855f035c00c82830866334c11582af27324b22157c019050602242199131081e035c66984a114f210b41158169237a58b462d82af0a8619bc3388cc109a613d4b4285a689a7134c37d8b608b4f1b4c35e83172ac90abe219842d01ae0064144828319a612848de80892262103c53c8d47055e13d426985a708ae521a3dad25d1749189e92e8ba88bcb3f6c84f909b1ed60a7480542af9a8e08ac0b48c5b027e58b432d8153051a031c3918f730bca0c7415787b51aae2f2c6758da91b7e2664160802b0c4e375c84383f71fc5375e6eb83f7078a0efa6ebd5991c391ed63da964099ab2f2c66a8cea99a708aca82803702ca10b466980b91a0a0d94ab24d0582ca016481a8d050fd1334e1159505006e524c1b28512993f398414e8e74933326642978535213931c636b96f3001129e67d795530949179672c94812ae50ede5658b8317ae32845ed4019886600620e4c51d14f100661db828901ae07249cc828d10f614ec1158169237a58b4a8281452492330432d86710cde5a1c42396210632100400c86cf0bca151c3069645148e334c6ac8e8f1b5e5b84330967290f71b44b5841c9876e4e6406b828905060edc64f822b2a7205a4b169685028a330411591bd062605a40a28153018e10b462d91072c7a072443d8c710a5e5914b778e8f1c6e097c6ea4c9f84560a342168c9e90071a6c4014c9f869e0d5c1b286c90b0e327ca9c91bd06b6169261fc68f25250ede21983b68f6b3b1c60c8dc1150600043a4875121f6212461f8fe905961ed2306cdd71ae915fe3069120876f0edc2bf80d704564b26b448f98876f15fc06b83b69ab3497452a43b7a25608ac01b92c30a2643dc28e8705076e544a64fc34f06ca00dc4064803a6d20fc4269457f845605a40a2813f02665414b1691bd2a720a0c14480d7051a327c92492c9269e351caeb91070a7e3564294857f282e109c2d08f9710054b26115828d0b4a4b641ad842d2901327e115950505060a2406b92c9045605a40a295052c5a46f4a9c8d471ee60c647cb8a451dba10b464f52c9a37a54e42d2835706b61c8c294852122d14b1e8be969a9baf375c12d8da89dab477458a476d8eda3b52958c9992562427429a909aa56314bc298909e80bf37dc7f78ffd0a72017a7cbd6311f2d0726a8391a703913486199833f14a92dbe17082ef16dd2bd66908af480bf017c944c029278149e685584b2a49310b462d48039aea200a76aced529021552401d25d169a200c5cf8abd174629541af93e2a4730b049d943b7885a0eda914c27f2d8a52fa39fc5390e7d21ee8349047207e21ec70b4cd399a6418a907c2830111414e37c86ef2d0d291e5239052a05340a477c81a31d0d0abe18382af276d1a5e9b4919704ae1a5c2654fab84ba3eaa8e3d1c7000147ae37f86d89a27088c689518b84f24b22837d6d72db22a4282cc7130a0940f610c84489f4340fc7d0825d2135409e299838e9f2f59f4b2e470f8dce1c3a689c221287115562aa8d129ef3117482c4127836e049a784c36f12893c0604b8a909ccb1a14b4c4d8186fa0dfc83749bf937e274a69ec4612005303e00c8ca90e992fb61718b5897ab128c31a470f8e1e1ac2080cb1702012d8610585570d252cc659884348ed304b49c0910a8a47148c3b445e5880a0fcc26645d18ba217924e7c9cf16c12d7e3888bd495170d1c9634a7786c65942539c7152ab5222e1a48d80808f00bc02341078706041a11ec2bb04790b4e5af82d282ff117c0bf48878326594a42cc3632849060e204818288fb2a2ca1341838802101442c8183045a4694b38837b0dde1bc424f842907a20fcc949888b08f91a6612d8f8a88fb08b48d2967106f61bbc37882810b1e14fc87c92c30b5649dc1d581dd237a30dc34c82d1110e28ac59984db08f9221e76e833f110d21662028183093e0f441f9828f2982216453985a91a2e349493b8a770aae44f4a16823b237a005c2688455186e28ac7848725034d2a262d785b10f1929de1478d1724ee3494a60885904da50b411d8557237a005c89e84d108aa30dc3928a77251654a253bcc0f205a0b0c77b4a73a07a50b46624859a36e436437a4517ad9a3fba15cd4a113c1060e200818314e6462c29f84050b1e0a048ac842908120ae47fa8e8304b63e2215cc3bd04764b0c00b85171ece216415c84350cc6399228bc4c71e0247d4b14851705e234f48c84859a04e430c71d88591ef129ce29f823b002e004c96184050306462ca6484290b1e29cc1c285272346))) (q (ReplayFast.packedGroup 6 0xd940f881fd030e3e623c9c46b0e5300bc9f44677895e4e8a288d33726050bf652882fd065e0cec57d41af835e14440b7460ba3ba2512288c1af1ae10e7e0c3860b06250a1686e8676835f061c1b28961050a25842158019044a061cb848347051e258420884a30e5212840c3836505f6089400c826d0502173406186df213a554c81a84f72a365bec09f851d0a4e44c47d38c530a22468c1ad831d069643c426a839f035e2efc6478968873f2a0c60c850d1d8e3704aa694070f2a1e4c3a187ad176e50148408fd31e1a41ec159839e976f422484f84671e2d25862518019086e2576883808690c70ffc0434729830e0d94112801907de0fd41f881d70246049481a80bd010e10da142c123024a202a0d7c4d50032218c0d789650e5256ccaca8944835f135443181af224e20a441a87c30fb2476c1428bbb0e5632ecad9831d166a2e442778bfb109657c414891f916c90a1626a9127106a1f648ed8285063a4522142c72909aa449c41a87d923b6218c0d7895d094225845e995b3176e387c1428ac09c3f1c4c110948508562eaa5e9c28b16f1258626a9127106a1f648ed882f0ebe20a440e87c30e2608840d784a10946399414584ef177249f493d824504be091c1eb8b41263a2b045d580a521392576251801912a22f5c89388350fb2476c1458ba0850f0a448fc41af90c613542518019035e29944a88bd7012e4c842158bd2835f0a1c893882b106a1dec3ec91db035e29f41458a58835f46fc0f481ae850f128400c88f512c225941a282170e2647744a2828712125214215895c90c7135434f8f27239a0064431872b2b66498449c8e1f245e517a431d26110c5473618e833b22930d042a78b0e9e4f135400c9149063a153c79351498b2e49848a488f483ff2b84601880912d1049e0fd81ff242103c6078812686e30ccc1b84e8f9d1e3d128b9c5390c51447607393a4a1fb3aacb1150f1ae1a34a2875d1fb2a5907b62da859703d91a5e3698d8c81ab3d0c06a416d8c9605b22dfc69707d912562df8494a1c7007c00a824d190d3fb688282c11a6334c43f14c6388de318a059c2c101653d0e0b38f429fbb19346c64fc38032048c69d4f438032572a6facfed1f8637d48838fdd2a9a3d0a861d0431f4a097465f909e833b071c0ce968c852f010c1658296a12738ec84983c521853b6e10588232582077a6c1cedb29763bf24fbc3d10959051e6c1814705de0bb44d042f393ee0bcca59966c85e710d41798b0ea1ab002463290d523d51c2e38582250951438637894eaa1432bec7ea8b1312da2c426a4c1c90a86352284ed2290dbd426e24596649b1324546c488d49a4f149428f92c11a4d416ea3186d6a0835a5c1474bfda31e0a3a544c4fb040d202e05e9034889b351c36b43d981ce009c2a5911710162a243c69403089a0f64058841689c329fc60284e117f92b5e2d985b515ad3eae8d1826688ff1e3c9b4930a87070e0c23f4f7582f647622e1c5c3283d3dbe2fb93c29d5f20049274d458e2635149434e53905e07ac9264e258a6237662f980e51bb1357609a82e31ab935160f5929c8ad702ac2da856a98433084a724d4185b6180c2954b81a6262e02682d0e12041338e379958699ab43c4066416da34646a407c816c908743ac4214c4982ca0494091822519a90fae28f852d02ce05940a9838d1892048c09283eb1a823356421801b01021bd468243eba85a054c29695ad1c8e0e3462483eb04ba386a624c1530a5a56b4624816702ca0064ae48d4502a614b4624851f02ce059429f8e4704be09846a08cd5240a5932624c2952b5a312266ace1b2b5a410a421c25704aa02ec42143eb83a206dc0e68123003204940a981c32586441c28e852d0a3e148466a8087270a40d405d80bd051e52c41bc8a8b069a0ab48e78ce32a12128c8d4865904161a7426683eb255a00f46a08d4504be378e84f95ad1c8d35166da95ad1d4d35067d295ad1bc5338e0db8123024a441c00c8087270a40d466bc0bd086d335600c8087270a481481a451199aa17a436886d519ae31e466a858123ce338c36f85111a13004c11d4ce38b024ccc901801b0a22109a66bc5cd22b210b41474cd5885612ca14fc2bb053d01462468050989b13cc0ee420984123dbc8504c43a32e103a5bbc4ad28f612a2554cf612d9a4102525cfab21811ed670d9043078a41aa39bc4f300110ae615c8d788dff006414686271ca516262c482548def1bdc9ab8eae8def3c0c74881a320b5154e37590fc884b136c59941518aa61092028c05102a1189e10e8223135105560aa90e88643189c525832114ad189e196833916ed1546a1492cd1a1113ee2448e58845713ecb67820a841b0dfc02287368413152c2a88f74840b335c9fe40b98a9a090a02fcd410acd0066106939901b608141158019017207fc0ed8209041a048c09286ff06ca1bdc1b3870506d20d8c0a980c7220e4b0ca1695650cea0a5429086d908660fc4626808b004200f402f8e2521c62aa412d826119c5017e576952f00bd081605c86f70dfe083400c81d1041208141b194571939083605c820523ad02e606d8fdb041a4e6405c820d086608ac313911d228653b41dc4627841a0a2405c9483086619e49618613150e2bb205cc019041a049409180d702ca40d40c281bf0312189c961942d0a3e103c91180b88c4f) (q (ReplayFast.packedGroup 6 0x15343cb411d8cc60db202ec11d226201721b3c15d034600121b2c38100da27c21b1c9cf137e27b208ec05d07a604721afc6430cd50a561948934840b14cc99a405d80ba08141b38363010e30bc9c280190ade2bdc14a94632d110a561b283670e0a0d8c1a78af706a21a5c651405d852a30940218087270a031c1af93850032031c6128d1b0ade325c02e85490ea233e43f393d9220a36522b7c36706c64e64b448af68a933094165836702ba0acc4d2436995ee00648c34205840a31e41b48c331852096c9d04369840a31e41b48cc91a06096c5e98c5686d30a541028c79184a553469c8cdf04b62f4c637405f808600a4299854d078a017a1afc5331a3908162b78087270a031c14a8c250a924f841b48c4506be00a402183c504090da62998c2506ca0da47ac8c1d18664e3412e8c288a9314cc612854904c23d64619456f9b2234e4043938501b609846374549984a3114aa68d1e86bf30949fb8cfc860b039408b4271890a4f120f7c3c500dd02c612e82611cdd00fe29a85f3004e1cfc63191670d4a1a843ee803f0fbd01be017846f0e7d00fe6258049042205cc14f817918b217cc072823708de00bc1be80b1060a15cc3c6803f1f4215246bf403f807e01bc39840b18c860d7c09a80e5046e00bc1be87c70f921f143db886903de20fc5789255016215242e9856f04e216ea28cc04b0fce1d443ee90fb078a1534021940727fa14f49b7851900c1023e1e28cf48023023c02a8010834b27a40d281a31d2527a64f490629ffb00ac013802f1b4d3f4e11481d49f4320444389254980f103c2148c0688c32604236846121693de684692e508d642fa39fc73f2ba13dd677f825b1dad18a629a862924123212038c37f00e13d660218d1d878a34726e5d48f1b953d0e60985970e2248d279cc175233503be8c1943701de188a797c6e320cd211e295913d108e1b7278cc0db00613bf627893a29d9f05744be47698da21da2093c1fd024d38ce5e98f429c3f14cc9e344df89be3dd21e7c019079d16262c4927e99ff138c67f4d438692350a6c0c3811b01375e11194c9003238ca0fbd40903ed011e2378046820f04540834dcb86c648ca6cfc4332d71343635d8d0c9aab14ecb474d25864e49f267fc21d256d3146729934681fb03f42074c49807243da607c09724b12ede9338cfe89a70a0c2694a79888635f2525c405069e34920d3c1a722223a140d08ef6911f0ed465484aa91075084586476998f23554301827b21551c263918c0f2cf51ae6123832d22a507b638881ec8d5f16a489e908e8c2715ec2e744fb8e321c845d344dda6ee539225dc917012e289a1f6c53b0b550fae02180290a6e012c1e2854d0fba33d468e95ad0cc243ec2ea82190fee4ff21d3c3c12a2d0db679c83a71e32372c025836d1d9d0e9e6418f2e873f0fc436f436d89763bf2104c045274a4e2a0e0d0c91d76068c79c41bf83fa07d40eb41b58c0213ea0bfd6c52a8248a20a5c6fb18be31420a4cf592a9a3fca06cc14b05b102fe05f90bb205902fe05f901d08c6401a05fd0d308be400a018d2c30a3e02fca4481c117a600c49028058806302fca4492c30a3e220c0e0807d17a600c46249510817f4b0c65f910727322f4c01890cf039e06d40e681c10012052405f828b050203640b2854f27f22cec33e81bf0de24a5c01e800302fe082416881ff17260db41cf93d30c36202459a439f97960faa1b6cfa10cc6430a104d0cf03822f4c0da81cd017e03640a481650cfa06fc001803d258614849fc80730a9e073c65f9107273208249ed8bcb07d6426482186af0bc908260bf90cf039a02fc06c81c117a605240b2867d037e00f459d86ef258614847e193f900e600c40da9035017a054c140828b273232fc0e780090a5a441c8da83f5086e13441de849f28561ae4ad68dd71c3d05fe86781c117a606d40e680bf01b205240b2867d037e000c01e803116761bbc96185211f8640d405e815305020a2c9cc8cbf039e00242969107176e33ac1fa843709a2127ca1581ff0d72148cad68fff1f0a400480690072006152c11a817f201503660a490cf039a02fc14081c119762cec3788bd3006230ec84593af095212b406283a70ed102fe0a490cf036a441c5e98031010e0a3c05f8fc306d902fe9cc9107197e4b0c29090cf0292021c14782092d8a073c0e68009038206d40cb851f17a600c49c080d9003a000c05f8c87297a1bec9a7863b073e317c57b82fd07da2edc0ac40d9829200c49c09399220e32fc86780870412073c0e6800903822f4c046802101b2422c984958b014a0bf43098af71afa351c62f888f14964dd453c8b0f162613743844a799c3e29e45a882e313a929e6384861f1ef1292ea33946f0b2e187c836488fa8e64dd4a3382ed11c9184e0048bb714f2300c4b49375177d05667fb8ff31fde3ed40ac8ff0841307040da8bd3006201e481a908a82934e6465f90cf039e07340e081b5258614748838bd30062027433c86132a22514c4419381275e422c077826705e62cec14086f10412223c0a48d9f0771082610483d5150e14b43098f67208a27941408a4b2bd2265ca0d880922f13f16067875d02c13e9e9ed8a509e4f1bc437c87011db5387e7f78fc5056a410a5e9d3cf0806021a5dbd23d1ffa3fdc3548ffa8f2f1e5c9fe4a51886a2be41748b1892c3) (ReplayFast.packedGroup 6 0x24220b6c16d1582211c4848107133a168c56581632aa20f2a0b1c05b043220b441787710ebe058c314c1eb13e1168e1e4816d1582041c4ce85a3093a2b6409b862925ba1dbc50a810b15351dbe3e28c9515c118a63148a1504520f24395876f15b61364570834d06f51dbe3148a15153608a426a8107133a2b64423890904322c8c0c48ae10e260d0482c96171056040c3cd81d70516023456e859704d518a626a8107133a2b6409b88471212139c26d8ae115b61a3c9238589012e599c559832d02f21dbc54d45a3879205b4560872b020e26743fe85a3142a2a6c08596170f022b622d1c3c902da2b0465d862909aa05b456082290ffa211c4848107133a08641a68ae109b22b6c0c4843115ba165c2148ad516be258c89f808d07ae0e6c0eb85a30ad20f52314c16d1582211c48488a1063a0d3457092610c5122861e4816d19762b023fec71d0c511f161e4872b108e24241458b3b15ba0c74930462988622b720b6ce6d24b9041e3fe8847051e041c42389090ffa2b741e4816d0f8a2aac2a7822d069a0d2418e8a1515362acc04b925309b60a4c26a8adb0d1e11fc923962b1ced041e3fe8add0e3a05b43e28aab0792128456c86450c522b042a7822d069a28540838a9a8c53211c4849551106a1f641e48feb191a18a23fec7c515560a2c560836f05c22a6a0b6cae10f8a2aac1e48847121208843fe8add0b2e326450a81af15660cbc9308cb109aa2b6c4508ac10e5605b425095512842110c56c882d15aa1bac09e881907ca120421c85a282db08948c086790cf6317cabf816c9143211c7f589088ffb0a2c92d8ac08f8b554c1e44629942a06bc55945f988060f521e4cedb0792211c14743c995ba0f244ce8847121255444178857105621843bd882d0ee22b7c54d82f10bf22b843e28c9514290f2656e884712122b7c11683c92a122b64aa8882f10ae20ac43086410e2e2a6c0838a15192a2b842fcd3d32bc1041e42389092aa220bc3af882b0ef620a43e1882d103208844508c99012e0cfc57094e526b646940f481eb0152029c1a481a909022acca09810687970a2c56e43c995be3b6c56e8ec315be2b2c2af884712121c644db882f10ae20b443487f1044226044ce84ad00b60f241e5839b0bf21ff456c8c6b155517e642389090abe088438c86a70bf24dc42f882f12d5a32e431485da9303157c42389090e3226dc41788571dda0c742af884712121c644db882f10ae20a43e182212d5a5434333855315c21ba41a48c9515362acc50a82b513013bb6ab596ad15c13b6e1458adf1d872b041b782ef1535211e14188469d7b09141314aef95de270417089ae9cdf0ccc19d8b3895df0bb41738aee908f39bc92e88469cdf211c736c333153539661768a9a8c7f2cd431f8c009c9f0ca49884d938b2e48ea423c28905062b021ecc21d026e190438b926d0f064a044168829008a21a440081370c8208743c186a70e2e4d342fc9617250217c42ae802707b2364a2abd2d30aae211a6ddd12d0aa921ce43989309637068c6ec44bb8976245c5858b2129f22c6a4c0c17906051186425830302f229ea22fc46113020db422f8f208d5f042c350405d80ba1aba423c05d108d06d602e81b49b3f01747934d9580ba422a6c8c05d21f9035602e80d4833b01740ce4c2b80ba30aa6a4c05d1a9135fe02e8eda8e1701743854d6f80ba426a24ac05d09292e0602e8b808573017415c4d6780ba3f226adc05d1c9d1db602e876c9aab01747cc422b80ba08aa522c05d1489278602e89e08993017426447b180ba1ec2632c05d18c934e602e8e6c9a6701746994d2f80ba571a68fc05d2e19347602e96d2837b01740de41f780ba07da68dc05d2d7d340e02e957299fb0174b514cf980ba367a0e5c05d039533d602e962099bf01748294cc980ba3962651c05d2d19160e02e85828b0f01742c3484580ba2112318c05d0c611b0e02e86c2992f0174a8d4c7980ba5512637c05d2069316602e8d6e97d301745f4400380ba000a5a4c05d1691178e02e85e2904701744114a5380ba294a406c05d10191fa602e87e88f9701743e54c5780ba359a381c05d0e0519f602e867c8ccb0174332460780ba181a289c05d0a2513e602e84f8882b017420a42cd80ba0b3202cc05d00b1082e02e820a840f01741034c4b80ba4ed260ac17b182925464a8809714c92a2602e8a88988b0f9436f4bff815a137223ec47d09b613942738bfe98670114ad64c2f856637d2382c46b0e0918168d1805d29021812614d36f1cb9179e02e90b9003e179a612c9171642289c57e8c35152d307604b8a4897a70cfc08a86a0968b025c5354af1920e025c50849f18432489a4f4c09714c126fe4df8d8c81f703ec8ea49bf80ba18bc39180191fca128c25089bf04160b34b8686910d1a575c2a7828f02fe231412b49bf9fca128c00c9569086d26961ab81af06a1031602e93af018a422a405c05d024604940dc880a907f09ec93c47c7842249aa2a9c7a70abe154a3e2c097067e356a3cbc05d044a34ba3c9c3d725191cfe02e96808d6703941598792806b151401a46a18e7e1a843598efe8e7f1a848988efe8d4336ec3508f048e0b11a41b646b387a63c0a352d11727111a86776954d1d850fb66aa83ec8d2f34845858339144d16ee2168b44816302c47d9825b1d7915be79786b28a93)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c10c85d521f602e4a03813501561ea42238e83207a00c403a80610fcb03843984447a23201b4a02844717f11e2e1c0852f0a9a08cc3c587e50096441c80244478bda01141bf911722321cc4223938b2ade037c80d847718cd0abe15795d91a79311662284369cdb06dc0e182069cb32bdc0304e4da6d6387609586a09b97280c5f0805b12e936e66a585049a2f337c3628665133932065a483d48fdb34ec3f68c86904343ec0b993e526311a6e1aa8f650d36491c942438f8942468a030c061071e0ffc777438f871e3bec2028060871f0e3c726840700c10e3e6408db880c336e44108efb00c239341c78eef190300b477c8e1d0f8a1f9c3a887dd21f614dc6e58ec10196023c02193fd280e018c09a825f22be5a7c0b048219df20fcc7788db90b1e0184726838f1dde3bdc6408e1d1d8215de036804b0fce1d5c0cf87dd223243ec299802d0a9a010c047879127fa209433095ad0e2e032409a86430b6a248c410857707c50e3e68b913080c310242018eef1df6018477c86111d820fac6dc406188063bbc77c8e1d1df614dc6d9838f0fba1f9c87d875100c236e270ec3c51b710186b1f80609b971e447604dc38d8a082a692c49f1e6901860468ef91d82010ca0393fd00c2018c10c80ab026a3f123b7c2290edd345e1e98ef49a0b17cc15d9166988734146928984969f59641794ae18e42497a43fc2f1176521f609b92de8f0b4e5c5894655961a274c1718b4e81b319542d485a101b2052cb3d465589e603642cec14b089903663c284f301b2028404e90ed0b3a195496991c907320b6232ac0a1013a4a5a2ced58f252d03663c2887d2b1e13cc3c2859d069621f438091c90732036416c93090406314c99c8c4304fd03663c28c950b3a21f427991c90732036432b895d0caa0a3c21989e509560ee48838a8690fb1e14279887d05be07cc570487d8f0a13cc16f929710ab00dc629459d89e6167486c82de8b3b4b4c2ce8d168f0b325457b466982f2091cb0545d984220bc49aa45d7a5a21e122b7c7110bb221a42b7866910fe1bac2eb45d98e22215443e85d8995f304c1a0915d195d36b622b8faf0f1d170e2e385cb269e50bc29d85c29a4f1bbc1bc83168db7101436d4d25821a04544d54d1b9b8646bc7184d05821a043c513439f873e10da66acb250b2e2c8265accd51955207e40f860125652e0ea0a8b5b163a2e0c1498df498d7039c8444c5f844a541262ccfa51f3a119c76b4c4d8a72490a533c62f0c5a463ca4d496da74657d215bc2b714ca299c4b68a48856f562478d82b7057a3eea59bd223081d0e663018399166e18bc550864d207130e621094be966f180c59b439987322a843018d9901ba035c10382d70866053c00c92af09552f9e71092f51c390e6630186d12326005c99180af07321b2435f8543010e41048258d7e97b71c0493b4aa18c062a824fcc48b1a350e663018bdb055a005c4fc86c90c062f6c15486bf0a820e642fb863687332f9c3018bdb055a005c15485410d922b548c785c50bce0e6431b8c6d196a08c25fec99113060bbc4be4be78c062f6c156801717f92f6e5ed801717ce2ff62a0843107312f9e18385410d7e2f9c56c81df07de16325f3c603069215045fe4bdb869215043018bdb17fa180c15583070a822b641f7961e97b7180c15585410da61b2435f91d10bee349c8964bc584f2094256ac54315a92c8e5ba8d2517452b6e05584dc95ab052c99349bf88121b44367939903b9178e00c95f28b7b2a5c48b8809164116762fe853b0c6e052e317814b0d7616f42ce8ca90bc516f6391814b0d7616f4383d615041516f60a586d10c5a18bc8c795f3013e50b4626414b8c5e18b42de8701029640e22ded46302962b7436986bf069a0c74317872315b217dc3258649258607e488391930026005c9e2840f0712359c54389bd1a0a362a0fbc013003654449d7414b95ba1afc316862f1046463ca318add0d7e208c33785bd137e1b4c31695f3044e2b840fb9569228206dc113840f01ae2a240a541f795ba1afc41185bd2be6089c56d862d0da64d240c4870715aa19bc4df87232ad2464c009843303ed2b8600a8c3895bf09eca474adda8c64e646264adb83fa36b436981d695b31b2435f820a95ab58443698c52908708946158842959708948de81d695831a445f3444d8e461132559c69128312aae22a93dd08a50cf619e90e0953742347bc87051e51285612f8fcc842b57f40f48214837759dc5e28bda833b06ec0ce499d8a761b142d08b490a55260662c81250179258e66f941f10464ec2484c0f518e522862628a888ffb00b43e2c53707251d7602d89f10eba057a3c0c68529bd14a61298dcb0fd2149429481432c6d1dbe0c3834703b1188e7d3872486270c4c17e43cb992e2a1a14ac8ef052a24521e4c26d108d06d6083899d02da06d472c8ac0836b0a2c56e8107133a2a6c0da8c95142a042c09588471212086404b833f0d420d24559817903521dec4159550836b2b841458add07960f243958b3b0b2e56cc18e8229108e2424083899d0432498465884d515b606240da913324ea179a0dac16d15c20a2c56e83c907962a6c3958b3b063a211c4848107133a08642cb8cb115b6062493084d505c62aac114862318da549c10181b5284213341f28ad48b4720c482c43cb942a2b8456e88471932) (ReplayFast.packedGroup 6 0x3e32047c03f0802011c0478c67007e14fc07492c300c105b634c8ff681d3023c7c88047007e066402483f30b1e040c88281a70fce1dac3a5816d01d2038a0cccdd304b637da074c08f1f22012408181a7007e100402383f3220a1f9c3b5874b0fc6213c3ab87dd21f64d0c01680e91f063e2c7c386ad058601b48b9850b000a05dc8f0819f0a1e1c6428c80c91f424c62074c043011e3e4401f804707e644143ee9119005a0df412d87891fe2039c9cd86771fe5038e79d825b1e89023e01f84010092011c1f9853f258601846d9802b011e068c0cc80930336401c7c58e03202e40b42bc91050fba038c14890290a323d32071c53906fa01847de823d1e99023e01f853f2586018420083f30092011c2c7808f01c603a408d816d057640c47a98d23205a382408f901882db339c6f28fb91f7a3efc79f811f878a15da08dd701201903a601f85e90802012429f92c3011e08ec00b80130d961b046d9858f0b4236ec2d680e927be0ab47d7966f0a4e1f6c6298ceb149629941408cda81d30c74560834914fa046c52c40e38a7e1a7c9618db301c628ac629834b0b4259bc9ef40e380c200ac6d980e901c640248068e251f6d038e030802b1ac61ca400680e301ca34046f28f3f1f7e067c28c40e980c200ac6d987550eae1d9c3f3811f01ca34046fa83591f6d023e01f853f0bd24a0c2008049258636cc1f9858f2382023c63b828905020de467a863d01d22b2c3d184010a7e4b0c6d9831d02da17a42c781ff043a32c4b548bfa81d305b453d8a8114fa0d842da86830e22248a047c53f0476005c00985e925064b34b38941f08024b0c6d982ad05563ebc3ed8ceb011e17dc074835714ca3244a6d40e98a7e4b0c6958c0928ca4102047c6f106f20b7c629835680ef14fc66f85150da2507c4114049880a00fa023c03f080a00fc7348401011e0fcc023942d00c1011e73e8e851cfe39a474591050fba4464aa38e8100ee15e41f184af0fc6213c3f38c55222a4e8c73880470091023e2008e7d0bd2163c2028e8507e639fc9cc806108d6023c0d381dd1b4615e403b8e7d1d0e445402587dd22320f8c1f084af22fa29f42198a3311e9038629d8962811f368c9cc853b19be39f43688515283e208c88a9189185100fe047803f220e39f201fc08f1b4603840478e890a6e0df47348573046a00a41e2803f1da64e6463492170a9a010c7ac8383088e092ca038e71049217cc167878d25d21d24074903d00c500fe07083c50052023c744853706fa39a411a8575007e31a48c98017242e010c1378e7101ca111ca0382490e621032223c3c5005214dc667438399ca4ff2137c3992952436c32d82c90a9100fe04780e1078a39a47448575063a11bc63187dd007e39c41c19216807f0aec01f40e19d0e023e0478c69220e464c9cc9647002e008c03092172c9e58ec0708f8d04be40ba070c37d00860f1420690fb27fa0b2486d80e104be1e240728fc081c30f14021823306fa3e3c7bf8f590f8a03940489240811f023c8839646811f0df41c6802d011e16447038f8f205e440c11a806b01c23b4c426803704960b243ca92170e9e010c24a8063088e1d02070c5911f1e01ac11a838d220640bc703802d06fa318c3ee87e70fbe43ec3a89109242e5b3402193fd18f609bc398956d019603822c8c08f04be374c7c6804b0fba43ec125806100961f7c88487dd21f60f1429c802d06fa485c1198f5900864ff463d80cb012203243f2424b909a0b249fe9216811f14e4016837d0496097c6e98f7f046e17cc7c6804b0fba485c2a6808f0b221e32125cfc10be63e3c11a8e070a7200b41c6837d205e440c90b96cd0a9a092c9124383a1f615349fe838305921e3c74047ab82c626da396c17926011bde0b990fb05961eac00580b882831cb4116837b10d6050437b486ba01e5bec4354747806e05ba37bc7470dee45da435c747045a0dec396814087d30fa421b4141845a05c40a0828102de443c8a291710de600644358c5b077214940188037109a5444693825324d121ae758816f00322a1c01c84372a220fa61f484268e8f01d43a3816f221e4e6442690611f8e417414e8f5a907b2f945368c9917c11d1e116956b17120a043a38171045a0dec37986ef0e5a00640fd820306320224ae24747a28a08b41bd86ef0de249dc80781fb027e0c5ca388c968def0a04887854f2ad618d4a0a81230e5a006403a9061107a37d415885bc8c1b180c1cc8638892b1d1c43542b78b521b14368842907e61b7c76182b70b8a109c0fa837a856f10041f984090da226fc36785a90b4218b42fe86010c061da4a89940f23aa1254ab591a50256083c37b860d184a0adc5344ec387e642ba6e1c6bb1b853b061dc8013255529e66be828314f216cc2da88472d2247cc55f4e7798361a82700cc432d0534f625680749a2304ac60d806098cf3fbc12d8f848f533d8caa68e1a8f170afc15e836c80eb01d47004661883610da223c15301be0414096806080eb408c7a5844700ea4094330878b088e01d48128cbf1d0634442bb840520411e2e2238075204a0f14330c4012009111e80a844707e64092223d015088e44e203ac57100e9111e80a8447200a012c3ee90fb280e097c13680891f11111e1f7901480eb1e2c1c0852f0a9a010c1199107200a00a41e2804b295e1984ad6808f0fba)) (q (ReplayFast.packedGroup 6 0x18c6f883a51bd50efe3e383bf1be11f1e1e083c51fbd1f166f693ed1fc51ef62a196b30c06183431b8d9f140245ec56e87230d2225f46bf80190b8a10da2a5c46508de00bc0818df50a96548c9f68e348a9700bc1c6845708ee12145e580631c8a38bc1d2c5330a960e9488b87dd1ad90be6029816e84870acc16582430f7a0be23d4c13d08911e8627480972791152627385488f2f187c656478997520a044048ad28eaf05e492247558b661c74983474f8e563e6a3a5d16b00e904b609696788e5b41f47fa47078632595c2be46f585e601d234ec019051a276c52f810b1629069e3a392aa82b3069c0ac4673893e115a32ec65d11e91966029812e8c7f13bc933462b85d61f1a311cb351012246a2fdc99722f217e6404916a8bcb0ddc14745d781f23b722dbc53f19e9148e3158a0289bf0db40ae8e4689170a040da43eb8e0e1cb4aa686ac8797238447288d303da23321c4c1790bad094ea0681b483b3014c11281d883f307a49b241f789be1b9c43e41db8d7a13d20dbc14b0e4613cc33996152391049631a8df48247014c41340e380a62b2a05dc05303f1022e12d82610f41020e2fc843680e70914b62405381760a0402980bb192a0fac31a8123024a089400c80312586441c28e851f0a42020c0e881b7068e07dca88807304a6435c758914301163eac1c483cb1705020e05d92c30a3a441c11281412a120f540fb87da80a702ec0b2822501060dec245884d21a21fa48838019006204949558c9507d618d42ba80530a4602f615f82b51f0228547394053803200c40418125255602ec0b2822506f6122c42690d10fd215d4961851f220e32541f586350516048c21a805318de076c05e84d5086e542427785230cc6038c9ed8973168e2bcc59745238162410c3d4906a80a707f40dc818503122c5c59b80528917089405d959b06f5020e0b280bb068e020c0ccc19905bd020e09292ab01760d1c97e801902460494112880d017a05943f481b7039a074464a83eb0c6a0a2c0a98437077a542496191070a3a14b428f85212962468c32c837904161a742668083255a00f401f848b0b6e17949ed85230cc630444bc880915d117960ff85970c7d16de2f295ad1c86374414e8df28917378c24595ad2da1122e356825f1f49118e2fd87ea87d702ec1458123024a089400c854f1ae2128c24540bb8176118c1f58d708917335c40644638032257414743eb824604940b284a309421bd40bf85b710850f369ed84e319661b9ca6c41c981623a5a0b8ca510ff60b841778b72817705c423181c9024a089495583cd0c462574091812500320a3c88380bb0dea0f540fd8c6e879b18d40a995091f5e50548988aed20264ac48068c331c1105c623181c90c6a0494081822502e20514a8491430916505416f92ab15da44c48198e0920623d4c1f5900c82e30f34311817102ca01d20b8c22507a205c21e6c62307a2188c86b8725079a021c311822503ee41cc0b88eb121ae118c0e486350246054c3978c4b2b3e099c9ca81d1080a35ec958950f1ece3e54ad680432b09188e23184a521ae1d2a231c1c90c6a08941de874f226225743978755094a435c0fb8eb102e2424c03a8c471896188c15a87252b3e3f5c2318fe08eab00641de874f006225748988125255608948a18019086e202c3a9c41b081d1d3e1de8123024a0064898895d150e10dc0b284a5017a03043cb474b95da01d20e4c1c9024a4aac8e7927715aa0cf20e4c123024a00643a581c9094a25743a78981086d1d3e2528b17018210da0e4c74b044a07dc0b8914300ea2bb43929131150e0ee403384f30392099a3a5c74b02ca0894091812500322574955828f273202ec40690d48e970894a8481f7220e4b0c28e83848deb530437a47399a7e01d2396ce611cce39241fb8e5a8e0f369c6da8da11b3a198c68246f781ca0b2c41046c1825634b435086c106660ce447446c1922a0cfc47746ad9d4e327c751469986521cb21d6c2b50ded05360a683ac8d1b040c7bc4071846601c22bcc6f90af103e63c58d8280cf03e403342c3802a0b0a040c081178915062a09448824f07c4093437f8b0e14aa14bc233052d01762d0805c84130dfc10446779ede082a334c193100516462378fec8af31bc46b744c98992312a2bbcc37108d15ce41e895888bb15cc7988f1508ba3c922b9d53508d64efa033c4912996019a2a4d1bf261e07a4b01882a8a2b025c92792371681095e13d82570d1a082a24ac713136d0f8e1a2821709ce165c6c986e9259d0e0e19c925c86b30cfc92942b997020ae2167c4ad045a5412161c01f00fa321a14dd47f140e0bbc4dc426f8a9e10d2125c09d044a5442124cb5b17420b8458e423d87362fe44f7419fa2a251fc4da82ef140506668e7865100e505b60b68b55162a0b945e6416d96de2bd208fc99105da2982083c66527e103a6a528d3881c7041c48d8c5d1669026e3918706811f14742938649207101be00c812b044e365200dc015003630ec14d406ba2961f0c33440498c9a4a5a023c5f300dd00fe01f85e9011e21ec047939900c200fc2f48cdf0802012402383f30b1e06640b681a718ce11ac0718f83046a01ac747809b01ce03947f98fb50c020eac7d7851a81370df401587390e7a1cc43a987670fba026c08c805b2b81038e0cc825b1f0e038c12d8cc7023e) (q (ReplayFast.packedGroup 6 0x3f6c14686350a761b4435d86c5258208bc0ef89e5050634cc543480b8506202a5b9c019299210b45b983e328422ed25b9d42114ad2dbe1e8848d094d211e14681f92956211a5b2c019051a0d8c5d88bb30aa62e7a55fd25d13bd15fe1d9814f0afe081a53cc019051253241468a7891435aa4a108abe88b3228422c4607950e46043034b5b847e09da59bd20f007d2cd601f830d232d162e207858b24452cc602984ac92e7016c4b941298252533488584a8962f014c06c448b8512122a57ac961062d0736171961681ab073406a485f8e663f0c46143ad8be60eb442f4adda49e4c149104a9385de27b2540c28d2a4121fe43f818e94fb1994ab04a6589c6187c9d68cfe8b730e042dc4a518da22fa2397ca6d07062e9a2f5c5eb0e5d17ee52891070bf52946116816f00a628ce7588d548bf717ec1448031006e50b49c090512a1e09846bd45fb80ea47d433c828b051205bc14085fb1b5a57a24fac66909e90f9e1f3842693c309ec4f0458b8b164c6a4c0c981144a25f41738a20930325944c182e112fd259617682e31471047e5988bfd05e2047a459c1c31b2921ee3479576908704ac39647cd93be0f8c4c147c580a616923dec6c70c6901fe03f9570855f0abc03045df8b661c5c2ef47a99cda435235bc14310d51676ab48ad88a971354933448b8d6e152c2ce907103f21c744db92d509151d762148b268e2b0b8c030454b8d6e23d438a854b12d11c5638a83490d6e23d42ce812b1a5a246c19f86a08e2b1adc2ce893911ea1cac0958d2d12360ca435087150c9a56c41cc82da8e2b246c1b589d5125a0b8c3e346b78d6e07e439582812b6632540da8939194225a235bc1f90d370a04310465f994206d22cec59d192a014c0d7854f063a08b40fc865f172a24e42cb822124c2136426a8b8f2756062404696fb16be4af410387a91715197e2ce8c95050207e40da8ca103fd16762ce828111ea188e0fc8621901206d22cec54b0a9e0c740fc8281036a1674ac8955303f2188c40489392b8624b22ced553032e153c18e896924a6135434d847c8a970f8c0fc4449825616720fcc1f917761c840888a7d06721f344b295592a7907e614086211806197c4fa854b03f2044453e87cd12ca084c0da8449015657945eb875d026a3ebc5b244498cbe27d45fb8137022229f43e68965012e084c0da844902f205ec5c88bfb19da0d24abd454b8c42300c0888a7d0d6e152c4fa46b782224daa0fcc1f90c43044453e87cd0a9225920fccc031802044459a862103f2197e088854b14f9188660095a3177507e64fa812b2ac61ef2088c1f913ea1f344b281111776087c35b8843180507e659a87cd02222eec4b286b718061c54aac934482231adc60187130f9a2594110862118022cd408889f50cbe06bc26a955309de2e442808b6517f620a43e195f0822318846008b350e561adc601871302222f5c3e689651ad2016c6a28829105e25cc15987c30ebe0af4ad989f103f22e42310c6b718061c4c0888bd70f9a25944db882b105e21843af87c50c4227d23e2c6b71806197c26a84ef17f61a0c6c78b348d6f026c35b8c9517751ade600836f05de2cd2088c11113ea1adc4c08c028d6f1f344b2811113ea088432f84d500a61c4c2808829105620bc3e188610ebe22cc5dd84ef0f8a2fec6048b91065e1adc93e825f168221ea459c7cd12ca04444fa82211087197c26a87130a0220d43ec8a728223210c2148beb0f9a259410c8281036a28cc6008d73105220bc8a5875f13f654045a0824504b6097c5c888b30222300c6588bfa946706d43e695f30e56300cad990592a162e42421cbbb02a6210c1b74a1580a645da3e2c98118061c4c32f84d50f9a259404696fb037a029498e465f80a6197c56547a9818606d22a5c22d0f9a259410980972b4a2e440bc854b1802554c5b282810f8a06d43d48bf68a971f344b2854b1841260627989809323040ca9c498180a646dc18e834d24ba2eea4b9c2211ad2394c90c4963a4a227ea491c12b2ac601823e6c2891776211c00c892312c61f3406c919d2546487c5c8914d17d51f364b18923108e00644fa8bbb0436300c53987cf22961f345c89501085a2faa3e6c7d70f9a13bc42392670bc24f445f5496397760e0c53e492397762fec4918a7d0672136c8ee492397f62eec4918b91233a300c59a84d92d5d248e92b884690f710a45f5486b80a646b2421c9f505da2cd241ed133186d209633286389043310ca0a836c8ad315a40298c4890170dbc55e446d984e2f2c6df846f08da41d45e58a931b7d200e2a682048ff7209473047eb948e1a447cb46af85022a5a2cec3430d5d026e0a58d470b3a4d3c04d47e980a657ea2cec4f30b391f9639195148f8f04ac69680608f8b1284b3447bd85e20182310c9f10a9702ac24543a5820602340ee41c980a63aa2005c00b0391045e1788074801702c46774005805e1dac08b80df00160014232846f060a1d441c683a50a96424c0318e3a8a9718840318def1c62150c2a546218a8618841e28def0a9638c2310c5431fce42c42a5d6b30c064f14b348636874b1d443b58005005e0c1408b800b0a96037c2328543074a0ef403187bd2d66180c306862115ba25f23decded0c024f1424e8636874b1d443b58005005e0c1408b800b0a96037c23287bd0f8a4f141388477077e) (ReplayFast.packedGroup 6 0x31c92e831d148e1fac06d87230fca18b441184a70afe1db407d858528f9036e19c811e818f0a0c06d806f03be3f6c063840f011249740778019013e036421684330512077c7ed831d148e1a5c0049175214603ea063c0ef0032027c06c842d086601bc1448fdb09aa47741998697018e51fc39196690c0d031eafb897c813f0dbc037c0ef05123f6c00c828d018e26a44ed871d086610b44e889d30b6601bc4ea809f2992260c60d833f09ca078c894409f8032077c7ed80d909e6027c2079349166a0772063c28900320a3410e80c7162a1c740b08a25161e04ac60d8d6910561dec272828d05122c5438e8fdb086610b45858b0d0b6650840d581e39b7e07a4a23416181de036c00c80d903be3f6c279919d09ee103a063c0ef018e13cc0ef80c701de095c391814b1566035c06d801901b2089c169821d05123f6caa780090cfe1a3c18e82e724da20b441487710f8605849a48577186e05d49548b7882c3040c3d4813302c1031e12b80ef0e46077c14480c709aa31c4316862f03c6193400c812b18360cf456c918f07320d3c18e82d3043a49b4415877b0792569c2728bb921d221ec5c043c989aa29649de887b0b1243a219ec6dd0fd61a82063c2d304ae078c10e80ef0512077c28188292296031c18e87eb067e3dcca4d956914ce295c4508e3d141d031e12b80ef067a13b4063433d83c6095c32680ef05120064063812b1b1a11e473b40c78cb60a247ed8019018e04ac60d8f311e26371402f8ec885a70874144828d05a62f1c19e926514be569c26d9146867b03bc12b87230512077c00c828d01b2052c06b8ab316fa0c9c19e84d503f2043c96e81330f52072c350433d83be03bc12b814b01ae006406c8227051a0b4c7ed82e7017e07e2173c14b17ea1c8c42242d381de095c39181df0d1e0b4c0a5960885a70a3412b80ef03f2043c0f1868f29360a247ed801924ca297c0958e4d09ca0d3c0c98433085a13b40988ba5183e4bc478e425783c603bc1448019051a095c0cf8bcd1ae620b440c82d3178e0b9c9328a5f23ca07e2173c289051a089c63e818901ae10e4103935f029e2f0a169c289051a095c5e68d731052452c0778289051a2f3438c82d3085a0a241468bb1233a2df4a80828315850b4e144828d24ca297c34e937884af095c0f182c9051200640638433085a2e9c4f288b9116e2e7c405821d284249b44148801229620b43d989fb04ba09dc94a82c707b208fa12bc42d077a078c7ed8019076612b454341e3843a03bc14481df1fb6006414681e3138a095c38e926d105a1edc219842d16ca16cca10950d0b2a0b9c6cb8d5f254e2e9c53082d319d6467404f96470506524a173cb570aa62d32169c019018e0f147ac82d284af2f346cb8b5483c703bc144801904ae01d406c82e312ca078c0958b5109da307a12bc0ef05123f6c00c828d04ae036417189651afa078c0958c1b16a20cfc38e84e5225205d4219813109da129c4de84851e39095e07787230512077c7ed80191a22089c0a58ab301b6035c01f8adf0992095c60c83c92ac9095e0a5872315662b7c02c87a918764ebc19e867704ae4afa0f1c28900320a3406c82e312ca35f45a9833f28d503be0f180ef05ce10b4144828d2a42189c1448019051a10cc04f86ff1afa2e949c88bb105062b0ca428faf17851bfe14481df1fb600642cb86ff13a616cc60991d310b51bfe10e828905062282313c28903be3f6c00c828d1632277c219842d013e0b8ca908ba9176a0a0c5ac8d69158e0ecc414914b13f60914b1e42e781de078c7ed828d0c4e0b9c176821b0dfe2d1c57c8433085a027c1d98b25165e508492e82611b511bfe313821b14e61f5c4188289150235a2313c019051a10b431389b92bb626d44d6833b2bcd189e199925c81df03bc1448f9724b903be1448f9706ae006414680ef1c9a276a077c62705123e5c1ab81e300320f8c3e68b1905c60bc40858b5917a203bc350462785120a3444141e385120a3431381e30dfe13543c088471107297c531859716e5211e144828d2a423e5c00c884713b6467c5e74847a3621f323c0c6ff09aa0a240f18f971aa1078e0f186ff9fb6077c06d8b37081d13de8cb803e83c71bfc06e80d70c4e0a2400c828d09aa13bc4418c9d09ee319435095211aa2211c0f185011056218453c878116f64e7c2cb81f894f32afc0878bbe9107135437f86270266211e216828900320a34a908d51108e2afc5df810f1105211e1448019051a211c4ed89d30b2e4682423c28d043a1d940fc8597108d01be06b803700dd220e9b68abe8dff037406b80db0c4e0a2400c828d063a0bf490684f7020604cc199834113be57345e7462788660a343138cd505123f6c06d803f01ae445467582610dfe07ec64e91ec8dff33e428e85250506502a313c42d05120064313828d06de220c58a44d3849a2e02117ce271c4648e46de41df89a610cc2c78019051a077c14480db01ae0374117842d080a2fa4b3886791a8e129c2bf835b18ee0a0c29f92c303ba175c53c86fe845f16842d4842d03be1c8c06e80d701b6134c219858f003236448b484a7137e15fc53c803e83bf0a2414181df0866006425680750b1e0a340cf82f3028e08bcb54821d0446277c4ee840519d108be0ef8433003212b403a8fdb01b210140958a9a83bf10cc00c84ad00ea)))) (q (q (ReplayFast.packedGroup 6 0x1bc21b447b80623694208841b08f50136002854d006236940168533071a38346ba8393040a1f7433190fb1c360134a748de705922a8225dc0051b9e15341c682450062369401685330b1e09943cd885309ee12ec7068d75072608143ee8e99222e16cc2b644bb9bee00140188da5005a0e340438e13080a385429f84b30d3e0f4425d44f7871a021c2028e150a7e12cc34f80051b9e15346fb80311b4a00b47d183bd1aea12ee25d84e91c36313423486631a6113a666f8769133912ee29f8df725564b0c00986a1188e0b0468b8e1a896b165c05c449788de386a018c4b5000a37dc03780310d4200cc20384031c2a382c24b91931c35125e3318496896b32fc70c44978d52164223dd4051c1d02e64ae8018809b0b2c02680b888f30df48f487fc888b384c1c694c502a614bcad680431eb50efe1df8fd91fa20f0c6f44413813a08c433e43659b62098472140eb86c2452c40a8277047e53a4b02935f0f2a1d140758740864b31446b940db8256036a144c4e5036908d627181b4836708d41324019864a0d9400c8957088a07e42a784b5063a29ac272828917c6449c415877b16422d140d9428983f20d9425a8a6b09ca111424b8bdd0032255c1449591170e554c5a28b2116ba492c3dc949e86cb0a244f183251246111439581f9192a56cc59084bb17c50c96209828983f20c9423c8a6b08f60c9423c8a6b13c60a245f18365170e2c840bc81f909ca43ac72783290dc61de414087c325522b3a1b2ca6b13c60d24590833f1c990a264f181f908f233fc415877b164229ac4f181f906860d941448b4512ad11e64f1844503f203645f184790e5656cc59084bb8f2e2e1a23cc9e3174a0bb45904325888a11e419284b583f2111400c809b17c6138c0d78b870d0a255c110854f063a53cc590447988f22c840fc8a6b022a11142a7831d03f229ac272801912ae08841408b45159e06c405587790ef601ac4158b8725e656445f144978942451223cc445064b0c945d2444583f211e4535844508f747cc5d2444588f62f8424b844513c5125e590801912ae07e45f0847914d6531c415877b09ca0454a968b872b5e2f8c1a18b45036111ee23c8a6b17c207e423d8be3298e01d441584ad0ef655ac1a48b212a5a2e1a23dcbe108f229ac2e48b2088f3095c5f089e31a7a11161788b2088270dbc5d24367a31a0d2c56a800886cb13a49e442998bd2167a0d2cb6916720b94602419ba7ea12b208cc379261903b699395b521b501c657789d516a20b8c5874069a7ea19e2017d463269d003602991b6800b3fe482e80ed207e001403886a1005e0034749806920c611ac43287e70ed604641b38e16823301a4831800501da40fc03886a1005e11ac43287e70ed614dc00681a50d663f2c0ee8e93058241ac2a1860306ca11ec08c905501be09c49e2863729fe2622034c00d1d26001403886a101da40fc01783f1209a01b42b8829910ca1f743f387e122321dac892956f095e01a41b281190166065c0cd906b09ea150c0ed86c70d3e35fc2cd85ad2a190d9603886a102ba385a034c0e701ca01a482a4299801a3a4c1f8904d00da01c435080ed207e00bc1be846520aa3d7c6d68e1704663f2c0ae80430566039439e87670f5a1efc14c400d81da40fc046800d28c641aa002d05d20d217a403886a101da40fc017806f080a0fcc2049063209a3a4c0d281dd08d60d9420984370822385c6ba815d088a1dac00281190582037c073906b04e24152222c06d0fce1ffc2848c9a882729ac47885db10b620c4aa84365880a01c4350906301da40fc01783bd07a2537470b90470fce0574209407180e203b6641905c80e350b48348479209a385c7af8043046601bc0188e93004a021c82e807107a210dc208842306ca103c0518fcb01da41542429431094e13146374071a07e14dc2b8806d0702385c0218233004a411c6ba87fd0fba445c88c873100e21cecab784450bda11dc8d4905488f3385ca1690691ebe01bc0188e9307ae0fbc81f80870a6e417423c87fd0fba445c24b9047074e15b412f8120892f0f44330447987de01bc04383bd0cc235d21f0d3990d41028e07980370cb25baa006c06f1d2600c4350802f08de00cc69b91050fba1f9c3f191190ed6213c65f83f520d241342b88479001a0f84ab7840720c61aa4372960f096a142c2d985ef0e2e447a034d3a31f9500360068069225e028a23cc2c11ff10c16b278d6c85eb313c11d429981ca0c14165829923e20bd2219c22d0a5110b654d872488174a94938889887b3111ca0343c98f7a0f069608d48867b11bc29c83c12512102a192c325070629aa192c1af01362e1c1928be2860318d441042e7a29e1f22100c68504010b4e0378940851b257457684fb051a279400c91cf05220b4c34b872f05ce5b14122925d12822e9452a916524a60c049ad84d516ea499c5d142e789760bbc4a08ba522ca4ffc5cf42d395da1adc4f2428d957a2b441778a96818b30ec06242839c5642941e2907484af014c62f4227895201d20f1d53f1241048e58b8acb01b100e6898882703c600e489881230a25078e89884a31d61077e20385e082c3129403a40efa39e5634aae40dd9e0e536206dce010d41035e589944d15f5031e5bb8496813f5264585406f81ba035c0778019013e0364216843300de0a240ef828d0506) (ReplayFast.packedGroup 6 0x50459d809f06fe2a1c210810686ff2e2406d409f8bd210dc026c01908022fa421482810bd2337c29d87270b4232041bf401988022fa44df8019013e291c29d85a11b221aec36886cf077217a42c783d5133a345c2fe85ad009a0b6c9cc81a71cb2377ca6489d5070e558a04fc53b17d200642d08d910d761b4436283b923aa1da429592c5190100665f486d1137e0ee42f484010032291c34b91d509d22a1a00ccbe9137e069ca6493990da217a42c786a10e5a0fb404f89851042006438f8c0e87db1004a6243b98bd214fc95580170772180c86d8703051e463c1f685810b42220432686328e074aac00b83b921b6180c63689330c690ee69558017002650b40d39107197e17a449b870306564b34b388faf070a0ee415691a32cf22a1c604962912524622381c9372556005ca1681a7220e17a42c78727192a24d42028703107a16b40fc890d088524de33c86f5a85a069c883840515361bd2195c5e92ce20caa49ac405186115f6140842912490b5e2f484b3259a07ec16b857d06f233d2499c5a90b4259bc0f980f72b251d361a78357054a1a442d485a12b1e1b2c3a6852a920317a421b48f58abe53f2471cad30ff232645084867967207e45158c9911d9213eaa58e82903f4084a4a90bc900f136493047e38bd20382217c42f09e91e1e12492c68bff17a431686bb133a0ada29ec97326fd143e480886705da0b8c33044d1a4ba1eb2088c31d0cf212743958061022236cc80f8485073e23f2088c1111b16058e48a955524da24ac0b189d4898b17fc6a341a1922a23fc60d825309fe1c84417925d06de2b6c3af82bd03423b3c403419580e20dbc58740658c9601945b6849d03f6553c268881e823b497460d40fd832a131407e40e7823a0182059cc370f0e1eec059866301ce409c29e87e30a1e15344278cb71d91039e710908527763c4a059cf31212a42dc07380b28f773d34803936f1c051e1e720909926de3df22ecd34b11c5140e1b080ab0f0d0a4e34e8503052624cc33b89370c8621c487f88f511d1140e27d869d12660c746a742938d3a24cc18e87d9052631fc27d42938f761a7449986770bb2210c474807506f224d441c849f0a061efc47a92ef10660a4c43785091062531a49ac935126f0a2c2bf49358aa627cc10b88d52b6614222ecc6770eee1eec34e8135253e0a4c28485d911d10a4e1a388e905262352499c67705ca23a22abcce30aad24c61d786de925f306c6f086a08827052c960406f80de104a14cc06f053124b6037944283c701bc0f1440b80de102a062c06f0189219e03788668ae701bc2b9407f80de01fa027c06f009d16f603785bc925701bc78447c780de1f1a041c06f01051b0603786c08cbb01bc32e43cb80de0f2a494c06f12a1179603785e4924f01bc6a640e980de03a21f4c06f07d1249603793a68fdb01bc3f642b780de0ada1cfc06f073d24860378c44923f01bc6e5429580de0a52439c06f10e524760378af08bcf01bc2f3460b80de182a0ffc06f03fd246e03790a0923301bc6c4491780de57ca48ac06f1a25060e0378182922701bc7ea491180de34e2487c06f1a7524360379070921701bc8b2489980de2262483c06f28dd24160379570920701bca44490180de519a168c06f05a101ee037807a91ff01bc69648fd80de56ea47dc06f265123e6037893091ef01bca5248f580de5352479c06f1ac923c60379178851f01bc147423180de08c246dc06f11b5238603788e091df01bc481489380de224a448c06f112123b6037891a91d701bc48948e980de2492473c06f12292396037891691c701bc48848df80de2472467c06f119d2376037893a91b301bc49e48d780de24d246ac06f127d234e037893691a301bc46948cd80de239a465c06f120122e603788fe916f01bc48748a180de2412441c06f125521fe037895e908f01bc46c484580de250a421c06f11c920e6037895a904301bc46b480b80de24a23ffc06f12a91fe603789068fc301bc4a947cd80de23d23dfc06f12d11ef6037892c8f7301bc4b347ad80de25123d4c06f12711e5e037896a8f0301bc4a5477980de24623b3c06f12411cf603789588e6301bc466472f80de243237fc06f11d11b9603788dc8dc701bc46846b380de238a34ec06f126519de03789788cc301bc493465980de23ba313c06f11f1181e03788ec8bdf01bc465459f80de23aa2cdc06f11f5164603788f08b1301bc4ba458580de24ba2bfc06f12ed15de037890a8a7301bc46a452980de251a292c06f1299144e03788f68a1701bc479450980de23f2281c06f12dd13ee037894e898f01bc48f44bb80de237a25bc06f12e1125e037894885bb193416e447b831e0bb443f44598e3a13948fd93c8882b04e468843fb80ea36cc60c841508b10f9e05284dc87c314941dc83e6806300c47058c831c2501360a98842806300c46d2804d1baa097c70c853f07e6383c23d8e1107c24b0c35043e18062369400283fb08ca039c3ee84b707c111ee0188da5009a375412f8e191bee0014299942d0d42101470a8daf0d66131c6f343e1880a3852026cdf7006236940028533071a0df46e780870466153425d8e191c2601341e884f70836108423d8e0f22321fe42b887dd107232142f6840f07c238442429383098612943508823092d0f862f8846507c2386a27bc3d1086f)) (q (ReplayFast.packedGroup 6 0x28ac3488b0106461a3c59988ed09b6323a143c69105b6052c143831f1bc10e1e5dc88c914b10a1e16d814b1bae0a1c3e187cf0f9220c4347895d03f2498c3d6966124410a1e14382db8516122a143c6910d7e052c14382db025624ba16dc14b050e1a3c34886bf0cfe1be418f812b0d420e1c230838b05b64d644e043879396042c52642db85220b6a143c68f0d2219fc0a583871bc22de45dc838b10960a1c5a8431f863e0cd4526438b8d324c0c53d438782960dac523925c86ff052c1c18a2a86cf328c0e5840e81d307d4074433d86664992198c05d2de1080619882008657043c532424b8142092a188c09b09490c2624f914485af104c22542cd80ba2aca15dc0531c650ade02e8736855b01741b342a582a62432142c05d069a1c9c89a402980521032079c0f305090a760a98e4c853327e4105429785763762035c32d00d508de60e88d2845f016c6a241efa59635020dec0532389060e62589251a050466489855281c35bec0de40b7816e0fa205fce572a9a392202ec1830bd2004407080bf0e4e017415b818301c202fc3938f9b023101761d7842100b9046605f8119013e50b416740bf88020fcc0c180e10b4216a41da84050022027c2f485bb0dbe17347d78931090a345c166913d0a56183c05f8725014630da05fc18301c200442dd83f30dbe0ec404f85a9126216841da85cd059a12342428b771926375c202940f0bd2345c2008119017e42a4963855303f1060e0c180e083834f9ca7241a78cf211f440f8a7f180a32643dc4195832a0db403082b51dbe3afc9b78db6832b06546fa82b302363d4c9b78e08832b0aec160811b1bca4dbc79f4183802206540c1809e832b16a42d085ff2cf5060e08c84a482ef136c929416b949e025c46e415986da3b7c14e8ec481c3038408cc4290021038604f85e901c217a404f8159269e004429f942d255643e42d580132d8a0a3c47e874f07c207d4662811906f50566008816b285a5b140ac416b8bd243e20acc011013e0b3c2dd41238c3615ca07cc2170ca502ce21d852880ef059c1bb81c30461004605980110bd210dc95580150a7e027c2f483d101f20a3c999807702461c1c0f881fb234a0dec583832a82474aac00b809f0bd228049ef9527030503e604f83d1080a4aac00b8015285a32fc2f4828101f228049ef82ad0746194416f96711102314c52540f985024aac00b942d220e14fc07c81230af6463c2e585c30716180c1528d188247048c14092ab002e50b465f853f04fe15540fe81bf0e9a1c1a091c6f10de6220413f832b03fa1b2c8cd40f98a7e027c2f4858101f243e2059d2ab002e005429f8cbf0022027c2f480b3051e10dc01f858121f20e8c07cc27b06221c241838dbb0d8a060a059d2ab002a32fc1409333007d01de955828111ee101429f809f0bd201dc2f283790bce1db41848c3105ae081a008c901077a027c2f480110a76100466f8409080a0fcc3f180ef1b3e26fc36286d11b8616b441f92ab062a4e6400b80230166291c140956b0c26356c14c85470cb6127424593c508ba08147ba8e508167027c3f1853b1b3e370c2d686d1137e1a7c20085e90b1e1a8414c84a3093e55ac9e281590e4a0da40b68b6128f10046883809f0bd214fca1683f3002243e4b389283080a02cc251849d2b1a4a4c2298c37091631dc2eb8194816717a40088405220e14fca0f928321f2027c955942d197e060c63b828106ee0de447b85b7099230dc2f49671259a027c07781b503f2349401f8047901223c2008d107285a14fc65f809f2556005401183f30022175c36a80f9002e004c2f485a12d7659ec0238123016623c457b916b050220244cb40b3877a027c2f48153093e46f42a88455186e02cc39281f90d361972091c53f0b421b541f983bd0bd2163c6d9812302a646f43dd8551007e09141d1826518621e74b3087d5243d048e36586d5007e2ab490283a3170230c49008231040d011e36586d52556005465f804680231a7c04f83d1220e17a420285a12d7659ec0c186cb0022011e0918ac1074600fa008c3bd086a069c6c085e903c60044023806106da3b2c78a8dc71e3e577c773404782d640c47df8047201105ae613816b1ed242547ec82cb034628820b5c16b1bea37c419e8fde82d70fdc07281c1072d004621a80e70aba00443318df501ca05ac1c9839d0fba3df437b8e4082d708bc8408f6d00da0a5a008cdb30022401c8068b1b1f6d00460088e09008e3792008c16b0fce1dac0bb81ef046e03941ce83910e523d34008879083df3cfc28c821d26dd069e0d3837f07d6368c7458e711cfa17cc0f7437f9d4639e474383f71d750a662f4858f11fe50fcab141a781ce395a04fc37f013e0a642f4828f009a19e41dc853f080210a4202840907aa456430481a7285a2a6c3d1803f05e20b8c5b340c5885203121bfc09f009a17a42008405285a2a6c31188ec85330ee41bf82db05b21c04101849305310dfe04f85e9009a069c33c8d3d132e17e44784107a2e21f1204fc04d0cf20a0437a404d94a2006429d85e9009a027c39385a1234a07cc14081070a4e18042c38c751d820ada083c53b0772006404f85a1234a07cc6b0804d0502083c6c884010d7605042f4858f133a0adc543874b1592110a04fc401013e00642f4872b2761027e1dc80190a7617a42599597009a) (q (ReplayFast.packedGroup 6 0x1c64389843502622c620a5c00f0e4643ca09ec167122104c61de8011063a49740988133801e19e2098c95d023a026c6eb80f300ba004418e800f0e4604c40fc84e509fe20ac3bd93252c0e2f1a098c05d001e113408e8011063a1354929411d8e46017400780f3013631c426a8dd700220c74b578a550cb213fc416882f0ee220643af960714b22974098811d1306016c314815e82631284aa98a5b272e28e2079c011063a026c079813124ba2892098c72300ba003c04d8c7109aa004418e813110c63b52098d5f724a6239a079c09b00ba0044007828b0692113426a828100220c74007872301f6085c07984ff11d622e441482470f8649f4b0384c681f71bfc5188809141103ce04b92530fe62c12059c43707de1b7a042d66124a50196007844c80331c8c00780190cea18f402e844d09aa0a2c2458011069a128c14080db0946127448684ff105620bc3bd875f010a01944be90df119d0216417875f10561dec46f90df14590196251890d09fe20b440c800f0e4621f4b038287145d0066251849d00220c7400780191fba019408e808500e259fa042c91509fe4974416882b1622289457588190ef6191409e8481272e06b421c8b1302ea04c2032c05d0077003c26a844c8033128c24e80158022003c39182cd01b2017418e8fdd002a1b5c3478ddb1a9e246a00ac4d509e259fc1b788168023003c39187e51a8e1b6a007c62f04760064007814b0026005c01d803700221924325866f278a05bc78887db070a2a1c70040118e4619ec316862f00222b648c7859d0d7e0e643688033006e00ec0118017002a257400c800f02961c8c32d840f2276160c0a8888d0a8e01349e2845d099e4da48de8085086e0ef41028be71a1e036c7878f171e163b7c2318ed6809b127421b4011806600dc01d8017002a18b4317804d0cde01946e185c50021019600c803b0c5a1c8c36e8015006618bc2078d0d0836155a026c019001e052c391804d0dba1a443458ddf1e22103c686841b08522a1ca83854f1c0100664ae80190d7a1b4c007862d0c5e052c03280b31046128c8c7812b0d42036e47f916110125032059ceab00ca1af431787230416192432583ff1a120e12032c0190d7a1b4c317814b0e4610dcab4882307fe082c32594c501b632a40b78eb122560f8200cc0650c5a18bc00c91d10b8a515421b406580ca003c079810f029604ac15280b301f604cc38a862d0c5e00648e885c50296463c36984d509fe20bc3af81f7034229020fbcd7710124fec50941a1ad7a56d207dc0b301e6052c032862d0c5e00648e8918f09aa0cfc0d08a5f1012283a059c0f300ca18b4317801923a2463c2e285ad09aa003c0a5861101f602cc32c81a185da04e2059c2a5021e0cd43c082951142211438e84ff1abe02d441688290cc231844098801073611cc20b843907ae4a349a980b3092d03ee032862d0c5e00642e2814b01f60cfc28540fb81e6052c15280650c5a18bc00c91d1231e16b426a80fb03ee0d741948627119a068427f80b50e3a0bfc41a8c61197a20441cd85130972167a0fbc33f0c0d03ee079814b00ca18b43178019231e135407d8245067e06861528963119903ee35e86d30c5a03ec18a919b054607c4ac940f38c5a18bc00c91d1231e17142d684d5029603cc2f78731108e238410b84ff088620a48a58e3c81e718b4317801923a2463c2e285ad09aa052c32d8133131e25ec4c3822101e504ce19f80658c5a18bc00c91d1231e17142d684d50296196c032897d119e26d44ca89ad042603ce055871d287a48b460b844318c214bc2fa40658c5a18bc00c91d1231e052c0328a311412052c40486fe80cb18b4317801923a2463c2e285ad0e0213540078611021a084403287670ef222e41b080b509fe1c74416882918c22064409881d073611cc21c84ed098e52440fb81330936237a032c211001e043426a80f309fd006635e882300ea13b436986bd0032469410787230296153c095828b0c5e082c654864b104617dc36784d5001e18b4a99806503420924143817b087626c446f8b3d021a55e2143c9b3098e2cfc0868253812e1c744424249865a04ac8598f2104ba098447f9161021a3ea460b89a7049e094a0d0ca21145a28bc1fc84fe80cb0af415886fd1dc5006635e8823003205bc35e872304161b4c032862f195217dc31680fb049e052c36986c10d7a1c8c41185f709aa01d40a58981299213fc0d080f3905620bc3bd875f21bd01960a58a468033052c09586bd10461c8c2fb80f30da645c418b8a46801f052c16d831f001e0ccc19f8a58801f003c36982870e46019410582db104617dc0a586490c9601d41ff82e1225600641c2824880330ef400c42e182de01c200ccd672b11003e143872300ca082c16d88230032192c2fb831f0c5a052c36e831d06fe01c40b78071020646a419183872cc20b8400743879bae0e2c8a3838687170b845b18fcf14790dfe1438065104601d2191d171099d0196317862d0b8a004414387230646135436e96010c5a18bc8e881f90e3a0c8c26a82db0b8a00440a587ad2cc22eac666924f17f20f5c1cd8c3f29fe019460d89d512e62e82191c2db0c5a18bc8e881f906460dfc929860a86ff0c8c16d814b0f9a323c52c4323863e0b6c0a5832306662962191c33f063f0b6c1bf8b0e850f0b6c1438b0f0296) (ReplayFast.packedGroup 6 0x257404143cb92ba0f2a291c95d0a4502de4ae80b6833f25740cf416d92ba05b2295c95d2ac5149e4ae8db8853b257414e439f92ba0e7a28dc95d123d14664ae8cd48a2725742f144ff92ba1cfa274c95d0bcd07fe4ae81fe899f257448b43b792ba0eda261c95d1ab50cf64ae833c898325745c944bf92ba352a25cc95d0b0d034e4ae80d2896725746be44a192ba52c224dc95d25f512364ae948a8917257496d447b92ba2daa23cc95d22a911ae4ae916a88cf25742e7428f92ba0a3a21bc95d086d11964ae88e088c72574518446192ba237222ec95d160910c64ae8a4e885f25744e6442b92ba2e6220fc95d153d105e4ae899e88272574595440d92ba2ec2204c95d17e110164ae8a02880325743cb43fd92ba1e021fcc95d0ecd0fde4ae862687e7257452f43ed92ba26d21f5c95d17990fa64ae89fc87c325744e143c792ba263a1dcc95d15c90ed64ae8588876325742c243af92ba15fa1d1c95d0aed0e764ae8ab6873325745a3439792ba286a1c9c95d14e90e464ae8a40871725744ff438792ba30321bfc95d115d0df64ae88b086bb25744ed433592ba2a12194c95d151d0c8e4ae8a8c863f257450242ff92ba2f3a17bc95d18150b864ae8b7085ab25745cd42b192ba2b9a155c95d18210a8e4ae8b3e83cb51440f2429f9e0219da14bd0ed05b10a562a191750c6d0a2e20f8924827b014c09e424989f6025c53141f78b4e56fa0efcfb104be43320dbc3fd085d06b66518898834306240ec418f837a578a0b0c1a30d520a5a0abc3f503bd05461ab8f970061048623d818f1526274a08cd459060e2c5c1a840ff87aa2a1c05c40f585022b4a06bd4a304fd02ee6eb82f91229021e2979008805b00b405d8df8805b00b402e8e06805b0e346e68e050a9a08cc6fc853706fa00b478c963f07ea37f42b8808710ca1f743c685ed28c638242f985f11bca37fc07f84070a363ebc155408780c211ac2038e02805b37e46d18087005a01849cc8e091f3e11a407a8e0318e603461308030810f37e47028dcd1b460344122854d046614dc6168c850fba1f7c88b90fb223244240438dfb19d61cec2b68e1f270e47dc32085b30baa27ec09087a500da15c4ab786ed0d0e11e2043cdf91b46321404387dd2232368c03a84f70822106ca028dfc805b368c6fc802d0a6e11bc232846b00ea38246ff8e030c02035c1c987dd222e446408c8477090a37ec39d8dcc8233114c26084af1c6e37f206bc3bd19d612140b084c31872208a068cda304be374a05dcc8300e900ae324867a802b239c00a8a25012e00ac4738249162a00545128b0f015a1c74272931c802b2c3c47380bb135208641248b15005616cc3aa83d701a202ec4d48151161600ac4738249162a005458882190b662c4c26b80d7093a06dc08c40d79626135c0158249017626a44738b15043216cc06b84f30231035e21a8b1309ae00ac4738249162a02ec4d4871d1ad220a44008bf9073620744168869002a2c440ab86110c6a0364156835f01ae4f3457541578056092458980bb13522c5438e88e71ad220bc3af88290f8608640ab8b19056e0ab418e8afb28425ad45a041579626135c0158249017626a44738b15043216cc6c94151834200aa00ac015162602ec4d488e70432092458a802b0b661d541eb80d1a6562c642718d92802b02ec4d4847711ce08641248b15005616cc068843509ae005408ccd931631034621d80bb0d4e26a2015cb0d023210a41248b1511ce2c2c098802b017607da015cb0b04922c540a8855b11ce2c2c4d481311632196c58788e71616092402d8b1501a202ac38889b7105a1edc05380a912e632e401587ab02ae086445588ad09c6041412087410f5e1f0417b85971b26399406e86eb053e0b520a8c8e71616092458a813116325adc4738b0b04922c540988b190e2220bc4db4119961a092458a88e7086a1c5c08c81511616157c0d689a915ee086402d8faf162204dc145935f052a1dcc436815f26e2119c587429584922c54473875f10ae0334b56809716320364512428b91ce205441489b6835b2c2c21a828b052a1ba405d8a25018617341248b1516161c5c0d68921084e2c4c1eb84be852b2c2c47380bb144a084c12487a716290a2e21a8249162a239c54a85b50ad626a405d8a2504261e9a08ccb0d08520462143cc4124da1bac336424b8abe1c5c125885d10e2555c8e1424b8ec61ddc4f881eb262d046621a8b0b0492046458a424988562c34125824913520686473805b034109261248b1911ce02ec2a48a24849302ec5128249049710c4585424991ce04c421a8cab105e1d7c2158b0d012e2d0205dc249049602ea0a8c429161902ee12481511616244c50a80bb09aa13cc58c8713256e20ac430828b050e2c3a145c4d5063a1ad434184ef16250a1e05d84f31632014c41393da8493054458584a3086a1c644898505105a20641088b0f093e2c4402982252a72038c57584ef0f09084604e80a1037905460a883bd00a608944898169028a5bec2828c5f01c620a40d784d509de330a102c6410f0607ac0e041ad944a0e6c58a871d11ce244c0d68131086a157c2828667105a1fc41e3820509ca2c3a102c71d11ce244c282882f0ebe20ac3bd90df08de2c3a0d6ca25035a2c620fbca2511ce326458c41ad962a326447341a182a2231c473415191ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10d414080a1135a26540458b5e81431c741108d7325aa47fa025c59701fa088407d80a10096135420392611b26037419d832f0dd20054114817500a6153c90693db160105d6114922110522074110871d25aa03ec151920d1fa62c0c58081d902ea57aa151c1030d5e1c744b982811329076657e8973134d012e050859701fa1c7407d805d00960774081805303b20a8c930833b04b600547d68a8b1aa50a8e29e8b1e83b3017475b8b1f19724dfa025c0a1086e104407e871d01f60174046840307ea012c58f8cb9001a4dfa025c5970e3a08846c98cf7215a4c743ba90970b5e029c3fa804a814310dc07e871d01f601740c4863f09de0f940ec9275031a023405093812e120a8c11482fd25f10a8e4d78cb9163906362778189099a077207ec0fd146a06342718556831b28d438e82212442498496a85e71f2d03f604b8c9901fa2d0c60a84db002a305c2e040fd831a326404b871d01f60f9407e8b09251a1784abe84d50f1e494c44285571f2e040c0868c91137103f664c832d01fa494a0c6cc99012e1c7459780ad263a03f62728b3881f70c7407d819705460f8c07e88e906aa494c26a84db1686499c2f08b2f07ae145207ec2a30e3a03ec0cb85cf06f20c7402e834905ce109425c88eb02f20f942d48c8b10f6581c276940f031a150407e808d248a23b225cc5f701f60c74151925309ca1882212c5cf06920a8c38e80fb063a109418e88eb098e05e434484eb10521f0c95485e485cf173c1a482a301f60c7425c828105cd109692984e508490b9e26582e70ef1132e38e84cb012e494c0568b4109b61d64581806b1539132e47584c7117213ac05a806b105112e62e7834901f60de402e84cb011a025c3bc88eb0b52581c27685f7117212e4a9d83d725ad132e2e7834901f60c74265877911d617dc45c80b500d6091c3cc826289970a8c07d831d24a61394265882f0ebe2d0459344cbaaa20a8a173caff186a2a62151c0fb0b9e0a0420f83f90156065c0f182170a924ae41cc8759069201ac22e41d789ca07e207dc1d70b9e118c64a8399063a0d1c22e86850e2616f407d83790502107c26582a309b20b9c99e44cb87f2322437c81f909c653bc21a95b90ce9075e2e785ed03ae1bfc64a88e883af17b438e85bd01f6173c1bb831d00ba132c64a834716120a0455192eb25364b545a1808d0a02062426a83e5099a075a265c5ed0b9e0c7451a83491446132c2f48a2e899717b451a871d0d1e173c1a480fb06f20ddc02e8c8b07ca21ecb0384ed0b5207ec0c684cb0a8203f40468d87085205a45138cb912f917b62de80fb063a1a7c2cb8cb10bda498426a85f9145e499c1aa45f98b9e0d1c18e85ed25f217dc32f8b008bef0a042e745ed8b7a0c742cb85cf0dfe0d1c4758685286623b22dec5cf04420fe437f8c95068e23a42de85e5850222e207dc5cf063a03ec1fc87790dfe16cc64a834711d223ac3428f430ad3138c47640fb8bca15a407d45a9801e581a07dc5cf050203ea2b4c5cf063a32542f68569165e4be459345698bda17dc04681890b9e0ddc02e84ef03ae16a4266c4cd0ad2103a2fbc5ed0b9e0d1c64a822116be2c2494d85c08bdb173c1a38c95063a117420983990bda17d627181f88bdb1c4c05686850442140498e92311052097c8a589fb0502107a2f2c2210b9e0c742f285ed192a17cc22e841305460e643428181015a1c4c9b184d9196220a498e825f265917ce2f98b2f100e2ca22f9c5b30bea216c2f98c13168517d638e82211062174428045f38b661c743e4885b18264d74584927d04be15fa2f6c5cf0442179418e8463145e288c2f4d2eb0bcf0a0450445e5863a0d1c1a48463145e589451a45e383c6118c51f82a28b9f0c7492e80148b8b35a44dc45c3850200522e0c281154516f665088ea8b771834b4a45b7a80e010c44445ad984610d22d3c5a717a214942d6854914c116b62d38bd10a4a0fac5de84e3244220bc42b85ad0b66304a2d6c52507d6169c5e88bbd09c64884415886109de2ecc933945f16fd169e29283eb0b4e2984951932b176616a61eb87548b4f14941f585a907d614940c991ab0b4e494a2d5c11523c516a6a148c8b07ae2ecc56e85a789ca2ef22d0d1132cd653d22cec65b0c69163e0cf958d0965162623283f905c60ec22b3d61b0acd161e1918097076916160738f2a86630fd42c183310b0e17042c245878b0e014c112880e8b0f160c2c2c0d9007d0cc627983308b0713cc15691968aff15fc1cc458183f22fbc9ff87be82c314d40b0457f91d24ffc597457787ee165c28445738ae6025c2bb457b83f2165c5df8e6f24b915de4c98597078d15ce421856d8b2e119225ac4b501e915ae046803e842b09b414740f581ea2b4c41c8809017103d61408ba906de03d45d489e705da2c9207ac0b90e3a20e407a8a6f037615ac10a8ba88ad715ac07a81bb14de20e405c92a10a9d03d641c8221017249b438e856d25aa03d22b6c56b035e39aa2b5c83901722f9465588350fb215ac90f87888ad720e405c880915a61576140828c8ab70c7c08781f888d711ac29f416b92ba05aa07dc95d01f504464ae811082472574091455792ba219a06dc95d01b502ce4ae80b2809b257402644f792ba13da0f1c95d03c515464ae93a88a8f257430241f992ba07e229fc95d124514ee4ae85bc8107) (ReplayFast.packedGroup 6 0x4841108879105a21a4031818d07c2038440984730872196c31a836d187604ac0af81d103120a0402741898cb6038431a8188809f43d432b814f26a612b463294e7009d06360908d070c3a04841108879105a204c239843910d2018c41488010cb6038431a836d0256271c0af81d102ea062625485fa82eb43d432b814f26a612b4a73823c82bf42fc06884a8824303842718843063e03f44ef88090502268a07ec2ef06e90386067865b01c2135c07585ef078e03ec4c1811f06e903ee1e385ef10120a044bd40eb992a03641b7853906ba2764655932b254620a41eb8eaf13a5038632d861d019e1c6427e882d102611cc21c886900c6038406c813901d632544dd40eb81b2196c068822681c310e4095897f01a212a44c58f29087613b44c640d1a1ea27dc9a940cf89ca085ca63882b0ef651dc417875f022a033c86f88d0819f531c417875f10561dec30e84e5022a196c0cb812b06da18d490580cf06922f4a067d0df0a71018e172835e80970dac1474029845a05a200ac0fb0052012c00a80632bda10d400883992e0607e2031c04b002a00a4031846303ae57da031c02907da012c00a80fb00c600440d782fd2c6a0032031c22500a60054a9c816d06dd012e140802907f2088407d804b07da55ac116839900c64bcc0fc406380c608443f4406390561dec41483f9083e02ac23181e3068a139c03585e3036211744c8960c8097012c21a8719050200a41fc841f015608841bf837d01f601749158d73017220a4417914b10021d7c87380cf00ae0154048842908264a544fd80eb04be096c1758ffa809700a407d80110a9e1cac1cc83ed1676118c1a2829c805303ec0258011086a018c01488cf2bda00542f280fb0096004421a80630052233c6b9882f10ae20a4400914b2bda005410e83610b6a470c07e8779252a27ec13b80b52a020914b0287451e7223aa014c06301f6012c008880900522654140801506de497419c820e805303ec02580111012034421a805b2bda005401480fd02bd00a607d804b0022018c014880902425544417875f168212a40c4402981a2018c07d804b002210d4090859508ee55444048829105e20043af885701c2016caf6801501fa057c5fc93fb0bbe4bfc9c591170052441c7aa415f85022a6207ec281085214ea070c809044210d44ca80e1135a10a44d5855305023ebc57b40e190122654aa8882f0ebe4fec92e85c281a3018c07d804b002210d406888cf0bb23ebc06880fb0096004421a8063119e35cc4168771043a237c09b927302be036447f40d181f6012c00884350242034465a406381f6012c0088435024205d407e8cb502ea03ec090804b01fa070405480e102a61654ad6804b024203ec03180fd84c2497407e406382ea20240708153009603ec02e81c1000e018c3a490fb031a441c3fd8ea2831b101c552418984c2441c018903b000a5b347ad4175809603ec0ba81a10dfd05d607d804b0e3a05d207ed56b0029038607d804b0e3a038407e86ff02eb3ab441a87d92ad6323400a40fd81f6068402540e181f6012c00884350abe017433395510c2220b400490e12ad621a426a80152bee1c6c93b82b71441012e090804b0e3a03ec47480fd02ea14640c4818d044a076447481c1014a003407087e883b323a4046826104be077490684d509de2c2491092991685063628c88e904421c744dc85c519724b54130925d0b862a8a0c4c8e90206014c4b989b882eb012c47482210e3a05d491092d5154620d43ec882f0ebe04840c488e927f64cc42e14175809623a407e80fb00ba17442148b2f0afe1d5404683d703190486025812111d208840ba94210311048607d812109aa0174004861125a6338c008843503b2088c00a95ed06de233c93b836884470a04ab588b929f6233a0ecc011086a13541108cab1012110c41688350dd621a43ec866b03b20a0464a8a771412136c54e41d9802210d400a82e9191a0764107c0d9023d076693b800d144105d609084d501f601740ba8011001210d430881d911ca08846558809088620b454b86eb10d20a04146866a83b3004421a855f0bb6216c418926d19ba083c8d2801482eb04840ec804b01ea135438e80fb02e9076602580fd11d105d6474800d137232e41d289728243012c38e80fb02ea088491092d5024207640088aa301ea03f41408015191e0bf40d789b9197225cc3e9808d02062be4b0895b483b304840ba82210e3a488496a843511ea2a5c140828d2ba904860ba922101f6012c110871d25aa51e42d98189002210a454c8281002a57dc09c8a2902420686279800c831310a4597417581f6012c4748011086a23d447283db0b6610a43bc40a186624caa025c0a107c61a7c07d804b0dfe23940c488cf03420624467859702ea53f4111855f04de00520d0c4d5034224b20bac59702ea49b20c4c5970e3a08746b48175906a5aa43ec88b906e6170a050c42901421de40ba85b3043a15a46c940a18852165c34f80fb044203f4050822500a65c240c381890be60cbca108afe82eb0f8c34f80fb0ef21bfc46785b3044a014c609970910a6061c0c4886111d624b4a2f40a18096165c050801506764be441d875c8143012c07e84290b2e03ec0ba926103b2028465d843481430a0405041d989aa088407d89ad26fe2d7c0468b2c82eb165c11080fb1976)) (q (ReplayFast.packedGroup 6 0x73c06587f91942234a065c079096a0a0405c80f50e2201740d98eb91c86032c91f85da839f19e47558a7c8367005411080b90e2206cc4158504836702e4388879b10c206cc91f80b90e221774af088750b6216bc2988617113e4b8a0decae915222e7461a8676835f07e427087b8834f077c75d418d8dbe10da0c4c8f906c6034c5af85a082eb0f9421b407980f2518c0ba934f1a8e0de43a7828103a608a42018f1905b630dc5558c890305060661e8dbe808f011c00a4175806605d404e81bc82eb12a400a80790066518c07b8f190452074c140815702ea027464a90ef194602940c08047932e011c23c418188063c6407b808d1b6607e40e082d082eb027414b4157a7be54e4b7640798452005478c80f716761bc437780330476518c14085210bae2f0467e83ab00f24a5a096c7110b2e44fa07bc175068e226407b803319e103de0ba834701ee243c48194630e56549c6a3934f0aaa0c6a07bc17501ee0d1c487873281ef04b41168169028a331464880f702ea00541a3890f069200cc11d852100fe0d6c443840302d20514487845b09ea053e0a98c372a0a0ef40ca412d82ea00cc11d8521068e241403c807b06ee0a0465f807f025a100c07b834915124a3400a84a909ea11f47d78c3708d60d6c0ff85971e6504b609680f702ea0d1c44c83490066241411d910706ee0f5433e851d080e055c3ed814f1536069c235412d81ee05d41a38349095a34f41bb890f06d600cc482823b220e19f4290818113aa58a4096830109222a1a0c0c01505e23a842d684071e5105ee1bb867c82974d440a5417582ea061c1148f192e1105d648789030066565c03d83190df21bbc34a837b03e615820a5c35901b5049650f812190120ca207bc6350e4e0d24348805d0db203dc07ecad5231903de1a491a503e2240c8cd40e181ee0c7c07083c70a92036a070c0fd01ee0c7c070959506b9038607b831f01c21cac00a81210d0a56cc217412183f203dc18f861f0682036c11080fd25ed038607081f881fb03dc2fa831e81ef07e407b84d509ca135c1e3838b055a0a142178ccb06b903de0fc80e101b6088402e81f90022003c391831d0b5247741c5835d069a0d241e3842f002a04ac29f852b0efe0ad41b640e181c21012075c3410029038600f801481b7236c232804f0bde1c7406d84bb09d620ac3bd84db02f6085c8b1801481b7036c421868f002a017402785ef11b6033c0a586b281b7013c2f783e308c9034647f8e1c809f013c14080db009e1cac07080a1108656cc06883ca809f03840508843002a0d04027853881c3036c232871d002a12ec070884301b2003c0088723059a0c741a688d10a723f7489185110dc503862b684bb002a038430f88da81c3136434184650e3a535c35840db802a1acc00f88da81a3138c46d404fa42a236a00fc61d0cb6013c00f80db01a2115c11382b301b20492068c0db0e3203440708221024255442808c7d09ae0e2a070c01f0c3a1b9407093eb0a71038600f86e501a2036c32d84a9009e040c38c861d01c24d34437881b232a12ec64a863509de117a070c1030cb6036407040d181b6196c00f804f0c3a20b443480f701a21b9441980eb11f503de06d865b003e12a402781030c3a0fa441980d9033e038631a91072c51034606d865b003e12a4027810301fa03dc4eb864101a218d407091f481ef036c00f804f0cb603ae2548103192a18d4b1480e187fe117a06dc04f019e17bc1e380fd18360a0406d401f819e187432d8175003e17bc1e39551105a20a4434880100c625fc32b814f26a643d41cd84ad17f2539c4c3401f82ea196c0c0801f2242196c027810301c205d406c836f01a218f432180c7137607ec0f9834d2e11034606c87190c3a19ac437883101d6135c27e401f81a20aa4153864f002e007c07b8b7704b1060607084f3055905d6070817503020ab477e918c830303840ba84390c3a44cc64a8189031a060425780ea831b03f4aa8882d10d2018c89089ba831303641ae813909ae03aa0c0c71911a212ec0c084d70d1212f440e95a882eb038402780cf0c3a17bc1e3955101fa20b460d886900c625fc66c805d1a86222c276896c81c3033c30e8189024220ac417886110ae03844c995e1078d03860ba81cf274644cc027810301c213bc3b740e18cb61874027863502ea0624090882d10d2018c07081af039e4e8c409843903ae11c4271818d0ab5075e081805d071a1c1427792910a6e075c1e890be83af1c141de90a7186639020e7c61d03120484416886900c6448407041af829e195c08184ad093210dc21181af039613bc9d18eb4835f44c43464189809e040c06788430bde062441a87d92b4214e468a88d103431dbc2038c088313210c271944482eb196c38c861d01a20384172835f10de20c4090884309c613f2090c2212aa24bcc18f40e18dc60f844e384e31a0d013e30e80e10242013c48a8879105a20a441a881310d220043ec847300c610e40c481751086568429c41758cb605d4ad089bb06ba195c0a7935321ea0e6c2568bf929ce274a0bac31f02ea271a0c6c0fd13bd062632d80e1009e12a430e863506da04ac090891510f220b4409847308721c6423a838d04ce0744830805d218a073c1308eb2809f038402788430242187438c846509fa057e415882f10c2215caf0404f8c3a) (q (ReplayFast.packedGroup 6 0x529a039c00d00e6518c33c4073851e003403980d7009b5b14026817e81af00a4006840300e6101c147803300da3c6403e804928c6129c2428c3703f201c40b140cd8bae0052039c3f5031a0a3a036c18f00fa06ca027d6c501ad0036014804f051e01cc06680eb036610dc2088031000a0f14136805d001a101c1ff83f11d1a590c7aa9037280e01b488d9400801b10dc006890322621d4c6ba40eb80e600a402780eb025a0514147805d033609ec0ec86910696093c183824d120600548838175a39e07b40f18175244507b66df8ceb05660efa0f1c40f0d9a0e7c2528c57053107660278073025a05140d0cc5f069d0516147805302ce00dc1a7918b036504b6027828f036601cc758816f079e013c14780eb005244c417c9171019a01745439157069e10dc1268c8b0b1613548ee89e90a4903ae89880cd009e00a402e80eb2c8649740ef40eb809e0d5c12b8072819b01cc02780cd04ae28da066c073019a013c0d040cd85f221ac0a2831080e7013c01480eb03b201cc066805b0a4a0cec33b40cd93ba0cec503407380e6001402e8073005203ac28d81d9019a3d84027828f04da0f0ca03964320be04b4824879507de100c1ff84110e86413c74a906500da12ac1ef84850962415a0eccd3d005203ac02781e303b223ea075c073009e00c4075802d03c703640d041e1867227720d0c1a1002903ae0278073006200b40758a0728fe2f420efc3eb0b2e2f420ddc2bf002901ce0398436816710242cb8bf280e706ec039804f051e5b1474f83070166448457b802c8167013c1478073005212ac0598a868377013c18e80290376076602d962e8377013c18e925d0a4904b60dd852501b6086c09692628377016c4ee876113d904b63eb883119b903362cb852300b619da039cd3d009e0a3c0398faf02fe5b24a3080d928b101ce1cd831d009e0a3c01480d300e621cc06c812d0b425b142cb8245122a09942d1879e80e723e4069828f00e6033402d89dd0e3e087c3b090e506c61f44b62879b1d7906ae0198faf02fe01f417a829680e723e4069828f0eb21d6c400879b17f2098c0398362825b0e6c1d980d30b4223e4096836283430ccc19f8a60809f0a0401481bb009e0684397859b0e3a0f8c33b81df03d202d443f81ab234a0c740ec801483570f8c33b82170e3a07c41168c8b01b612dc6b484db10565aa43bd81ab021a1ee20efc3e30cee16d438e81df03e208b41bb80db1ad220a48a5806b04ea456c46c41df87c619dc38e91a5063a0d2400a88d902f207662d587b8834300a402781a1101206ea0d0c1bb143a1c741f1809719722ba44d0956b01cb0c741449252809f00a40dd8c9501ca013c0d081df15d226843888cb8834306ec64a804f00a606840ec8ab915d20cbc97c84c083b302ac0e0404f8e5e19dc0278ca100a6068446c40e5811a32540cb80290376076402780950122077c57488a3114a26843888597044212544b9822f245620a4221810303d202a43e186e918122ae4197830325f203941598ce083bf2024027c72f0cee013c2cb94fa83b3023464a80290376014c0718c0909aa0764397867703da23620ecc08d0fd2038c26a831d192a00a40dd880924c22ba20ddc3b50772088405581bb192a0aac25f922b01c2014c26e808d0fd2038c604831d09aa13bc97684c127b64bda0ddc3b50156088402e8587064653942a487590ebe0aac035882f085610f46a1412380ba3d4409c902e80d301746e48f3702723b32014c1230052026c045402982460174045800f005201a4140888b2ac901a6091802900ba022c00791072562363432387231f3604cc0088fdd051e484c13c80692c0e31bc3c384531d8e2a0c09c8dc0805300a40cdc1b3051d00a604581bb00ba003c88392b11b1a18f43918f9b00220c740328d471fba02e4140888b27be00a40818037121204ac42c82db02a60d4c0cd8237123a2024b0387ff0b2244343f0419b9b56398cad686ad1cf900a6140808b0376441c0088377001e01744458d8d0c8e04cc16d819b0052331409f838f07f63b1c2868a831b82553411b891d048e31620ddc05d080e01920d9d6c5086d04e6147826d0a9a1fba091cbd90366048c39e822101721c7491092d515a20a0439e822101721c7491092d5174e0a3409c41b38e7a088446088bf017212d407a84e319ee364c06e85b10b5e14c430a92e28247135c2728bdf14da1a3c644843681974e643a4875121f621249fe8fe905920b2c4268df4811710dc045828f2d8a0914a9780b901ea12d4132879f0f3a20c43ea83732aa20b4a045c08b0376032c25a81b28117032c25a828101ea02e40d988e3024621d407b885110a6452c3cd808b09ea508c122915f124e0992045c4b5017201748328eb70116249a0d9ccbb00ba44c40d981411a7a42447bb8e39039f553486041b396620b3a091c0b919420f8c52440cb81960a0418e80f5096a02e409183470366073c99f84d919621a0c43b926103c21f0c3fc92a911a5075e02e8f7b218e40ac84b954d1c7d073e05c8acd19422e120d9d107096a017427783e50c6a50541db840f213e432c42f87048247005407a80b911c60d5409185b5195e13545db40cb863a12d414080f50172032c47188751942214c3cd886104d608dc1f1933f0b2229a400a854b1a0d032e32d8379063a0a0407a80b9068e) (ReplayFast.packedGroup 6 0xf4436f840300ba3c64030802d004e023438086f30df609f40278021055e07e402185970b02518c5fa402180660fd42058f1927460084482890f08aa3bcc24f8489019a05ec037402180660fd420593a31e32017404e870b21de053465180210dba0334228916e809f518c33a4043806a00b41de826d00ba402c7a8902f0a6633441ca403d80aa056c0138bb3175a22ec14381c10d4e0814a0180a7223900e603a82811e3205bca3186790806101c54d82f2806b010c01a802f0502003401c803d0086518c78c80750cb62a1c0d584070859010e0178075050200f4017804303660bd4a3094590e8e0362021c281005e010c01c404d809221ca021c00d0cb6005488382ef150e455cb6489c506d20be4770403d807a00bc01c94630085012606980d90b2e1682021d13101ad00f60178075005e00348c8805d0e7209844278f190f160052017c04908060a0401c8015005e03548b69463008614746cd803d033a08c433e8904807b00f40cd4049802a06cc13d802f0502003432d8437009a5184b49835706a217ac105802f03660a04006865b0092051462f4049849e09ec871800d0cb612ac024888f091e030424381c304720402026c00d0cb612b414081b3005e44c413d8039001a196c02e814503420c1c18790e3049e05d2017c02f0365012613c830d09a6123c103403985020124006865b007201d2024c4372d8a0914006802f063a013c1698cab009a20a441584b50f861e6c024890b04c5013e006865b00720dba026c00d0cb600e421b96c5005e0c7412280b9001a196c92e82d304425544221882d105220ac37588690f861e6c87f82691216559c024c2450696160c9958b23002900e6136828c805f09b4006865b005e1574014826d007a00e4898812c807300a4017803d0fd20a040068015057e0bbc19f833d0cb2157c333402f850200a40a9826d005a0054883803d0fd200e4690802e807300b405f8038807b00cc03e818e807300141e291311fdd00be0028f451cf6356404b91c680534e74006401d89a6093c654400da26200a401c801d1e3200bca31800d0cf20a3c019806d269e1fb40e9803d038e0b0c02488f3011a4c3425381f90e3a43bc088820707ce241a01ec46d271e30da00ec039005e0a3c18e800d0052017400e8679150e04cc9cc816f06ae10dcb6280c3083651841b3840f2b1a019c26a803d116a346c2c7850f00b6498455f403d801a00bc01c801d02660a3c33c9399086e5b14a30958d02de01c403a401d80720a3c017800d00520174027804d04f600746df8d571b523ff421b80b7073e3a7c9898283060e208c1df846d02c22f2a00ec039051e013413d800d003a003c3388a7c803b017427b841b081e00e4147804d04f200bc006801d0e460d5c4d28b6f0395007600a805d00724ac427b841b081e1354208828f009a09ec13c804f005e0c7400680290cea3e6cb658493007a00741b3835702620474681860b1d8e370454181150a1a08cc012805f0a9a504478680931e1e15c42204051a4ba1962026c039051e0034014805d009a58f2027c039005e0a3c006802900ba4b0c9cc851d269e0144027963c80a34b0c28f8015273201746278aad240a5634637921d00ca0d5c27c8e6d00a201fe6758bcb056a0efa01cc02f001a00a402e872b06ee01fc78c803925864e6401b8281269e147c33c8d470e9e02bcb1e80b704a902be1a9880c807301fc0178377001a1cac01c81f680ff44c403f802f001a1cac014805d28c6150c8c9801701be02bc50090db01da58f41858c6d1692366a06fc07f002a150c006800f0e5600a40f684370842209203fc00d005e1cac33a86470e9e351c33c837700520a0400a80430af25b2c1a98493024e36640d6803f00ba01cc1b69411056a392c12f8ed080e70b046174043830233aa017d131001a010c395837b03e656d465d80731e3203dc487802f269e1f2c066402f805200340218cbb00e6240c21b807f113200cc78c872b06f607d40f8854f0022150c14082db005e109c06f96cb0cf5037e48783a904e222640468191036e11f4157877d03ae097406f8ed902ba3772039c00d00861cac1bd81f32b6a07c401480d700e603ac2a1866f0502231415c40eb8052003402180d70e56153c98640df81c2036c2cb8c17134502fe02e959c80e700a4006804301ae0174b1c872b1976153c2ba84370842106c20780730a86005409580b10f6a0b0435040b180ba0afc058407380e6351c2c6916880e7208c0ed83a90d25010e006802900ba0a3c03980eb226258e4026828f04da04b402e8043017e440c06f81bb2199037e02e8162817f05fc13091151d4606ec75d939901be02fa0bfc05d06c9010e147826d025a010c016817f04c206340dd8db4831b00b49cc80df1b3905fe016805d0376391c0b1d3992822037e15e801480870a3c13d826d025a0174b1c8011078a13dc208841b02c63a948058f6b20fe0094021854d0b72037c0dd909e81bf037c02e939904e231aca084163878a098429791151cc23a6c11980430a9a501c1c085710f2a43ec88088370e8621042b1859707ba12bc0b18ea7273219c43378e5102ba090c1158e7482c70afc1d685f11cea4e8c74e412d80ba58e401880052c8635ac1e28f55280e13dc3ca841108361d0ca02903681d701cc014910701af01748ab94c504c2)))) (q (q (ReplayFast.packedGroup 6 0x22f414383250ab2015c02a84f307a201f404684dd03d6029c9b6803d08ee2eac08284d7041209047b8409180f6013400c806f2aa220bc42b882d10d20a3c01a842917662ed460986eb08522eaca348bb480f70064037955110521f0c41687b30e3a054c48a828f006a01745ff94210eaa0234130825f0b2e0f5c020807b00fa13cc5df8085858e005203dc5a703be2f24279927d055a2dfa026c01900de054c147803509523ebc0268429139d013638e891517fe0134a10406f82a601bc1f5807b2dda123203dc06f07d61c6400c8153122a0a3c01a805d03f210a42068bff136e023404b882b105e0fcc430875f00f60bfc198949c80f7513c65984e30c324fec387406f82a612a41b78faf09150066147803500de0ff400c95ed07690066390849d03f21004b8183af0032043c1b8406f80de0054176928a80df1eb403d852900de196438e8153002a246404284fb01b2585a042c5970682461203dc28f006a1eb424e852500de196438e8153122a005447d89190c3a1fdc330912100f613ec2cb83cc80f70a3c01a849d06624cac5a5406f8e3a0a3c01a83830f5a04348e5882d0ee20f8c27d806f093a14943158faf0cc101be0a98915095214a400791df1fba143a033c0e124a6036a028cdd700820114147803523e6139402880e107fa128c1f5871920ee4912028c4e523e60a3c01a871d24a64d6c92291cb01b6125c0f481e702f220b4414882b0946127c2d388d7103220043cd805100ce1904422848124de10e43c9404583f20114033925d0f5a4ffc5d54067851e3af4b6240458f3e1e7441887d524c655443d64041808a025c268828f006a01ec022809701b6128c037849f00a210a40204051a3e614a2020c641012e036c04c8093051e00d41de94c723e61394416882f07fa224c448884510321ecc42b85df027601040168663002a019c08a82c50522473a020c735041a0104241404580a2375c03d828f006a0ef40488095010a49741f9898311362274aa8871d0946127c416806f14b62064320813b008a231c043c42914ad011639a8041008a1e0a03dc15300f60dbc6884085a4ba296203ec3d3081d01ee0a9828f004600cc0128015069e01ec17182ed0d22025c51c949b023d01ee47d850f1a3e3f7203bc0db012e49744c1406f8b0e497453085250b4e0212036c279006e01dcaa18a52804b09b40028031004a441c02d4025806200840028069004a00d41de826d0a5e441c03696cd027216dc71693992cc501b68838021000a00c4034825f0066004401a8f551e7a09e4036815302ba08c443986a12d16460a036c52f00620ef4ad68f5707a23d6a034c03504da017474a8e5f280e111c74683d31d2100ce010826d00ba441c0a883571f2e00140198e951cbe0f64746403380660d5c7cb800502a2441c00a803504da016c2cb824905da0bbc2b98f23053d016e02e8aa880670d5c7cb800502a2005401080350066016c1fe8069012e0fca034c035077a09b402e8e951cbe16642b2405b800a008401a83bd04da0bb417780e10a0e3c8c420858721f6501c72f403385fe0bb417780e11e460aaa011c033231e01a402d8035077a09b400a823b02a20d5c7cb92c300460014350804f02ba0acc30185b71e8100ce034805b0066135413d86f30e02008401a83bd04da01742a182390cea00541ab8f97009e002c8ee80bd00ce49dc21f406980b600cc26a85c70b961c0402e942f00d2150c843831d23ba019c93b88fb023e494c0cf40698b96171ca17805b0066135413d918f002a01a41b480670666323a034c6f300ba51d40f7834f2e21019e00a836902da0d64b134033a20e09ec2e686fb0de61c04010803500ba00cc33a8bf500b60d5c033831907425bbc00280312a9a481a033c05d00160ef40fd82df00ce46f44268725062a0e8466084692ddd019ea6488730311016e13d8021007d00ce13d85c70b96008401a83bd00ba4e642a181ef231e180c019862d19c616948de8af7007d00ce300939900ba0d5c8ba83a10aea0174b77800500621a84aa68533029205747ae8e5f03465102010d4630502016c203803500720f4401987ed0df601ec481802108063c641de826d00ba4ac45fa835706320e8400280310d423d5c013815d2b5a16dc7aa405b806a00e41fa805f0502016a02fc5cd0186329202dc40704da00d41de8f1900420054a31804f22da14b43c583f50072100c019808d013a063c06c83510bc2016c17882ed00be077c24e8aab186e15ea02fc2f100ba137c160806880b7245407080db157e2d7c2cb8cb113d5013e3c5800500621a84013815d058216dc7b14021880e3c640308035005a009c01c8403077a0f44010865b008640447a488031ffd010e01a802d077a0174140804320123d1c80580870271010e01a802d077a09b402e964f060a0e9c3ef8f4f2212159a010c021058600cc3f6818f0072100c1fa8f19095243bc02780430dde102c9d194630e1a02346d980cd19460de405284dd1255010e01c803300420b0c0c780350952013c24390ef1f5e1fb41fa83d10dbe3c64030802d004e100c046820b194e518c6d980cd03f2010c6518597014a160464a81c11255013e0198021058600e40c78035095243bc1fa83d10dbe3c64030802d004e100c046805d055e031c0fc80430de21be42cb905b0b0100861fa80350072) (q (ReplayFast.packedGroup 6 0x3afc76f954d1b6d01ee02b805f2b5e019c5ea8015094608b4003801b00de3244662807b00e60db415a8ee71dca039c750407b802a11fc1ad847d0a42441c2dd81f9034a06bc683809a80df015c02f801b12c231bc01b857d025d019e02b805f045a0dec033806f02ca01ecacb8d27185600dc0fe818b07a23e4a03dc06f00be08b41bd86f124ee2132037c05700be001caff822d06f61bbc07b805d237a0c641e98c0680cf01bc02b805f2b5e001c00d806680df017c02b84a32b5e18d2032c05d180e15d202fc0070952015c03c805f0036001c07b872b05b60ddc0328d29089629f4140806e80cb04ac00a8065220e19d49a7864700f613d487489f5199209e4214818280f730dc6d98cc91a3a01ec13c815480cb04ac22b89f5220e30da02fc05700f2001c00d805f00ca019e140806680cb015c02f872b01ee01741bd8d4703e20c64140806480bf015c03c872b000e006c337837b03e656d402f84f52d66565c140805701ee0174032c08900f9017ea11957d2af627840444057800e006c02e805f010e027404680f300ca101c883812b05b61c9c02e80570b522aaa02bcc1900ae3f749ef807a811b021c046409d810e017c003800f0951021e02f84a3010e1c9c2a182810852130a043c429010d026e17287bc810f08b400d80870502026a043c05f00ae005464893df013a0084043409d845a05a409f8c91220e55ac00a84a30e4e001c2a3808722da147429084a1029e3494361409b81d2355204cc3230b0e10ac1dc86b9070d023600384a880bf006c02f84a3097e023404c8329075e07e416a8097065a1d5a04cc05f0946023425f8099013619dc46a87bf065a05e48d980148137202404b81c103d202b404e804d036a026c55d409d8b022e3404dc32d2489026600d82810121023600d808d0b2e026404d8a4d0f9a328411081b528420134538409b8b2e138c04d822125f2037430c96d68137138c303859b0d0a0cbc30c917e8133165c1a28217193250ec32987a90c322362046c1f9011a4c3c41588610a920ed41008460811b10c419183f70d0a0cbca77405f800e006c25482db121a0a04046809109ca017c15883af05ee038416a83610156025c09b832d0711017e02f832d11aa202455d4091824a142202fc71d09ca472c929805f1056235408693f2811b0a0448692f309c620ac3cd808d1cca024404ac3e30127181c4048a0c812305ac218834504d5023648692f310561e6c3bd8829229620b440c883509c61cac2cb85990b260384048808d0c22185435586752a4e18f423d80930aee10c419a83970a06091c241813b015609cc0be8263012a3baa049d3c9021a47bc0b540918b2e1a1435184310f421182046d4d925ee165c1a2832f08610216171801480f30d24008406f8852119a033c05d09ea2664044957a800f0ef400d849d000e127c07d8429054a11dc140806724da35dc4168829105e1ecc8a5875f00de284c404850a80df01bc4048079143901be466857713f65404122806f0c0d01e640493fb010a06d2033c39703f20c8c1c983f7195620a48a5880113f6540413b9295048a10c411f806f28da0492003c49f00ce001c3d1406f80ba222c1a48294800f036c04b80e110121c7427281c1110a1dd405480a7000e04241de8281112a225c39a4067893e127400d82811f5e01bc033810d08d61c748e5882d10521dc48a5880100f2357400a406f893e085c140801b1f5e1c64037810d09ca21e441688290ee2452c400862b00f241e41d8407989ca3ebc140807920f2232a03ccfaf08ee0ef440485b50852220c05a8b5b083101be7d781f9036a20243de82eb0f8d019e0fc81b510121ee202fc4e500cd01561e3880901b5012602e92b1005e006c147842904da015402f8f23093a012448a801908ae2a0c0fc871d0a0a310441785b310ae5ab45f7405f8036011c0e482252a7221ac0718725027e13bc22a8a82808f006cb76804680ab00b48048f4f074e4042024c01b1e461274ac680190092309c03840498036033418e84d509de01245558a82809307e492e8af31755006600c80da808f245402483632842034a00dc05500f20a043f4805500f208a465d8b3b0de2011c0ea801b014635e402f404780ba07ec0c2818705be0944023857480ab0d1c02a80578502559202ac28100aa005403c802f00ba015c006803f05e2022c03780e10abe52dc0d3406f801a196c12b405780aa005403c806f03a2015c043c03f00f70174039836d056a392c768825f1dd1017e077805e80af01bc0e8834727be32447d78057095101be02b834706f201e4114806f00f613a40438701083a0b7c42a965e810f34bc0ab407b80de01e4071822905b2080c62980371b2901be03c805701c6017e023803e80af0ef48838055068e0de403c82291e4657949a7952705b64f7c02b805f006e031202fc1bf099230da02bc015243a13bc68e8a831b823b1c60c954d00e6056202ac379005e0a042a18055085213fa02ac02f0b3a0032017c055005e026c28984ac80ab3254198805d051e0084a4e404d806a5b148cb805e807b0064037803d009a0dd201ec03d00f60064147803500aa025c0434055807a01ec026801900de0a3c01a84290e3a13740f58a5724362eaa01ec07b009a0064037871d02a62454147803504da017404883310142017c5d78bb31176) (ReplayFast.packedGroup 6 0x2832023c04115d1010e14783b900a2010c023956b01ca2872028c043002a014406c8147003e0ee44d08a1d02160a241294051809a012c5628051192a2872028c9a100a20052026c01f051d011600f804300822b1c15895ed13460dd492e82e9155e0ce435b8a1e8043005408582f10099007e00f8041036a008450f801b008a268c08b8014808b010400f804500ea2abc024c2e5002900860218041003e0ac4aa8882f0ebe20ac3bd88a71152025c27290df038232d49298113021a042405380a9063a268c0108734803f0054021801f05e2325402480518216013603a802900c101261788397049628440058074803f010c024801f0a2656bc1cb8a0d009a285caa8882d10d206d430e937100c62844505800b221d01361cb83091f5e28444f98a0a8093010c024956b2b5e0c7402681b4809f0e740bb8ab4809b46cc8dd81e9073a025c0e04049819e06d2021c72f008222dc0da80150086568c4504043802a0174021888b069203f4ab588cd067e0342021c8ef064e46ec64a88cc80830104397828f0746165c34f805d002a186c1a0804301f22332021c01b226d010602083b9044200342cb83b9088610a456b4041851e0104021804780a6006c0b7404580a63242021c043002a186c00f815f1ae5007e00f81b48087105c00a82f10682513c0da40418a9228741cb8221036a1864271859701b900f6648910f00530054014805302ce0aec0058037220e4b0ca16939901463554097851d0a3e481401e8041036604f2020c07f239e030c145840f09aa003401f80b105ca02e451d9253101500f621194a28053002c014402f8cb60032013c035051d008611683bd2a0a0ef421b83bd0282014c116837b0de20084a89803721ed0086029822d0846355200cc00500b600c2005c00b000e0a3c0178019006600b40218021008a0ef4020803d237201dc0134041851e00cc010865b008e3e5c02040479d0e3974745853102710066021802f000e011402e80191fba113400884d5063a10540208981096601c422c8050803300bc0228007008e0c7401780070082011400c828f00460084024824504c61e7c4188019007a55440704049851e09fc052803f0382067a023c067002a0ccc19f803d1305010e00380450086003c2548faf005e017c033828f0046008488383c9148e2bdc95a8064808700bc00383571f2e019a017c007051e008402184ef0016011c030802d005e01741de8049093a2aac02685430aa25acc31c84c50cca09ec63b8574809b196c883805d2562407c2bd81228093441c003828f0042002c0238061005a00bc022826d00ba0ef431a822708ee0f4402490832c360c14b6687dd0d4a3d22021c007008e00b41478021005e002c02e83bd03ba00548838351007e0f4413d8c07049a518498993690086533c01e807a8087002c003804700c200b4147802100ba0ef432d882300864ac402481391e91011e0038045051e008400c800b00ba0134629842900fa01b402383d72b6a4974046404d800e01141478019005e002c13683bd09aa0054037804f0a860b5c69481e503de0bf4026406f851e0064017831d00de01368ee804c80df3ebc07784a928c25acc326934f1101013600a84b31a0e2fb455f400380060eea005c007051e00840229399006e0134043806f037207140e884290146011c6a3831700ba00546ca8081017a002a037c08700de001c022828f0042013400c803700ba10a403e804707ae497416e808d8caa1d54259408780de001c1478021009a00dc022826d00ba00b4043807d25864e0461d851f007e10a42df408783a200147a283ff0a2d01be026806d000e011414781c5006e01bc13c8d9480df001c026802f00da028c0dc831d062501b60038045051e008400c802f00ba10a403e801507ae0ccc1a08bb50eaa0bfa026c037000e4e641478021008a0174026806d006615d413c8045000e08c4529406d808a017400890e107a204a2026d437006e0a3c1ab80f1069e01b4aaf4045800e0a3c0378045014600dc0b3804d010e015c036880d03fa1692043c045014601bc003831d010e291a026c045014601bc003804104c20c7402680878fd62bd2022c007051e01bc01184a3008a150c0438088809b375c147804d0642508424d40898bd618c2043c007094601bc022805f0a8646f404386c701124c9c8d34089800e01bc1478023198a09fc010805d232e01f2043c00700de128c022828f00460f02033c04100ad017e147802306ae1b241e04057851e00840128e7a808b001c147806f1bae008424f84a302a60ef400a910700ce015c0208045004e143422b807280af0054199878b00be015a013c05d005a3a2c7438e5d004e14d47444027851e09b409c85b7004e039a037c007051e00843f483bd02a6128c0178053044a54e431a80e309aa0c741478021002a441c037802d007e518403d406f86d205c4930816c80cf0cfc028405fa92e298202bcdd714c2342c52d400780ce001c02f815300ae03dc1de8349005a00545ea806f007e0c1c883807b80c2046ca2e802700ba0c143f3875100f64fbc7a9407b80c2046c2378194800f017c1168057000e006cad7806706f201ec27a8193010e0594637808921d234d413c87b12839022605180878036015c02f95af00f613d45ea80730ce619a2039c01500e6441c1b682b51dce))) (q (ReplayFast.packedGroup 6 0x5c002800d0023004400a4009800a003400a861b0032002405c91070e8e464c8494019800a003400a80090023045c07040098d3e022c00a800d0c36007c2af80110dce5aaa002c0030036003432d801f015600540078009000a08b400c81212ad656bc01b804d002e0e4461082e50ad50066001801b003e0024002800f001a005400b82211c5200f41c840179012007a005c2e300e900060a9800100050026055800d10121c6491580b8800b036c00780548007017401682150012009c001917105f205bc8839399000a438493b884d234e291c012801c800b005488380092c6200bc0024009842a0054016809f220e002c013800300ea23ec0cf80090b2e0d0400c400ba20e00b404f82150cf204cc8c0802700060f541cd80750a8608ec00b939928c6441c01981dd2c221354ada800b21b633ea004c03101b2002408f403185365ba2005c00b122a00fc02089c901b6038400280310852165c2ea85d3007227bc0648c6080831894396403f80323cb44e4403584da024200fc035003d00ce019801e807709b40494025804a007a01cc069003d00de1368432805f40ec222905e803b00147fd84451fdd000e0058003026601d400e80d911f6003c08f401d802a05bc17c92c30a42007408c91cf06d2003c5219626803b3ac40b7828f020e09fc5ed863a8007002c1a88357051e441c18e82f907aa0e6c00186792326150ca318013002e02ec0179461003a563438680750a1e163c214808f2ac21f6c2278c0709aa47748cc8654805f3aac33c802f25c2436a001c015220e0f541ab82f9051e17ac001946104f609e463c8039006e22ca01cc07300e9000e1a88357030e0a3cb62803911864b0c0e1851d00063ebc4e2803e80735b14883807515ee3ebc30494a9169d00be099918118ed00b6005802680470a0401740118e2e16d4679400f801e00ec0058097042600440118039003e0a3c95c804301ee1d64400808307364a542a48b8c80030a0400040238022003c01d800b077a025c02e819700820a3c011826d00663a2472e802d1d0e0f642978e7d0272151432d8089109d010601d800b001e025c0cb82810002007c0a99189273250dc33c884f00820ddc8c1892500b10106007803b0016025c0cb8e91068a41bc155957d0dc2305a007c041051e003c01d800b012e00e433c884f002a0044023840907d602b45704047802200ec0058041012e003c1478039220e0f541cd884f0cf2084c95d838317650046214803a80130104007803b0016025c0088009051e065c01c8057109e46240b781e08013065c02e80970076003c020908700121354008828f0016040c0238057109e0ce412983ea808f0b0c6c34041801e0174445803b0016025c109819700820c7400a86790502007c017815302164ae43ad877b035206c426a91c917ea29dc0958585172d0106007805d0012135439386d921c25524008888b0076002c04b819706f60a040f9801f05be01044278c170131003e01d800b012e4e640078281005e518c8c4400fa20e00ec005939902de025c1478039231203840078213032e0f54214839b2576274c19c805f00ad0116140801e8087025c10980ab257201ac3ac40419e32243c8fe80cc8077025c01a801f01563084006402f800200bc289822d001628cc0b74001800200be07080db1012007a000cf230002002c88782f9005e0c8c01d8390805f0004005816f27323c6402082ab005e0eba020c00b02de040c17c834509ce01042c381b10ef620ac98740418016443c2a483b10077012403a402f812e213a000c02f003e00ec02e83bd0016165c0b7880900ea3ddc71c80010196430201dc22d001605bc887917110120a4c1bd884d1a4d00be017801f0076002c0b782f9221e4e640de880901220a4c19691908077202446a402f805e002c17c8094805f328400fc28f008200ec00f83470692196c00a802f00a6287c38e8051001a002c4d195e518da042c57181cd155d00be00f8051005e010401d8347063a25ec20b928f01b500be01d804101ee0d1c17d831d054a00bc0da83bd02a61c4c00a84e3021e33fc30f832b230a04ac030882d25ee11d417187b30d02010c0058e5480871ff43ee82c502e60a82020c04300820114adb828e808b0114021869f008e010400a804b1976583402784490296105a027c3971432136468388cc805f00bc020404b80860054022804b13362a9c17181350eca06d2022c0430082153c1474043808e0a3c00f805300f232ec2a7871d116e287c4d18097036a13940868884803f007c0218044808f00ec1474045808a011a026c143033205a201dc063009a013c01d8051003e010a028c65b00b500ee64a805d01b6105c4bd8051065a00ec9294063809e0134031801b05f2036c20b89a30442165c0da8685065e50ca031c04f00c6036c20b89a3193225ea031c063001a3c8c02340638cb6007a029c65b0562003c006800b0cf1013e0a980510cb6013c0064051803e0144023404f809e001c099404f809e001c6368075010a2aba027c04d0082196c006800b0cf2184465681b4809b013c0268ab8809f0e74477805d00a62aec008800f009e0c74347954f09aa13c49298a0c80b73c8c006404f809e133c506404f80220c7402788ee80a700540298ab1066e08d48ee405391de0e7402992f90369014e18e83431976) (q (ReplayFast.packedGroup 4 0x3e172803d0761002e001800f0016325400c80748017003c03a800f001a000400a82f101b60be4006801f0022002c001400f8006006c014800d0cb6007c000800f0026006401180db045a55acad78037009a00946628a45004e00ac66988d28057573c00a402799a6202a012c0030036003400f80150b2200ec4f9859e8047000c00d8001001e004c00c800d054a00842a985908033000c006801f0002005417882e501b608b4ad7804d1016334c2cf40138006006c006801f002303d46698034801f003400a869f0682186c2cb800f0ade157c045400f8006006c005c00d0002005417882e501b600f41f1859e800b0bc400940018006001400380150002045c0094001800600040028007002a002c0094001800600440078001000a001c00c8c95055631b4170401d800e01d200bc1530027008c00140118006202402240018d3e001400b80130002000c003801080271a7c00280010006011400b80e1043200541a08005002646140fc40138d3e000c003910701fe0e6c0098527085220a46c280b28027000c395802b2bca19e48c9801307090066001832318da0e4200bc0030b2e0014003800980ba01d47bb91071c72073c8484005800600140068015001e002400b8019045a007464a95af009a01d41728390803b003c17c83288033) (ReplayFast.packedGroup 3 0x180010016001c004800d000a0ed2006c0030012002c0038001002e00442c48074800b001403a40098006002c004801d000b002c00280148013000c005800700ea002c00b80030016001c000801501b60b8c022871d0012165c0078c95001a441c1ea839b1d5a20bc4028133252a10a443f401198da000a007c0030016001c000867718da1a72006c0030016001c000859f18da166a005c0030016003400080150022045c03a800f01b50046001800d0016196c00f8001002a00a400d83f70042036c11680110b920ebcab595af006e11840268cc5076229140154011800600540058001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36586 : (runProg 6 (evenMask 217) (s36586,get4 s36586 0) p36586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7644 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z5050,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5850 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7747,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5177 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6121 u92 92),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3125 63),(R Z6976 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨Z1468,(R (R Z5525 u90 90) u106 106),Z1468,Z1468⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6448,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7119,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4909,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5662,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6682 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,Z7412,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3737,(R (R Z7678 u44 44) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5102 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z2009 104),(R Z5958 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,(R Z6844 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z291 102),(R Z4341 u106 106),(R (R Z7788 u44 44) u116 116),(R u102 Z291 102)⟩,⟨Z1261,(R Z5429 u90 90),Z1261,Z1261⟩,⟨Z2278,(R Z6236 u83 83),Z2278,Z2278⟩,⟨Z3182,Z6997,Z3182,Z3182⟩⟩,⟨⟨Z485,(R Z4823 u90 90),Z485,Z485⟩,⟨(R u22 Z1502 22),(R Z5548 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2527 113),(R Z6488 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7158 u44 44),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z688,Z4964,Z688,Z688⟩,⟨Z1783,(R Z5710 u106 106),Z1783,Z1783⟩,⟨(R u102 Z2787 102),(R Z6718 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3536,(R Z7450 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,Z7695,(R u1 Z90 1)⟩,⟨(R Z940 u20 20),Z5124,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2093,(R Z6016 u68 68),Z2093,Z2093⟩,⟨(R u63 Z3024 63),(R Z6880 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4583,(R (R Z7846 u44 44) u116 116),(R u79 Z344 79)⟩,⟨Z1304,(R Z5457 u106 106),Z1304,Z1304⟩,⟨Z2326,(R Z6288 u83 83),Z2326,Z2326⟩,⟨Z3212,(R (R Z7056 u83 83) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z543 79),Z4849,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1518 22),(R Z5579 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2575 113),Z6536,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z7321 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z708,(R Z4984 u106 106),Z708,Z708⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u127 Z2840 127),(R Z6742 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3586,(R Z7576 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z7726 u44 44),(R Z164 u20 20)⟩,⟨(R u22 Z1096 22),Z5146,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2143,Z6068,Z2143,Z2143⟩,⟨Z3084,(R Z6922 u83 83),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z408 1),Z4748,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R Z5493 u106 106),Z1395,Z1395⟩,⟨Z2358,(R Z6340 u116 116),Z2358,Z2358⟩,⟨Z3229,Z7101,Z3229,Z3229⟩⟩,⟨⟨(R Z588 u44 44),(R Z4883 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5630,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,Z6608,Z2668,Z2668⟩,⟨Z3397,(R Z7351 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),(R Z5014 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),Z5786,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6791 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3635,(R Z7618 u44 44),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R (R Z7649 u92 92) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R Z5088 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5856,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,Z7757,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5185,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R Z6980 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z466,(R Z4806 u106 106),Z466,Z466⟩,⟨Z1479,(R Z5531 u90 90),Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z6456 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7127,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4914 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5671,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6692 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R (R Z7429 u44 44) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R Z7682 u92 92) u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z5107 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5970 u68 68),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2990,(R (R Z6851 u44 44) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z305 15),Z4367,(R Z7794 u116 116),(R u15 Z305 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5435,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6248 u83 83) u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3194,(R Z7006 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z507 u106 106),Z4828,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1506,(R Z5561 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6494,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7163 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,(R Z4968 u90 90),Z692,Z692⟩,⟨Z1797,Z5716,Z1797,Z1797⟩,⟨(R u102 Z2796 102),(R Z6722 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3543,(R Z7474 u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,Z7703,(R u1 Z101 1)⟩,⟨(R u22 Z1026 22),Z5128,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2105,(R Z6026 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R Z6885 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,(R Z4665 u106 106),(R Z7850 u116 116),Z354⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2340,(R Z6302 u92 92),Z2340,Z2340⟩,⟨Z3216,(R Z7064 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z551 79),Z4854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R Z5586 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2595 49),(R Z6552 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R (R Z7334 u83 83) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z712,Z4991,Z712,Z712⟩,⟨(R (R Z1843 u40 40) u44 44),Z5745,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6746 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,Z7584,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7730 u116 116),Z194⟩,⟨(R (R u22 Z1100 22) u24 24),Z5152,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2153,(R Z6082 u44 44),Z2153,Z2153⟩,⟨Z3093,(R Z6934 u92 92),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z423 1),(R Z4754 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1401,Z5508,Z1401,Z1401⟩,⟨Z2367,(R Z6404 u92 92),Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z7105,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4888 u106 106),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u20 20),(R Z6620 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3418,(R (R Z7359 u83 83) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R Z5029 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R Z5818 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6808 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3642,(R Z7626 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7657 u92 92) u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z5092,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨Z2965,(R Z6833 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z250 22),Z4005,(R Z7761 u44 44),(R u22 Z250 22)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2230,(R Z6150 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z6987 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z476,(R Z4813 u90 90),Z476,Z476⟩,⟨Z1491,(R Z5536 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2516 49),(R (R Z6473 u44 44) u92 92),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),(R Z7132 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4919,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1734 u38 38),(R Z5690 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u22 Z2757 22),(R Z6702 u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3500,(R Z7433 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R (R Z7686 u92 92) u116 116),(R u65 Z66 65)⟩,⟨(R Z810 u112 112),(R Z5112 u90 90),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5984 u68 68) u92 92),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z6869 u44 44) u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4411 u90 90),(R (R Z7834 u44 44) u116 116),(R u15 Z315 15)⟩,⟨Z1289,Z5443,Z1289,Z1289⟩,⟨Z2300,(R Z6256 u83 83),Z2300,Z2300⟩,⟨Z3198,(R (R Z7028 u44 44) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4836,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1510,(R (R Z5566 u90 90) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6512,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7167 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4973 u90 90),Z696,Z696⟩,⟨Z1809,Z5729,Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R (R Z6728 u68 68) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3561,(R Z7487 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R Z7718 u44 44),(R u65 Z129 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5136,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2125,(R Z6040 u83 83),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6891,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4738,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1364,Z5471,Z1364,Z1364⟩,⟨Z2345,Z6316,Z2345,Z2345⟩,⟨Z3221,Z7069,Z3221,Z3221⟩⟩,⟨⟨Z562,(R Z4861 u106 106),Z562,Z562⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5601 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6564,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R (R Z7341 u83 83) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z716,Z5002,Z716,Z716⟩,⟨(R u104 Z1849 104),Z5752,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2859,(R (R Z6777 u68 68) u83 83),Z2859,Z2859⟩,⟨Z3615,Z7588,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3864,Z7735,(R u1 Z207 1)⟩,⟨Z1148,(R Z5165 u106 106),Z1148,Z1148⟩,⟨(R Z2157 u44 44),(R Z6092 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3109,(R Z6959 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),Z4758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z5515 u90 90),Z1410,Z1410⟩,⟨Z2384,Z6412,Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z7110 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4896,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1629,Z5651,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R Z7366 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R Z5036 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5835,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2920 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3654,(R Z7635 u92 92),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7666 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z5097,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5938,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2977,(R Z6837 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u22 Z264 22),(R Z4093 u106 106),Z7765,(R u22 Z264 22)⟩,⟨Z1256,(R Z5423 u90 90),Z1256,Z1256⟩,⟨Z2240,(R Z6160 u116 116),Z2240,Z2240⟩,⟨(R u127 Z3165 127),Z6992,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R Z4818 u90 90),Z481,Z481⟩,⟨Z1497,(R Z5541 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2522 49),(R Z6480 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7136,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z676,Z4954,Z676,Z676⟩,⟨(R Z1762 u106 106),Z5705,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u22 Z2771 22),Z6710,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3527,Z7443,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7691,(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5116,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2083,(R Z6000 u68 68),Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6876 u44 44) u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4515,Z7839,(R u79 Z331 79)⟩,⟨Z1295,Z5452,Z1295,Z1295⟩,⟨Z2312,(R (R Z6276 u44 44) u83 83),Z2312,Z2312⟩,⟨Z3203,(R Z7034 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z524 15),(R Z4842 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1514 22),(R (R Z5571 u90 90) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2549 49),(R Z6522 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z7171 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z704,(R Z4978 u90 90),Z704,Z704⟩,⟨Z1815,(R Z5733 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R (R Z6736 u68 68) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R Z7570 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z154,Z3830,Z7722,Z154⟩,⟨(R Z1075 u81 81),(R Z5141 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2134 u106 106),(R Z6056 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6900,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),Z4743,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5488 u106 106),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u48 Z2351 48),(R Z6330 u44 44),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,Z7078,Z3225,Z3225⟩⟩,⟨⟨Z573,Z4866,Z573,Z573⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨Z3392,(R Z7347 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z720,Z5007,Z720,Z720⟩,⟨Z1885,(R Z5772 u106 106),Z1885,Z1885⟩,⟨(R Z2881 u24 24),(R Z6784 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3619,(R Z7594 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z7740,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z5172 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2203,(R Z6106 u83 83),Z2203,Z2203⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6968 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4765,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),(R Z5520 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4903,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),(R Z5656 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2719 49),(R Z6674 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R (R Z7391 u44 44) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),(R Z5041 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),(R Z5842 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2930 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3665,(R (R Z7640 u92 92) u116 116),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R Z7646 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z5054,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5851 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7754 u44 44),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5178,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6124 u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),(R (R Z6977 u44 44) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4801,Z459,Z459⟩,⟨Z1470,(R Z5527 u90 90),Z1470,Z1470⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6450 u92 92),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3258 127),(R Z7123 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4910,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6684 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,(R Z7423 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R (R Z7679 u44 44) u92 92) u116 116),Z35⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5103 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 Z2010 104),(R Z5960 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,(R (R Z6845 u68 68) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R Z294 u86 86),Z4361,(R Z7790 u44 44),(R Z294 u86 86)⟩,⟨Z1273,(R Z5430 u90 90),Z1273,Z1273⟩,⟨Z2288,(R Z6242 u83 83),Z2288,Z2288⟩,⟨Z3186,(R Z6998 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z486,(R Z4824 u90 90),Z486,Z486⟩,⟨Z1503,(R Z5549 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6489 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z7159,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4965,Z689,Z689⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨Z2790,(R (R Z6719 u68 68) u92 92),Z2790,Z2790⟩,⟨Z3538,Z7451,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7696,(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z5125,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,(R (R Z6020 u68 68) u116 116),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4621 u106 106),(R (R Z7847 u44 44) u116 116),(R u79 Z346 79)⟩,⟨Z1307,Z5461,Z1307,Z1307⟩,⟨Z2327,(R Z6290 u83 83),Z2327,Z2327⟩,⟨Z3213,(R Z7057 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z544 79),Z4851,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1519,(R Z5580 u90 90),Z1519,Z1519⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6538,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3326,(R Z7331 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z709,Z4988,Z709,Z709⟩,⟨Z1828,Z5740,Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R (R Z6743 u44 44) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,(R Z7577 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3848,(R Z7727 u116 116),(R Z165 u20 20)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z5147,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2144,Z6072,Z2144,Z2144⟩,⟨Z3086,(R Z6923 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),Z4749,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1397,Z5498,Z1397,Z1397⟩,⟨(R u48 Z2360 48),Z6342,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3232 63),(R Z7102 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4884 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5633 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6610 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3399,(R Z7352 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z5018,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),Z5787,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6792 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3637,(R Z7620 u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R Z7650 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z5089,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1967 102),Z5861,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2956 113),(R Z6829 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3884,Z7758,Z244⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5186,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R u127 Z3151 127),(R Z6981 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z471,Z4810,Z471,Z471⟩,⟨Z1480,(R Z5532 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z6460 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7128,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4915,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5680 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6694,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R Z7430 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7683 u92 92),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),(R (R Z5108 u90 90) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5980 u68 68),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2991,(R Z6852 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z308 15),(R Z4377 u90 90),(R Z7795 u116 116),(R u15 Z308 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5436 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2293 u112 112),(R Z6250 u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3195,(R Z7022 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4830,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1507,(R Z5563 u90 90),Z1507,Z1507⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6496,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3297 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z693,(R Z4969 u90 90),Z693,Z693⟩,⟨Z1799,(R Z5725 u106 106),Z1799,Z1799⟩,⟨(R Z2801 u86 86),(R Z6725 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3553,(R (R Z7480 u44 44) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,Z7704,(R u1 Z103 1)⟩,⟨(R u22 Z1027 22),Z5130,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2107,(R Z6028 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z6888,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,Z4733,Z7851,Z364⟩,⟨Z1343,(R Z5466 u106 106),Z1343,Z1343⟩,⟨Z2342,(R Z6304 u92 92),Z2342,Z2342⟩,⟨Z3218,(R (R Z7065 u83 83) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),Z4856,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z5596,Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z4995 u106 106),Z713,Z713⟩,⟨(R (R Z1844 u40 40) u44 44),Z5746,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6747 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,(R Z7585 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,(R Z7731 u116 116),(R u1 Z200 1)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5154,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2154,(R Z6084 u44 44),Z2154,Z2154⟩,⟨(R Z3094 u44 44),Z6936,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4755,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,(R Z5510 u90 90),Z1404,Z1404⟩,⟨(R Z2373 u38 38),Z6406,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3241 63),Z7106,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z613 u68 68),Z4891,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1606,Z5640,Z1606,Z1606⟩,⟨(R Z2673 u20 20),Z6628,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3420,(R Z7360 u83 83),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),Z5031,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5820 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6809 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3644,Z7628,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z7659 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z5094,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1989,Z5882,Z1989,Z1989⟩,⟨Z2966,(R (R Z6834 u44 44) u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u22 Z255 22),Z4007,(R Z7762 u44 44),(R u22 Z255 22)⟩,⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨Z2235,(R Z6152 u44 44),Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R Z6989 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z477,(R Z4814 u90 90),Z477,Z477⟩,⟨Z1494,(R Z5537 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2517 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7133,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4920,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),(R Z5691 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u22 Z2762 22),(R Z6704 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3503,Z7434,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3763,(R Z7687 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5113 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5986 u68 68),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z3013 u90 90),(R Z6870 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4416 u90 90),(R Z7835 u44 44),(R u15 Z318 15)⟩,⟨Z1291,(R Z5447 u106 106),Z1291,Z1291⟩,⟨Z2302,(R Z6260 u83 83),Z2302,Z2302⟩,⟨Z3199,(R Z7030 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z512,Z4837,Z512,Z512⟩,⟨(R u22 Z1511 22),(R (R Z5567 u90 90) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2544 49),(R Z6514 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7168,Z3318,Z3318⟩⟩,⟨⟨Z697,(R Z4974 u90 90),Z697,Z697⟩,⟨Z1812,Z5730,Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z6729 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,Z7488,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3827,Z7719,(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5137,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2130 u106 106),Z6052,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6895,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4739,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1366,Z5472,Z1366,Z1366⟩,⟨Z2347,Z6320,Z2347,Z2347⟩,⟨Z3222,(R Z7070 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z565,Z4862,Z565,Z565⟩,⟨(R Z1550 u86 86),Z5603,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R (R Z7342 u83 83) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z717,Z5004,Z717,Z717⟩,⟨(R u104 Z1855 104),(R Z5761 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2860,(R (R Z6781 u68 68) u92 92),Z2860,Z2860⟩,⟨Z3616,Z7589,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3866,(R Z7736 u44 44),(R u1 Z211 1)⟩,⟨(R Z1150 u24 24),Z5166,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2159 u44 44),Z6096,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3118 u116 116),Z6960,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5516 u90 90),Z1413,Z1413⟩,⟨(R u102 Z2394 102),Z6428,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R Z7112 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4897,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1630 u24 24),Z5652,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6664 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,(R Z7387 u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),(R Z5037 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5837,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6816 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3656,(R Z7637 u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R (R Z7673 u44 44) u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z5099,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2004 104),(R Z5942 u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,(R Z6838 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z269 u38 38),Z4145,(R Z7766 u116 116),(R Z269 u38 38)⟩,⟨Z1257,(R (R Z5424 u90 90) u106 106),Z1257,Z1257⟩,⟨Z2241,Z6164,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z6993,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z482,(R (R Z4819 u90 90) u106 106),Z482,Z482⟩,⟨Z1499,(R Z5543 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7140 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4955,Z682,Z682⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6712,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3528,Z7444,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3769,(R Z7692 u44 44),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5117,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2084,(R Z6008 u68 68),Z2084,Z2084⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6877 u44 44) u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4521,(R Z7841 u116 116),(R u79 Z340 79)⟩,⟨Z1298,Z5453,Z1298,Z1298⟩,⟨Z2313,(R Z6280 u83 83),Z2313,Z2313⟩,⟨Z3208,(R Z7035 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z525 15),Z4846,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u22 Z1515 22),(R Z5572 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2572 113),(R Z6524 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R (R Z7295 u83 83) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z705,Z4980,Z705,Z705⟩,⟨Z1817,(R Z5735 u106 106),Z1817,Z1817⟩,⟨Z2829,(R Z6737 u68 68),Z2829,Z2829⟩,⟨Z3579,(R (R Z7573 u44 44) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3831,(R Z7723 u44 44),Z159⟩,⟨(R u22 Z1084 22),Z5142,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2135,Z6060,Z2135,Z2135⟩,⟨Z3071,(R Z6919 u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4744 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5489 u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2352 48),Z6334,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R Z7095 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z576,Z4867,Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5610 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2653,Z6588,Z2653,Z2653⟩,⟨Z3393,(R (R Z7348 u44 44) u83 83),Z3393,Z3393⟩⟩,⟨⟨Z721,Z5009,Z721,Z721⟩,⟨Z1886,(R Z5773 u106 106),Z1886,Z1886⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6788 u44 44) u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3620,Z7595,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,Z7742,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z5173 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2204,(R Z6108 u83 83),Z2204,Z2204⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6971 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4766,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5521 u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6440 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7116 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4906,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u92 92),Z5658,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2727 113),(R Z6676 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R Z7393 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z5042,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1958 102),(R Z5844 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3666,(R Z7641 u92 92),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R Z7647 u44 44) u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z5055,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5852 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,Z7755,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5180,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2217,Z6128,Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z6978 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,Z4802,Z463,Z463⟩,⟨Z1471,(R Z5529 u90 90),Z1471,Z1471⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6452 u92 92),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R Z7125 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4911,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6686 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3462,(R Z7424 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R (R Z7680 u44 44) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R Z5104 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2015,(R (R Z5966 u68 68) u83 83),Z2015,Z2015⟩,⟨Z2988,(R Z6846 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z300,Z4363,(R Z7791 u116 116),Z300⟩,⟨Z1274,Z5431,Z1274,Z1274⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6244 u83 83),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3188,Z6999,Z3188,Z3188⟩⟩,⟨⟨Z496,(R Z4825 u90 90),Z496,Z496⟩,⟨Z1504,(R Z5550 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6490 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7160 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R Z4966 u90 90),Z690,Z690⟩,⟨Z1789,Z5714,Z1789,Z1789⟩,⟨(R u102 Z2791 102),(R Z6720 u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3540,Z7452,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7700 u44 44),(R u1 Z92 1)⟩,⟨Z1023,Z5126,Z1023,Z1023⟩,⟨Z2096,(R Z6022 u68 68),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4651 u106 106),(R Z7848 u44 44),Z349⟩,⟨(R Z1313 u18 18),Z5462,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2328,(R Z6292 u83 83),Z2328,Z2328⟩,⟨Z3214,(R Z7058 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z545 79),(R Z4852 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1520 22),(R Z5584 u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6540,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3327,(R (R Z7332 u83 83) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z710,Z4989,Z710,Z710⟩,⟨Z1834,Z5742,Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z6744 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,Z7578,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,Z7728,(R Z166 u20 20)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z5150 u106 106),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2145,Z6078,Z2145,Z2145⟩,⟨Z3089,(R (R Z6927 u44 44) u83 83),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),Z4750,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z5506,Z1398,Z1398⟩,⟨(R u48 Z2361 48),Z6348,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3234 63),Z7103,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z595,(R Z4886 u106 106),Z595,Z595⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),(R Z6612 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3412,(R Z7356 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),Z5019,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),Z5788,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6806 u68 68) u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3639,Z7622,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7651 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z5090,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),Z5866,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2958 113),(R Z6830 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3885,(R Z7759 u44 44),Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5190,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2224,Z6140,Z2224,Z2224⟩,⟨(R u127 Z3152 127),Z6982,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z472,Z4811,Z472,Z472⟩,⟨Z1481,(R Z5534 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z6464 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7129,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4916,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,⟨Z3467,(R (R Z7431 u92 92) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7684 u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z790 79),(R Z5109 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5981 u68 68) u92 92),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2992,(R Z6854 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),(R Z4379 u90 90),Z7813,(R u15 Z309 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5441,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6252 u83 83),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3196,Z7026,Z3196,Z3196⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4831 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u22 Z1508 22),(R Z5564 u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,Z6500,Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z7165 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z694,(R Z4971 u90 90),Z694,Z694⟩,⟨Z1800,Z5726,Z1800,Z1800⟩,⟨Z2806,(R (R Z6726 u44 44) u68 68),Z2806,Z2806⟩,⟨Z3559,Z7484,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R Z7709 u116 116),(R u1 Z104 1)⟩,⟨Z1063,(R Z5131 u106 106),Z1063,Z1063⟩,⟨Z2108,Z6032,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z6889 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4736,(R Z7852 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1349,Z5468,Z1349,Z1349⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨Z3219,(R Z7066 u83 83),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),Z4857,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,Z5598,Z1542,Z1542⟩,⟨(R u49 Z2598 49),(R Z6558 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,(R (R Z7339 u83 83) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z714,Z4999,Z714,Z714⟩,⟨(R u104 Z1845 104),Z5750,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,Z7586,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3862,Z7732,(R u1 Z201 1)⟩,⟨Z1129,Z5155,Z1129,Z1129⟩,⟨Z2155,Z6088,Z2155,Z2155⟩,⟨(R Z3096 u44 44),(R Z6943 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4756,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R Z5511 u90 90),Z1406,Z1406⟩,⟨(R u102 Z2382 102),Z6408,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7107 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4892,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1619,Z5646,Z1619,Z1619⟩,⟨Z2700,(R Z6654 u44 44),Z2700,Z2700⟩,⟨Z3432,(R Z7361 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z738 15),Z5034,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1923,(R Z5821 u106 106),Z1923,Z1923⟩,⟨Z2912,(R Z6812 u68 68),Z2912,Z2912⟩,⟨Z3649,(R Z7631 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7662 u44 44) u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z5095 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1990,(R Z5890 u83 83),Z1990,Z1990⟩,⟨Z2971,(R Z6835 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u22 Z259 22),Z4061,(R Z7763 u116 116),(R u22 Z259 22)⟩,⟨Z1241,(R Z5420 u90 90),Z1241,Z1241⟩,⟨Z2236,Z6156,Z2236,Z2236⟩,⟨(R u127 Z3163 127),Z6990,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z478,(R Z4815 u90 90),Z478,Z478⟩,⟨Z1495,(R Z5539 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R Z7134 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R Z4952 u90 90),Z669,Z669⟩,⟨Z1736,(R Z5692 u106 106),Z1736,Z1736⟩,⟨(R u22 Z2766 22),(R Z6706 u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3505,Z7440,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7688,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5990 u68 68),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6873 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4423,(R Z7836 u44 44),(R u15 Z320 15)⟩,⟨Z1292,Z5449,Z1292,Z1292⟩,⟨Z2303,(R Z6264 u83 83),Z2303,Z2303⟩,⟨Z3200,(R Z7031 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4838,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,(R (R Z5569 u90 90) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2546 49),Z6520,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7169,Z3319,Z3319⟩⟩,⟨⟨Z702,(R Z4976 u90 90),Z702,Z702⟩,⟨Z1813,Z5731,Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R Z6730 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7567 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R Z7720 u116 116),Z146⟩,⟨(R (R Z1072 u81 81) u86 86),Z5138,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2131 u106 106),(R Z6053 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6896 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4740,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1367,(R Z5481 u106 106),Z1367,Z1367⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨Z3223,Z7071,Z3223,Z3223⟩⟩,⟨⟨Z567,Z4863,Z567,Z567⟩,⟨(R (R Z1551 u86 86) u90 90),Z5605,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,(R Z7343 u83 83),Z3376,Z3376⟩⟩,⟨⟨Z718,(R Z5005 u106 106),Z718,Z718⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5769 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2870,(R Z6782 u68 68),Z2870,Z2870⟩,⟨Z3617,Z7591,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3868,Z7737,(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),Z5169,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2162 u44 44),Z6098,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6961,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4761 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1415 u20 20),(R Z5518 u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6430 u44 44),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨(R Z1631 u24 24),Z5653,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),Z6668,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3437,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z5039 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5838 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6817 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,(R (R Z7638 u44 44) u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7674 u92 92),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5100,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2006 104),(R Z5954 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2981,(R Z6842 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u102 Z282 102),Z4147,(R Z7767 u116 116),(R u102 Z282 102)⟩,⟨Z1259,(R Z5426 u90 90),Z1259,Z1259⟩,⟨Z2276,Z6168,Z2276,Z2276⟩,⟨Z3175,Z6995,Z3175,Z3175⟩⟩,⟨⟨Z483,(R Z4820 u90 90),Z483,Z483⟩,⟨Z1500,(R (R Z5544 u90 90) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7141,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z684,(R Z4959 u106 106),Z684,Z684⟩,⟨Z1770,Z5707,Z1770,Z1770⟩,⟨Z2781,(R Z6713 u68 68),Z2781,Z2781⟩,⟨Z3531,Z7447,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z7693,Z88⟩,⟨Z937,(R Z5120 u106 106),Z937,Z937⟩,⟨Z2087,(R (R Z6010 u44 44) u68 68),Z2087,Z2087⟩,⟨Z3018,(R (R Z6878 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4523,(R (R Z7843 u44 44) u116 116),(R u79 Z341 79)⟩,⟨Z1300,Z5454,Z1300,Z1300⟩,⟨(R Z2318 u47 47),(R (R Z6284 u83 83) u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3209,Z7036,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),Z4847,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z5574 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6528,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3323,(R Z7296 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z706,Z4981,Z706,Z706⟩,⟨Z1818,(R Z5736 u106 106),Z1818,Z1818⟩,⟨(R u127 Z2834 127),(R Z6738 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3581,(R Z7574 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R (R Z7724 u44 44) u116 116),(R Z162 u20 20)⟩,⟨(R u22 Z1085 22),Z5143,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2141,Z6062,Z2141,Z2141⟩,⟨Z3073,(R (R Z6920 u83 83) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4745,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1390 u92 92),(R Z5491 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2354,Z6336,Z2354,Z2354⟩,⟨Z3227,Z7096,Z3227,Z3227⟩⟩,⟨⟨Z579,(R Z4876 u106 106),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5614,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R Z6592 u116 116),Z2658,Z2658⟩,⟨Z3394,(R Z7349 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z722,Z5010,Z722,Z722⟩,⟨(R Z1892 u38 38),Z5776,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6789 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3632,Z7596,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R Z7745 u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),(R Z5175 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6972 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z5522 u90 90),Z1452,Z1452⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6442,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7117 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4907 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z6678 u44 44) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,(R Z7394 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),Z5044,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1959 102),(R Z5845 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2940 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3668,(R Z7642 u92 92),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7648 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z5056,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5855,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R Z7756 u116 116),(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),Z5181,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨(R u63 Z3136 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z465,Z4803,Z465,Z465⟩,⟨Z1478,(R Z5530 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6454 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7126,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4913,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5669,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6688 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,(R Z7426 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7681 u44 44) u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z5105 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R (R Z5968 u68 68) u83 83),Z2029,Z2029⟩,⟨Z2989,(R Z6847 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z302 15),Z4365,Z7793,(R u15 Z302 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5432,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6246 u83 83) u92 92),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3191,Z7000,Z3191,Z3191⟩⟩,⟨⟨(R Z506 u90 90),Z4827,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u22 Z1505 22),(R (R Z5559 u90 90) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2531 113),(R Z6492 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z7162,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,(R Z4967 u90 90),Z691,Z691⟩,⟨Z1796,Z5715,Z1796,Z1796⟩,⟨(R u102 Z2793 102),(R Z6721 u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3542,(R Z7458 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R Z7702 u116 116),(R u1 Z100 1)⟩,⟨(R u22 Z1025 22),Z5127,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2099,(R Z6024 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R Z6883 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R Z4653 u106 106),(R Z7849 u116 116),Z353⟩,⟨(R Z1314 u18 18),Z5463,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2339,(R Z6301 u92 92),Z2339,Z2339⟩,⟨Z3215,(R Z7062 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4853,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,(R Z5585 u90 90),Z1529,Z1529⟩,⟨Z2594,Z6548,Z2594,Z2594⟩,⟨Z3328,(R (R Z7333 u83 83) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z711,Z4990,Z711,Z711⟩,⟨(R (R Z1839 u40 40) u44 44),Z5744,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R (R Z6745 u68 68) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3593,(R Z7583 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3858,Z7729,(R Z167 u20 20)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5151,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R Z3092 u44 44),(R Z6931 u83 83),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4753,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z5507,Z1400,Z1400⟩,⟨(R u48 Z2364 48),(R Z6401 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3237 63),(R Z7104 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z604,(R Z4887 u106 106),Z604,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),Z6616,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3417,(R (R Z7357 u44 44) u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),Z5020,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),(R Z5817 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2900 88),(R Z6807 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3641,(R (R Z7624 u44 44) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R (R Z7655 u44 44) u92 92),(R u1 Z15 1)⟩,⟨Z758,Z5091,Z758,Z758⟩,⟨(R u102 Z1975 102),Z5868,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2961,(R Z6831 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z249,Z3886,(R (R Z7760 u44 44) u116 116),Z249⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5191,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z6986,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z475,Z4812,Z475,Z475⟩,⟨Z1482,(R (R Z5535 u90 90) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6472 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7131,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4918,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1733 u38 38),(R Z5688 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,Z6700,Z2753,Z2753⟩,⟨Z3498,(R Z7432 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R (R Z7685 u92 92) u116 116),(R u1 Z44 1)⟩,⟨(R u79 Z792 79),(R Z5110 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2062 104),(R (R Z5982 u68 68) u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3002,(R Z6855 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),(R Z4409 u90 90),(R Z7833 u44 44),(R u15 Z314 15)⟩,⟨(R Z1287 u81 81),Z5442,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,(R Z6254 u83 83),Z2295,Z2295⟩,⟨Z3197,(R Z7027 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4835,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u22 Z1509 22),(R Z5565 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2542 49),Z6504,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u112 112),(R Z7166 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z695,(R (R Z4972 u90 90) u106 106),Z695,Z695⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨(R u63 Z2808 63),(R Z6727 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3560,(R Z7486 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7710,(R u65 Z127 65)⟩,⟨Z1064,Z5135,Z1064,Z1064⟩,⟨Z2121,(R Z6038 u83 83),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z6890,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4737 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,Z5470,Z1355,Z1355⟩,⟨Z2344,Z6312,Z2344,Z2344⟩,⟨Z3220,(R Z7067 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),Z4858,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5600,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2607 49),(R Z6560 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z715,Z5001,Z715,Z715⟩,⟨Z1846,Z5751,Z1846,Z1846⟩,⟨Z2855,(R (R Z6768 u68 68) u83 83),Z2855,Z2855⟩,⟨Z3614,Z7587,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3863,Z7733,(R u1 Z206 1)⟩,⟨Z1141,Z5156,Z1141,Z1141⟩,⟨Z2156,(R Z6090 u116 116),Z2156,Z2156⟩,⟨Z3100,Z6945,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),Z4757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z5514 u90 90) u106 106),Z1407,Z1407⟩,⟨(R u102 Z2383 102),Z6410,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),(R Z7108 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4893,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z1628 u24 24),Z5650,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6656 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3433,(R (R Z7365 u44 44) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5035,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5822 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2914 49),(R (R Z6813 u44 44) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3651,(R Z7633 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7663 u92 92),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5096,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5930,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2972,(R (R Z6836 u68 68) u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u22 Z261 22),Z4063,Z7764,(R u22 Z261 22)⟩,⟨Z1254,(R Z5421 u90 90),Z1254,Z1254⟩,⟨Z2238,(R Z6158 u116 116),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z6991,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z480,(R Z4816 u90 90),Z480,Z480⟩,⟨Z1496,(R Z5540 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2520 49),(R Z6478 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3269 63),Z7135,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4953,Z671,Z671⟩,⟨(R Z1737 u38 38),Z5700,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2768 22),(R Z6708 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3506,(R Z7441 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3765,Z7689,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5115,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5992 u68 68),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z6875 u44 44) u68 68) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4513,(R Z7837 u116 116),(R u79 Z328 79)⟩,⟨Z1294,Z5451,Z1294,Z1294⟩,⟨Z2304,(R Z6272 u83 83),Z2304,Z2304⟩,⟨Z3201,Z7032,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),Z4839,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R (R Z5570 u90 90) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2547 49),(R Z6521 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7170 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z703,(R Z4977 u90 90),Z703,Z703⟩,⟨Z1814,(R Z5732 u106 106),Z1814,Z1814⟩,⟨(R u63 Z2821 63),(R Z6735 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3575,(R Z7568 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3829,Z7721,Z152⟩,⟨(R (R Z1074 u81 81) u86 86),Z5140,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2133 u106 106),(R Z6054 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6898 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4741,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1383,Z5486,Z1383,Z1383⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,Z7072,Z3224,Z3224⟩⟩,⟨⟨Z568,Z4865,Z568,Z568⟩,⟨(R (R Z1552 u86 86) u90 90),Z5606,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6572,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3380,(R Z7344 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z719,Z5006,Z719,Z719⟩,⟨Z1871,(R Z5771 u106 106),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z6783 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3618,(R Z7592 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3873,Z7739,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),Z5171,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z6100,Z2189,Z2189⟩,⟨(R Z3120 u92 92),(R Z6966 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1416 u20 20),(R Z5519 u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7114 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4902,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1646 88),Z5655,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2717 49),Z6672,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3439,(R (R Z7390 u44 44) u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z745 79),(R Z5040 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1955 102),(R Z5840 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2929 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3663,(R Z7639 u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7677 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z5101,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2007 104),(R Z5956 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2984,(R (R Z6843 u44 44) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u102 Z288 102),Z4331,Z7768,(R u102 Z288 102)⟩,⟨Z1260,(R Z5428 u90 90),Z1260,Z1260⟩,⟨Z2277,(R Z6234 u83 83),Z2277,Z2277⟩,⟨Z3177,(R Z6996 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z484,(R Z4821 u90 90),Z484,Z484⟩,⟨Z1501,(R Z5546 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z6486 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7142 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,Z4963,Z686,Z686⟩,⟨Z1782,Z5709,Z1782,Z1782⟩,⟨(R u102 Z2782 102),(R Z6716 u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3533,(R Z7448 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R Z7694 u116 116),(R u1 Z89 1)⟩,⟨(R Z938 u20 20),Z5121,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2089,(R (R Z6012 u44 44) u68 68),Z2089,Z2089⟩,⟨(R u63 Z3019 63),(R Z6879 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4581,(R Z7845 u44 44),(R u79 Z343 79)⟩,⟨Z1301,Z5456,Z1301,Z1301⟩,⟨(R Z2319 u47 47),(R Z6286 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3210,(R Z7055 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z539 79),Z4848,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1517 22),(R Z5578 u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6532,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3324,(R (R Z7320 u83 83) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z707,Z4983,Z707,Z707⟩,⟨Z1821,(R Z5737 u106 106),Z1821,Z1821⟩,⟨(R u127 Z2837 127),(R Z6739 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3585,(R (R Z7575 u92 92) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z163,Z3842,(R Z7725 u44 44),Z163⟩,⟨(R u22 Z1086 22),Z5145,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2142,Z6064,Z2142,Z2142⟩,⟨Z3082,(R Z6921 u83 83),Z3082,Z3082⟩⟩,⟨⟨Z406,Z4746,Z406,Z406⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5492 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2355,(R Z6338 u116 116),Z2355,Z2355⟩,⟨Z3228,Z7097,Z3228,Z3228⟩⟩,⟨⟨(R Z587 u44 44),Z4881,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6596,Z2664,Z2664⟩,⟨Z3395,(R (R Z7350 u83 83) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z723,Z5011,Z723,Z723⟩,⟨(R Z1893 u38 38),Z5781,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6790 u68 68) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3633,(R Z7602 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7746,(R u65 Z227 65)⟩,⟨(R Z1181 u83 83),(R Z5176 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6120,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3124,(R Z6974 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4799 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z5524 u90 90),Z1455,Z1455⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6444,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7118,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4908,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5661,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,(R Z7411 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),Z5048,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5846 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2943 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3670,(R Z7643 u92 92),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36586 ok36586)
