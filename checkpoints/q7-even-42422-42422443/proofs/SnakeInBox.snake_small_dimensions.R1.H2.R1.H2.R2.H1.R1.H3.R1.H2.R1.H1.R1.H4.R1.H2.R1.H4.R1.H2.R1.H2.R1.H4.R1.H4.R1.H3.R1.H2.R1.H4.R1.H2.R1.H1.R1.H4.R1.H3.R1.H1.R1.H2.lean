import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s15829 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13825212494) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 81370840072212) (lf 16040452267) (lf 16040452267)) (lf 7315742795) (lf 3514795)) (node (node (lf 9887580933094851559428) (lf 105012756250636) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824091) (lf 828760199379959850) (lf 12550824091) (lf 12550824091)) (lf 16846315699) (lf 107212853395484)) (node (node (lf 5838675991) (lf 122607895920682) (lf 5838675991) (lf 5838675991)) (lf 981897982089117834) (lf 974959) (lf 79171280355344)) (node (node (lf 8191210140627507527822) (lf 990868890009567240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 139103053766813) (lf 3195173) (lf 927837185984806952))) (node (node (node (lf 872488965) (lf 113256140816462) (lf 872488965) (lf 872488965)) (node (lf 63225610002451) (lf 1098959680724041748) (lf 63225610002451) (lf 63225610002451)) (lf 8389501035) (lf 3539313)) (node (node (lf 7600842263877932630150) (lf 105013293121556) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105565599989916) (lf 1098976173398458418) (lf 105565599989916) (lf 105565599989916)) (lf 8121147495) (lf 981891933230809140)) (node (node (lf 6107389979) (lf 1062972119552196658) (lf 6107389979) (lf 6107389979)) (lf 63228026216531) (lf 8658067569) (lf 6442778648)) (node (node (lf 319523) (lf 91264028819464) (lf 319523) (lf 319523)) (lf 843877) (lf 3359031) (lf 786472))) (node (node (node (lf 4764803079) (lf 14965850175) (lf 4764803079) (lf 4764803079)) (node (lf 1387172460461588500) (lf 101167015542820) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 16175194287) (lf 3441021)) (node (node (lf 5570207763) (lf 122607492284452) (lf 5570207763) (lf 5570207763)) (lf 175930450911294) (lf 8389615675) (lf 16107724912)) (node (node (lf 10478164982626875818004) (lf 12818645060) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 65426781003847) (lf 3293443) (lf 16912449560)) (node (node (lf 127005875364007) (lf 120953259130888) (lf 127005875364007) (lf 127005875364007)) (lf 1892547) (lf 3260741) (lf 95665565466670))) (node (node (node (lf 5033271307) (lf 14965833736) (lf 5033271307) (lf 5033271307)) (node (lf 100617327796375) (lf 129749620391972) (lf 100617327796375) (lf 100617327796375)) (lf 2105585) (lf 1135014318145765392)) (node (node (lf 15944596496403) (lf 860285396503117862) (lf 15944596496403) (lf 15944596496403)) (lf 1459221259480481796) (lf 14020102025499227619420) (lf 702640713149677584)) (node (node (lf 516123) (lf 1099000918181838922) (lf 516123) (lf 516123)) (lf 104576584825607806998102042) (lf 3293461) (lf 810733700605444124)) (node (node (lf 837765199679471754) (lf 765688909446594572) (lf 837765199679471754) (lf 837765199679471754)) (lf 16376496357) (lf 3359063) (lf 100062001283126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 786518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 9002758786880050085908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7181262891) (lf 3309923)) (node (node (lf 85771571798154) (lf 1004413776973873164) (lf 85771571798154) (lf 85771571798154)) (node (lf 16845856923) (lf 909828291207708714) (lf 16845856923) (lf 16845856923)) (lf 66528306159669) (lf 1135014318951071772)) (node (node (lf 12282159239) (lf 1004418177033715754) (lf 12282159239) (lf 12282159239)) (lf 1695823) (lf 2105583) (lf 85764591550488)) (node (node (lf 6509830173) (lf 801722100888010760) (lf 6509830173) (lf 6509830173)) (lf 794719) (lf 3162407) (lf 1080962874132037672))) (node (node (node (lf 1409392645) (lf 1135020364117311566) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319406406267060242) (lf 765703198936973348) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1135039063399416036) (lf 3309941)) (node (node (lf 10035172900632860393480) (lf 1004413777510744084) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138551351476380) (lf 129754720993348) (lf 138551351476380) (lf 138551351476380)) (lf 16577880247) (lf 13087752250)) (node (node (lf 14698127515) (lf 122609103994954) (lf 14698127515) (lf 14698127515)) (lf 12470512451469747699730) (lf 8658034785) (lf 98962489376792)) (node (node (lf 1400995) (lf 990885382684229640) (lf 1400995) (lf 1400995)) (lf 843843) (lf 3391803) (lf 113256140750888))) (node (node (node (lf 11208351879) (lf 14966128703) (lf 11208351879) (lf 11208351879)) (node (lf 12148170901) (lf 1062947375842476068) (lf 12148170901) (lf 12148170901)) (lf 62129856946281) (lf 3383707)) (node (node (lf 5570453523) (lf 12818366500) (lf 5570453523) (lf 5570453523)) (lf 17248559289) (lf 16980599019) (lf 138551552344150)) (node (node (lf 14832345243) (lf 134155384815684) (lf 14832345243) (lf 14832345243)) (lf 12618104422856248672278) (lf 3178761) (lf 119854821228568)) (node (node (lf 1035927981061849222) (lf 9002677717688710758412) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8929278100447367282850) (lf 3260743) (lf 12080300084))) (node (node (node (lf 5033517067) (lf 122609103093768) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 120953259130916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986896979) (lf 1335320)) (node (node (lf 10182728842672787832836) (lf 122606687125542) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 47834057990151) (lf 16980599005) (lf 79171279978512)) (node (node (lf 86441664369572614215221262) (lf 1099000918718709842) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 9224371956933029609626) (lf 3424537) (lf 9298023790048298139676)) (node (node (lf 8633913991695749628042) (lf 909828289194442764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7047274567) (lf 3359067) (lf 131953878499386)))) (node (node (node (node (lf 1597573) (lf 14630715482) (lf 1597573) (lf 1597573)) (node (lf 16174817425) (lf 801722102096216084) (lf 16174817425) (lf 16174817425)) (lf 15906726059) (lf 3244397)) (node (node (lf 5301723147) (lf 122604942589964) (lf 5301723147) (lf 5301723147)) (node (lf 16980123835) (lf 1062950678538584106) (lf 16980123835) (lf 16980123835)) (lf 13724936103172250681444) (lf 13087211560)) (node (node (lf 10330320810210796666888) (lf 122607895986226) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12322920488879339945998) (lf 2056415) (lf 927827290380009496)) (node (node (lf 4362346513) (lf 97859890610184) (lf 4362346513) (lf 4362346513)) (lf 1827035) (lf 3457325) (lf 102261024309288))) (node (node (node (lf 4630683653) (lf 131949449314400) (lf 4630683653) (lf 4630683653)) (node (lf 8929061900174174208146) (lf 91264163037220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 138554573168868) (lf 3449251)) (node (node (lf 1224996691971768328) (lf 1062972117538930708) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516151) (lf 1099008063799459948) (lf 516151) (lf 516151)) (lf 70926621122665) (lf 13087801408)) (node (node (lf 8043618171440365453450) (lf 129757338861676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1810643) (lf 8657838145) (lf 12885426200)) (node (node (lf 88255274414891845003001860) (lf 1098976173398310920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 942115) (lf 3408193) (lf 131948912312360))) (node (node (node (lf 22541666164741) (lf 14965571592) (lf 22541666164741) (lf 22541666164741)) (node (lf 1499191) (lf 111063023042596) (lf 1499191) (lf 1499191)) (lf 1657386792662171752) (lf 107212852977692)) (node (node (lf 14161191059) (lf 122609640030244) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 16846119099) (lf 13087211616)) (node (node (lf 10537312397) (lf 14966128710) (lf 10537312397) (lf 10537312397)) (lf 67626206978131) (lf 3326217) (lf 810733698323644444)) (node (node (lf 57727112241161) (lf 76972793561100) (lf 57727112241161) (lf 57727112241161)) (lf 7047258149) (lf 3293515) (lf 12080578612))) (node (node (node (lf 13624254603) (lf 129757338238984) (lf 13624254603) (lf 13624254603)) (node (lf 105565532897460) (lf 765703200816054310) (lf 105565532897460) (lf 105565532897460)) (lf 7718199347) (lf 119859854393368)) (node (node (lf 10182836931263069331460) (lf 1004418176765280294) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 58829979639883) (lf 16980549869) (lf 810727103535677456)) (node (node (lf 1826977) (lf 129755190755432) (lf 1826977) (lf 1826977)) (lf 53332555816989) (lf 3490077) (lf 10469769244)) (node (node (lf 7315169293) (lf 1062950676525318156) (lf 7315169293) (lf 7315169293)) (lf 135255904018598) (lf 3244381) (lf 12885688384)))) (node (node (node (node (lf 1204363) (lf 16912449632) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 990893083024130068) (lf 131954281660560) (lf 131954281660560)) (lf 16846250155) (lf 3441009)) (node (node (lf 13892722831) (lf 860278798225293332) (lf 13892722831) (lf 13892722831)) (node (lf 12953493661) (lf 990893085037396018) (lf 12953493661) (lf 12953493661)) (lf 16980549813) (lf 13087653934)) (node (node (lf 1261025489527668744) (lf 1004418177570586674) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1695889) (lf 1958111) (lf 98959536488472)) (node (node (lf 12953329821) (lf 129749620129800) (lf 12953329821) (lf 12953329821)) (lf 1585320401457348640) (lf 3277107) (lf 105559559241768))) (node (node (node (lf 1105927) (lf 14965792804) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 101166478606372) (lf 64324987412517) (lf 64324987412517)) (lf 7584211023) (lf 3219847)) (node (node (lf 1187981) (lf 122606686879780) (lf 1187981) (lf 1187981)) (node (lf 1564855) (lf 1099008059235991620) (lf 1564855) (lf 1564855)) (lf 1693423836756623464) (lf 786467)) (node (node (lf 51129505521685) (lf 111055641018431) (lf 51129505521685) (lf 51129505521685)) (lf 2007261) (lf 3162371) (lf 14630469656)) (node (node (lf 56628003282983) (lf 129754720993288) (lf 56628003282983) (lf 56628003282983)) (lf 1990885) (lf 3547567) (lf 113261375242286))) (node (node (node (lf 9740061028098951421956) (lf 122606955347976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101717107957911) (lf 129754720993316) (lf 101717107957911) (lf 101717107957911)) (lf 16175194349) (lf 878300893047848976)) (node (node (lf 14161240211) (lf 129755190755364) (lf 14161240211) (lf 14161240211)) (lf 1663171) (lf 70926889558109) (lf 810727101253746704)) (node (node (lf 270351) (lf 1004418179181199434) (lf 270351) (lf 270351)) (lf 50033349713947) (lf 3457297) (lf 85768349745180)) (node (node (lf 3154468875) (lf 747674508655378444) (lf 3154468875) (lf 3154468875)) (lf 7852564549) (lf 3162451) (lf 1080962874132398132))) (node (node (node (lf 13624500363) (lf 1004393985764278284) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 1062950678270148646) (lf 1531963) (lf 1531963)) (lf 16443662515) (lf 878300893853155356)) (node (node (lf 810733704834072708) (lf 1098983323579875366) (lf 810733704834072708) (lf 810733704834072708)) (lf 12175328513094792527882) (lf 1056891) (lf 105562780467216)) (node (node (lf 1826971) (lf 76968229961736) (lf 1826971) (lf 1826971)) (lf 1567305453124927516) (lf 3473695) (lf 927827290917290012)) (node (node (lf 11142328850567594852366) (lf 747678904554389524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 13282196226605860044900) (lf 3408225) (lf 9298086860234290741312))))) (node (node (node (node (node (lf 155655) (lf 131955220676686) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 1062930883167944724) (lf 11745419407) (lf 11745419407)) (lf 7315742763) (lf 3539297)) (node (node (lf 702640716170477700) (lf 122604942295052) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16845856947) (lf 9002812842170206535722) (lf 16845856947) (lf 16845856947)) (lf 16309182643) (lf 981891931620196380)) (node (node (lf 5838659603) (lf 105014769516586) (lf 5838659603) (lf 5838659603)) (lf 1053955576127045770) (lf 115457138689183988937637950) (lf 1080943082923098128)) (node (node (lf 2214830105) (lf 76972793364488) (lf 2214830105) (lf 2214830105)) (lf 16980353181) (lf 3260709) (lf 1135002771930857512))) (node (node (node (lf 1409359877) (lf 981897974907617358) (lf 1409359877) (lf 1409359877)) (node (lf 63225878437907) (lf 1098959680724058132) (lf 63225878437907) (lf 63225878437907)) (lf 8389533805) (lf 3178869)) (node (node (lf 1187857) (lf 122605479165972) (lf 1187857) (lf 1187857)) (node (lf 138551351525556) (lf 1098976173398474802) (lf 138551351525556) (lf 138551351525556)) (lf 8121147479) (lf 107214464090164)) (node (node (lf 10537361555) (lf 1099000916571226162) (lf 10537361555) (lf 10537361555)) (lf 50033618214931) (lf 8658067553) (lf 11677319192)) (node (node (lf 352291) (lf 990883183660941320) (lf 352291) (lf 352291)) (lf 942181) (lf 3424567) (lf 16107044904))) (node (node (node (lf 2617368583) (lf 122609103093823) (lf 2617368583) (lf 2617368583)) (node (lf 12416622771) (lf 97861098684452) (lf 12416622771) (lf 12416622771)) (lf 16040714415) (lf 3473789)) (node (node (lf 5570224147) (lf 14966784036) (lf 5570224147) (lf 5570224147)) (lf 1441222253865320480) (lf 8255266907) (lf 1597560)) (node (node (lf 10478164982626875817996) (lf 14966128708) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 47834326425623) (lf 3318163) (lf 981897974504865816)) (node (node (lf 819750800901554310) (lf 129749620686856) (lf 819750800901554310) (lf 819750800901554310)) (lf 1990891) (lf 3293509) (lf 102266661453876))) (node (node (node (lf 2885804043) (lf 12818366472) (lf 2885804043) (lf 2885804043)) (node (lf 135801968418983) (lf 134148203773988) (lf 135801968418983) (lf 135801968418983)) (lf 1990771) (lf 107212852920344)) (node (node (lf 29139004497941) (lf 1004400584578973734) (lf 29139004497941) (lf 29139004497941)) (lf 1459221259480481796) (lf 14020102025499227553884) (lf 810727101253877776)) (node (node (lf 188431) (lf 1004423677276291154) (lf 188431) (lf 188431)) (lf 9224371956933029675210) (lf 3326229) (lf 810733701276532764)) (node (node (lf 1053944579064422562) (lf 828760197366693900) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1892455) (lf 3424599) (lf 100063611977782)))) (node (node (node (node (lf 1106053) (lf 16912449622) (lf 1106053) (lf 1106053)) (node (lf 12953444497) (lf 828755799856988180) (lf 12953444497) (lf 12953444497)) (lf 16040960235) (lf 3342691)) (node (node (lf 85771571798148) (lf 1004418175020449804) (lf 85771571798148) (lf 85771571798148)) (node (lf 9224227823600260169882) (lf 945857088226738218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68727597867109) (lf 107214463729704)) (node (node (lf 100065692762246) (lf 1004423674591936554) (lf 100065692762246) (lf 100065692762246)) (lf 61028197556295) (lf 2105567) (lf 810733698323546136)) (node (node (lf 2214797329) (lf 101165002031112) (lf 2214797329) (lf 2214797329)) (lf 778331) (lf 3326247) (lf 1135006070465789992))) (node (node (node (lf 2483134469) (lf 119853210615894) (lf 2483134469) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 801731996492808228) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 131957302051044) (lf 3252619)) (node (node (lf 1224988445433233416) (lf 1004418175557320724) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564735) (lf 120958627938396) (lf 1564735) (lf 1564735)) (lf 16577781943) (lf 981891933633462330)) (node (node (lf 14698111123) (lf 122609640865874) (lf 14698111123) (lf 14698111123)) (lf 12470512453668770955282) (lf 8658034753) (lf 1080962874132037656)) (node (node (lf 1466531) (lf 93465468026888) (lf 1466531) (lf 1466531)) (lf 843811) (lf 3522875) (lf 1135020364117164072))) (node (node (node (lf 11208417415) (lf 122604941836296) (lf 11208417415) (lf 11208417415)) (node (lf 16443154611) (lf 1098976173398310948) (lf 16443154611) (lf 16443154611)) (lf 70926084186217) (lf 3441023)) (node (node (lf 10134659219) (lf 14965850148) (lf 10134659219) (lf 10134659219)) (lf 1581217) (lf 16980599003) (lf 119859854442586)) (node (node (lf 10805813397) (lf 122609103093830) (lf 10805813397) (lf 10805813397)) (lf 12618104422856248573974) (lf 3211529) (lf 1135026961187029016)) (node (node (lf 8486322024707295297670) (lf 747674506507878412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1876069) (lf 3293511) (lf 119858847760436))) (node (node (node (lf 9597722763) (lf 122609640030216) (lf 9597722763) (lf 9597722763)) (node (lf 106115288719541) (lf 129749620686884) (lf 106115288719541) (lf 106115288719541)) (lf 7986896947) (lf 1597464)) (node (node (lf 10182836931263069331474) (lf 122606687141926) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12027736546106338197510) (lf 17249050869) (lf 79172890591248)) (node (node (lf 1319067) (lf 122610311299164) (lf 1319067) (lf 1319067)) (lf 9224371956382669815962) (lf 3473689) (lf 113260167282716)) (node (node (lf 2885984269) (lf 945857086213472268) (lf 2885984269) (lf 2885984269)) (lf 7047274535) (lf 3440987) (lf 1135009369001033786)))) (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (node (lf 12886327440) (lf 801722102230433812) (lf 12886327440) (lf 12886327440)) (lf 16040943819) (lf 3285391)) (node (node (lf 5301723143) (lf 1062972117002059788) (lf 5301723143) (lf 5301723143)) (node (lf 12550840477) (lf 1098979475557613610) (lf 12550840477) (lf 12550840477)) (lf 13724918087124272316468) (lf 138551552344104)) (node (node (lf 1261025489527685140) (lf 122607492431922) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16040714443) (lf 2056383) (lf 981870486713761816)) (node (node (lf 6509830161) (lf 12348325896) (lf 6509830161) (lf 6509830161)) (lf 1827023) (lf 3359023) (lf 1135009369000722472))) (node (node (node (lf 4630814725) (lf 1135039055815114848) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 990883183660941348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1957999) (lf 3506553)) (node (node (lf 9731956877) (lf 1098983322371915796) (lf 9731956877) (lf 9731956877)) (node (lf 516143) (lf 111055641034820) (lf 516143) (lf 516143)) (lf 13872528070710259515496) (lf 13826023502)) (node (node (lf 1286173) (lf 134155385372788) (lf 1286173) (lf 1286173)) (lf 2007251) (lf 17249050865) (lf 105559559241752)) (node (node (lf 1368103) (lf 12348588040) (lf 1368103) (lf 1368103)) (lf 106994141370981130044981282) (lf 3440961) (lf 8053850152))) (node (node (node (lf 22541666230281) (lf 105014500835336) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512784544503578646) (lf 115461069619236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1657395039200723052) (lf 1597475)) (node (node (lf 12013723795) (lf 122610311200804) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 9298289549712696230074) (lf 138551552344160)) (node (node (lf 14832345229) (lf 129755190755398) (lf 14832345229) (lf 14832345229)) (lf 51133398278171) (lf 3244301) (lf 864776894657396764)) (node (node (lf 57727112224777) (lf 1098955282677268492) (lf 57727112224777) (lf 57727112224777)) (lf 7852630117) (lf 3359055) (lf 138550545711156))) (node (node (node (lf 11476787339) (lf 134155384815624) (lf 11476787339) (lf 11476787339)) (node (lf 12416630964) (lf 765703203097755686) (lf 12416630964) (lf 12416630964)) (lf 16577896691) (lf 13087211544)) (node (node (lf 10537312403) (lf 1004423674323501094) (lf 10537312403) (lf 10537312403)) (lf 50033081278475) (lf 16980549853) (lf 8043591143241168617488)) (node (node (lf 1269911) (lf 129757338239080) (lf 1269911) (lf 1269911)) (lf 68725718605853) (lf 3522845) (lf 131951865233436)) (node (node (lf 164929563033612) (lf 1098979473544347660) (lf 164929563033612) (lf 164929563033612)) (lf 66527500754985) (lf 3277149) (lf 131954281152576)))) (node (node (node (node (lf 1597579) (lf 16107110512) (lf 1597579) (lf 1597579)) (node (lf 131954281660560) (lf 101165002719252) (lf 131954281660560) (lf 131954281660560)) (lf 15772246187) (lf 3457393)) (node (node (lf 11745222795) (lf 1004396185324437524) (lf 11745222795) (lf 11745222795)) (node (lf 16980123829) (lf 101167015985202) (lf 16980123829) (lf 16980123829)) (lf 1135041812513980596) (lf 1080971124630487086)) (node (node (lf 1269787) (lf 1004423675128807474) (lf 1269787) (lf 1269787)) (lf 1974417) (lf 1958079) (lf 105557411561496)) (node (node (lf 12953329809) (lf 134148203511816) (lf 12953329809) (lf 12953329809)) (lf 12987084341976450695200) (lf 3309875) (lf 1080969471201902632))) (node (node (node (lf 1006706695) (lf 12818571300) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 93463052107812) (lf 64324987412501) (lf 64324987412501)) (lf 7584210991) (lf 3375485)) (node (node (lf 1319057) (lf 105014769303588) (lf 1319057) (lf 1319057)) (lf 1564847) (lf 1693423836756607080) (lf 1335392)) (node (node (lf 51129505521677) (lf 122609103093828) (lf 51129505521677) (lf 51129505521677)) (lf 1810581) (lf 3187075) (lf 786456)) (node (node (lf 88859811084653856798556166) (lf 134152767569928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1876163) (lf 3178821) (lf 11677728814))) (node (node (node (lf 1138699) (lf 122607492284424) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 134152767569956) (lf 101717107859607) (lf 101717107859607)) (lf 1974511) (lf 13087408144)) (node (node (lf 14161436819) (lf 129757338239012) (lf 14161436819) (lf 14161436819)) (lf 1728707) (lf 70926889492573) (lf 9663873040)) (node (node (lf 516129) (lf 1004423676739420234) (lf 516129) (lf 516129)) (lf 67626072694811) (lf 3490065) (lf 1080949679992406044)) (node (node (lf 7181033515) (lf 747674510937079820) (lf 7181033515) (lf 7181033515)) (lf 7852564517) (lf 3195219) (lf 102266795671606))) (node (node (node (lf 7453250302387237781643) (lf 1004396184787566604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104751532957909018) (lf 1062940778772873254) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16577880275) (lf 878304192388087836)) (node (node (lf 1237015) (lf 1099000915765919782) (lf 1237015) (lf 1237015)) (lf 12175328519691862294538) (lf 1056879) (lf 9664462864)) (node (node (lf 1237135) (lf 747674506507681800) (lf 1237135) (lf 1237135)) (lf 1567320846287716380) (lf 3490079) (lf 981870488727535644)) (node (node (lf 11142328850567594819598) (lf 101165002162196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13282160193960349040680) (lf 3440993) (lf 1135012667535917120))))) (node (node (node (node (node (lf 155659) (lf 13825409102) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 1098959680723779604) (lf 16040452263) (lf 16040452263)) (lf 7449960523) (lf 3162467)) (node (node (lf 702640716170477700) (lf 105012756267020) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550758555) (lf 101166478819370) (lf 12550758555) (lf 12550758555)) (lf 2007157) (lf 107212853477404)) (node (node (lf 5838921751) (lf 122606955561002) (lf 5838921751) (lf 5838921751)) (lf 1053962173196812426) (lf 2105595) (lf 79172891050000)) (node (node (lf 2214830097) (lf 1062926485121237000) (lf 2214830097) (lf 2214830097)) (lf 138553297944732) (lf 3309861) (lf 12080021544))) (node (node (node (lf 2483101701) (lf 981897976518230094) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 1098959680724336660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 13429788193594314408036) (lf 3195253)) (node (node (lf 9346855575561) (lf 105013293137940) (lf 9346855575561) (lf 9346855575561)) (node (lf 138551351525532) (lf 1098976173398753330) (lf 138551351525532) (lf 138551351525532)) (lf 8121147447) (lf 1080971125033140276)) (node (node (lf 10537361547) (lf 14966784068) (lf 10537361547) (lf 10537361547)) (lf 12470512453668972421186) (lf 8658067521) (lf 12080021528)) (node (node (lf 417827) (lf 1062940778772611080) (lf 417827) (lf 417827)) (lf 876647) (lf 3506487) (lf 983080))) (node (node (node (lf 4764917767) (lf 122609640030271) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740181) (lf 97861232902180) (lf 101716973740181) (lf 101716973740181)) (lf 8855513644349823500462) (lf 3539325)) (node (node (lf 3422773267) (lf 12818350116) (lf 3422773267) (lf 3422773267)) (lf 1441222253865320480) (lf 8255135803) (lf 1135020368882270286)) (node (node (lf 10537361557) (lf 129755190755396) (lf 10537361557) (lf 10537361557)) (lf 12618104422856248672326) (lf 3326211) (lf 113256140750872)) (node (node (lf 1035927981531652258) (lf 666609713080860684) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1925315) (lf 3342661) (lf 105565196386356))) (node (node (node (lf 5033287691) (lf 14965850120) (lf 5033287691) (lf 5033287691)) (node (lf 135801968320663) (lf 134148203790372) (lf 135801968320663) (lf 135801968320663)) (lf 7852679251) (lf 107214463729688)) (node (node (lf 29138736029701) (lf 105015709843494) (lf 29138736029701) (lf 29138736029701)) (lf 1459221259480481796) (lf 16980599029) (lf 819734300642836496)) (node (node (lf 516119) (lf 122609640210514) (lf 516119) (lf 516119)) (lf 8191345281055680184474) (lf 3375385) (lf 105563585773596)) (node (node (lf 1053937981793255562) (lf 9002812825677532119052) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 7449944167) (lf 3490135) (lf 105565599039546)))) (node (node (node (node (lf 1138821) (lf 14630518874) (lf 1138821) (lf 1138821)) (node (lf 16174817455) (lf 9002776801278559600660) (lf 16174817455) (lf 16174817455)) (lf 16846266603) (lf 3211625)) (node (node (lf 3154255887) (lf 1004423672578670604) (lf 3154255887) (lf 3154255887)) (node (lf 12953542837) (lf 990893084500525098) (lf 12953542837) (lf 12953542837)) (lf 68727597867061) (lf 1335336)) (node (node (lf 13745439023113) (lf 122606955855914) (lf 13745439023113) (lf 13745439023113)) (lf 43435743043599) (lf 2056439) (lf 864776894657298456)) (node (node (lf 4362346521) (lf 1098959680723648520) (lf 4362346521) (lf 4362346521)) (lf 778327) (lf 3375405) (lf 100062001020968))) (node (node (node (lf 4630618117) (lf 138546787385430) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 101166210138148) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 138554573168874) (lf 3375481)) (node (node (lf 1224996691971784716) (lf 1004423673115541524) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 532543) (lf 1098999267706437724) (lf 532543) (lf 532543)) (lf 135805928259766) (lf 1135014320964337722)) (node (node (lf 14698111115) (lf 122610311954524) (lf 14698111115) (lf 14698111115)) (lf 16309248211) (lf 8657969249) (lf 1135006070465789976)) (node (node (lf 3557105701) (lf 1062942977795899400) (lf 3557105701) (lf 3557105701)) (lf 942187) (lf 3350935) (lf 119853210615848))) (node (node (node (lf 91269532598407) (lf 122605478772744) (lf 91269532598407) (lf 91269532598407)) (node (lf 12416622741) (lf 12348588068) (lf 12416622741) (lf 12416622741)) (lf 13577380161132323242088) (lf 3473791)) (node (node (lf 10403094675) (lf 111063492804644) (lf 10403094675) (lf 10403094675)) (lf 2105537) (lf 16846315739) (lf 119859854639194)) (node (node (lf 10805813389) (lf 122609640030278) (lf 10805813389) (lf 10805813389)) (lf 1794139) (lf 3227913) (lf 8053850136)) (node (node (lf 22542605918217) (lf 101164465291276) (lf 22542605918217) (lf 22542605918217)) (lf 7852597349) (lf 3162443) (lf 12080382004))) (node (node (node (lf 10403029131) (lf 122610311200776) (lf 10403029131) (lf 10403029131)) (node (lf 105565532897460) (lf 134148204068900) (lf 105565532897460) (lf 105565532897460)) (lf 8255332435) (lf 10939449368)) (node (node (lf 10182836929063844724740) (lf 1004413778718703654) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12027736550504384708614) (lf 17249050861) (lf 1134986279256391696)) (node (node (lf 1319063) (lf 1062972122370768988) (lf 1319063) (lf 1319063)) (lf 1810525) (lf 3490073) (lf 10469687324)) (node (node (lf 7315218469) (lf 990893082487259148) (lf 7315218469) (lf 7315218469)) (lf 16040911015) (lf 3490139) (lf 113262583201856)))) (node (node (node (node (lf 1204359) (lf 16107044960) (lf 1204359) (lf 1204359)) (node (lf 16107700398) (lf 8707664924895688933396) (lf 16107700398) (lf 16107700398)) (lf 16040943787) (lf 3375473)) (node (node (lf 5301985295) (lf 1099000914021089292) (lf 5301985295) (lf 5301985295)) (node (lf 16980074677) (lf 1062942977796112426) (lf 16980074677) (lf 16980074677)) (lf 13724936101522781798452) (lf 878304193596047406)) (node (node (lf 1261021641035644936) (lf 122607492448306) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1071978770998050958) (lf 2023663) (lf 85768349646872)) (node (node (lf 6510092321) (lf 4563697672) (lf 6510092321) (lf 6510092321)) (lf 70925010313249) (lf 3506479) (lf 12885426216))) (node (node (node (lf 10000375941) (lf 138546787582048) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1062940778772611108) (lf 1482805) (lf 1482805)) (lf 7584211051) (lf 3539321)) (node (node (lf 1187983) (lf 1099000914557960212) (lf 1187983) (lf 1187983)) (node (lf 1581247) (lf 129749620686916) (lf 1581247) (lf 1581247)) (lf 13872528070710259515496) (lf 1597526)) (node (node (lf 51129237069845) (lf 12818366532) (lf 51129237069845) (lf 51129237069845)) (lf 1728661) (lf 17248952513) (lf 13825064984)) (node (node (lf 30239724216359) (lf 120958627840008) (lf 30239724216359) (lf 30239724216359)) (lf 1892581) (lf 3506497) (lf 138546787385384))) (node (node (node (lf 9740061023700435124228) (lf 122606686879752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503480342) (lf 120958627840036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1657395039200723048) (lf 138551552344099)) (node (node (lf 14161207443) (lf 12818645028) (lf 14161207443) (lf 14161207443)) (lf 614467) (lf 2072701) (lf 131954482544752)) (node (node (lf 8117288054694580748428) (lf 129757338239046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 67626206978123) (lf 3326221) (lf 10469310492)) (node (node (lf 1400875) (lf 6272640659568023879692) (lf 1400875) (lf 1400875)) (lf 7315693637) (lf 3490127) (lf 1080962874132316212))) (node (node (node (lf 11476885643) (lf 1004384090159480844) (lf 11476885643) (lf 11476885643)) (node (lf 12886417590) (lf 9002812839971183280166) (lf 12886417590) (lf 12886417590)) (lf 16846332147) (lf 138551552344088)) (node (node (lf 10537312389) (lf 105014501376038) (lf 10537312389) (lf 10537312389)) (lf 58829979607051) (lf 16980484317) (lf 810727104206766096)) (node (node (lf 1269903) (lf 134155384815720) (lf 1269903) (lf 1269903)) (lf 68725987057693) (lf 3359007) (lf 10469965852)) (node (node (lf 164933992218636) (lf 1062926485121695756) (lf 164933992218636) (lf 164933992218636)) (lf 66527500738601) (lf 3318163) (lf 12885884992)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (node (lf 16107700368) (lf 1062950677062189076) (lf 16107700368) (lf 16107700368)) (lf 9224444023324234301610) (lf 3482023)) (node (node (lf 11745222791) (lf 1004400583371014164) (lf 11745222791) (lf 11745222791)) (node (lf 16980123805) (lf 1062950679075455026) (lf 16980123805) (lf 16980123805)) (lf 2023543) (lf 1135014320159031342)) (node (node (lf 3959660571) (lf 122607492726834) (lf 3959660571) (lf 3959660571)) (lf 16107815056) (lf 9445859000902036996286) (lf 327704)) (node (node (lf 105563922071696) (lf 765703198936973320) (lf 105563922071696) (lf 105563922071696)) (lf 12987084341976450695200) (lf 3326259) (lf 13825065000))) (node (node (node (lf 1543577607) (lf 122606687084582) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 93465468026916) (lf 64324987297813) (lf 64324987297813)) (lf 7449960527) (lf 3391869)) (node (node (lf 1204243) (lf 122606955348004) (lf 1204243) (lf 1204243)) (lf 1581121) (lf 2056315) (lf 786499)) (node (node (lf 51129237020685) (lf 122609640030276) (lf 51129237020685) (lf 51129237020685)) (lf 2007189) (lf 3219847) (lf 16107044888)) (node (node (lf 88859811120682653817520134) (lf 4698177544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1925351) (lf 3195205) (lf 131953073193006))) (node (node (node (lf 1812045835) (lf 14966784008) (lf 1812045835) (lf 1812045835)) (node (lf 135802102669479) (lf 120952453627940) (lf 135802102669479) (lf 135802102669479)) (lf 17248952557) (lf 79171279937552)) (node (node (lf 7748434236364146507923) (lf 134155384815652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 178127595151426) (lf 68727329366109) (lf 6641530507245635469328)) (node (node (lf 221207) (lf 122609103339594) (lf 221207) (lf 221207)) (lf 104576584825608357357961242) (lf 3178773) (lf 1134992876326158364)) (node (node (lf 102816082649227) (lf 828755799320117260) (lf 102816082649227) (lf 102816082649227)) (lf 6778560549) (lf 3227987) (lf 12214599734))) (node (node (node (lf 1155085) (lf 1004400582834143244) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 990883184466690086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16577880243) (lf 13087506460)) (node (node (lf 1677910035) (lf 860285396771553322) (lf 1677910035) (lf 1677910035)) (lf 120410416439435) (lf 1007735) (lf 131951059927056)) (node (node (lf 1826967) (lf 765688905285599240) (lf 1826967) (lf 1826967)) (lf 16980353243) (lf 3522847) (lf 810743593928343592)) (node (node (lf 11745452199) (lf 81368424153108) (lf 11745452199) (lf 11745452199)) (lf 13282196222757368004648) (lf 3473761) (lf 9298239982621621616704))))) (node (node (node (node (node (lf 286739) (lf 14630469718) (lf 286739) (lf 286739)) (node (lf 131403384971431) (lf 828753600833699860) (lf 131403384971431) (lf 131403384971431)) (lf 8255266891) (lf 3260771)) (node (node (lf 79174300680324) (lf 122604942311436) (lf 79174300680324) (lf 79174300680324)) (node (lf 16845856939) (lf 101166478835754) (lf 16845856939) (lf 16845856939)) (lf 68727597867123) (lf 107212853674012)) (node (node (lf 12282159251) (lf 122606955577386) (lf 12282159251) (lf 12282159251)) (lf 8634058124478159274122) (lf 2105591) (lf 1134986279256850448)) (node (node (lf 4362346525) (lf 81366276538376) (lf 4362346525) (lf 4362346525)) (lf 1826911) (lf 3326245) (lf 98962489376808))) (node (node (node (lf 4630585349) (lf 113257751511118) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319405306755432466) (lf 9003074038853966594068) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1135039063399416036) (lf 3277173)) (node (node (lf 18143082815497) (lf 122605479182356) (lf 18143082815497) (lf 18143082815497)) (node (lf 138550948823196) (lf 9003074055346641010738) (lf 138550948823196) (lf 138550948823196)) (lf 7986667575) (lf 1135014320561684532)) (node (node (lf 12550643867) (lf 14966784070) (lf 12550643867) (lf 12550643867)) (lf 12470404365078690807826) (lf 8658034801) (lf 981883680853491736)) (node (node (lf 1368227) (lf 101166478606344) (lf 1368227) (lf 1368227)) (lf 942183) (lf 3359035) (lf 16912449576))) (node (node (node (lf 4765048839) (lf 122610311200831) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025331) (lf 97863514603556) (lf 134702591025331) (lf 134702591025331)) (lf 1974385) (lf 3359103)) (node (node (lf 5570256915) (lf 14965833764) (lf 5570256915) (lf 5570256915)) (lf 1581241) (lf 16980599027) (lf 119859854393430)) (node (node (lf 10537361549) (lf 129757338239044) (lf 10537361549) (lf 10537361549)) (lf 12617996332616565440534) (lf 3350935) (lf 119853210615832)) (node (node (lf 1035923583015338118) (lf 828743704692031500) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1990851) (lf 3162439) (lf 113261777895476))) (node (node (node (lf 5033385995) (lf 111063492804616) (lf 5033385995) (lf 5033385995)) (node (lf 9076653869361651925158) (lf 115455700910116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852679219) (lf 286744)) (node (node (lf 83417800140907063963435012) (lf 122607895887910) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 56630687948871) (lf 16980599021) (lf 9664004112)) (node (node (lf 516111) (lf 1062972121699680338) (lf 516111) (lf 516111)) (lf 9224371956933029675162) (lf 3408153) (lf 864776896805077020)) (node (node (lf 1053944578863022218) (lf 101164465553420) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7986815079) (lf 3539287) (lf 12483035194)))) (node (node (node (node (lf 1204357) (lf 131956025983066) (lf 1204357) (lf 1204357)) (node (lf 16174669969) (lf 828760197903564820) (lf 16174669969) (lf 16174669969)) (lf 15906726091) (lf 3309929)) (node (node (lf 5301739535) (lf 105012756545548) (lf 5301739535) (lf 5301739535)) (node (lf 12953542813) (lf 101166479114282) (lf 12953542813) (lf 12953542813)) (lf 66528306044981) (lf 5771911208)) (node (node (lf 18143619751945) (lf 1062972119015325738) (lf 18143619751945) (lf 18143619751945)) (lf 61028197556239) (lf 2056431) (lf 10469212184)) (node (node (lf 6509830169) (lf 93461307228168) (lf 6509830169) (lf 6509830169)) (lf 778319) (lf 3391789) (lf 12482723880))) (node (node (node (lf 2483200005) (lf 119854821277786) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 91264028819492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 138554371817700) (lf 3424633)) (node (node (lf 1224996691971784712) (lf 122605479460884) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516155) (lf 129754720993384) (lf 516155) (lf 516155)) (lf 66528440393833) (lf 12886237248)) (node (node (lf 14698373275) (lf 14966784104) (lf 14698373275) (lf 14698373275)) (lf 1089990970752647314) (lf 8657969217) (lf 12482723864)) (node (node (lf 6778331173) (lf 101167015542792) (lf 6778331173) (lf 6778331173)) (lf 876579) (lf 3375425) (lf 1135026961187029032))) (node (node (node (lf 22541666164743) (lf 12818087944) (lf 22541666164743) (lf 22541666164743)) (node (lf 16443187381) (lf 12348604452) (lf 16443187381) (lf 16443187381)) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 12013707411) (lf 122609103093796) (lf 12013707411) (lf 12013707411)) (lf 1597507) (lf 16846250203) (lf 1135026965952036954)) (node (node (lf 14832378013) (lf 122610311200838) (lf 14832378013) (lf 14832378013)) (lf 51133398278219) (lf 3293449) (lf 138546787385368)) (node (node (lf 57727112241189) (lf 76970377641996) (lf 57727112241189) (lf 57727112241189)) (lf 7047258181) (lf 3260747) (lf 131953475846196))) (node (node (node (lf 11476770955) (lf 129755190755336) (lf 11476770955) (lf 11476770955)) (node (lf 105565532897460) (lf 1099008059235991588) (lf 105565532897460) (lf 105565532897460)) (lf 8255332403) (lf 13086933016)) (node (node (lf 10182836931262867980292) (lf 945860936248999974) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1663051) (lf 17249050845) (lf 98965710602256)) (node (node (lf 1319055) (lf 1099000919389798492) (lf 1319055) (lf 1319055)) (lf 68725987057755) (lf 3391773) (lf 119857237147676)) (node (node (lf 7315218445) (lf 101164465848332) (lf 7315218445) (lf 7315218445)) (lf 16577781927) (lf 3539291) (lf 119859653066816)))) (node (node (node (node (lf 1597575) (lf 983136) (lf 1597575) (lf 1597575)) (node (lf 16107552912) (lf 101165002424340) (lf 16107552912) (lf 16107552912)) (lf 16846250187) (lf 3408241)) (node (node (lf 9731956871) (lf 122605478903828) (lf 9731956871) (lf 9731956871)) (node (lf 16980074653) (lf 1062942977796407338) (lf 16980074653) (lf 16980074653)) (lf 139104664461493) (lf 11678277678)) (node (node (lf 1261025489527685128) (lf 1004413779524010034) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1974479) (lf 2023647) (lf 1134992876326060056)) (node (node (lf 10805813393) (lf 120952453365768) (lf 10805813393) (lf 10805813393)) (lf 1585337444088922204) (lf 3162419) (lf 927847081589604392))) (node (node (node (lf 9933258885) (lf 122605479125012) (lf 9933258885) (lf 9933258885)) (node (lf 29140480991253) (lf 1098969576328445988) (lf 29140480991253) (lf 29140480991253)) (lf 7584211047) (lf 3187075)) (node (node (lf 10805715085) (lf 105014500835364) (lf 10805715085) (lf 10805715085)) (node (lf 1564859) (lf 134148204068932) (lf 1564859) (lf 1564859)) (lf 1693423836756623476) (lf 14631329882)) (node (node (lf 51129237069837) (lf 14965850180) (lf 51129237069837) (lf 51129237069837)) (lf 16443400341) (lf 141304157569216) (lf 704536)) (node (node (lf 25841275035655) (lf 12348882952) (lf 25841275035655) (lf 25841275035655)) (lf 1925349) (lf 3522881) (lf 98967723868206))) (node (node (node (lf 9740061028098481635332) (lf 105014769303560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101717107957927) (lf 12348882980) (lf 101717107957927) (lf 101717107957927)) (lf 1657395039200706664) (lf 878287698908119056)) (node (node (lf 12013756563) (lf 14966128676) (lf 12013756563) (lf 12013756563)) (lf 680003) (lf 68727732084829) (lf 138551552344184)) (node (node (lf 270359) (lf 134155384815686) (lf 270359) (lf 270359)) (lf 67626072694859) (lf 3375377) (lf 981870486713860124)) (node (node (lf 3959808043) (lf 828753600296828940) (lf 3959808043) (lf 3959808043)) (lf 7315693605) (lf 3539279) (lf 981883681256456244))) (node (node (node (lf 13624369291) (lf 122604942032908) (lf 13624369291) (lf 13624369291)) (node (lf 12886417588) (lf 101166210678822) (lf 12886417588) (lf 12886417588)) (lf 16443662547) (lf 878297595318222876)) (node (node (lf 12147990677) (lf 1062972118746890278) (lf 12147990677) (lf 12147990677)) (lf 12175256455500754599946) (lf 9445872513900345131228) (lf 9297969740255699828752)) (node (node (lf 1564827) (lf 666609712007053320) (lf 1564827) (lf 1564827)) (lf 1567320846489067610) (lf 3440927) (lf 138548935098396)) (node (node (lf 1433647) (lf 1062926485121990668) (lf 1433647) (lf 1433647)) (lf 66528037642281) (lf 3375457) (lf 138551351017536)))) (node (node (node (node (lf 7158066364012550996100) (lf 16912449656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284441139) (lf 1098979474081218580) (lf 32439284441139) (lf 32439284441139)) (lf 1941613) (lf 3506545)) (node (node (lf 13892968591) (lf 122607895740436) (lf 13892968591) (lf 13892968591)) (node (lf 16980025501) (lf 1098979476094484530) (lf 16980025501) (lf 16980025501)) (lf 8121147507) (lf 13087703092)) (node (node (lf 6107144219) (lf 1062954527366152242) (lf 6107144219) (lf 6107144219)) (lf 1728595) (lf 8658067577) (lf 119852807553048)) (node (node (lf 303139) (lf 101166210138120) (lf 303139) (lf 303139)) (lf 1585337444088922144) (lf 3424565) (lf 14630469672))) (node (node (node (lf 2617319431) (lf 14965833791) (lf 2617319431) (lf 2617319431)) (node (lf 1387172460461703188) (lf 1098971775351734308) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 7449731119) (lf 3416479)) (node (node (lf 3422724115) (lf 105015306240036) (lf 3422724115) (lf 3422724115)) (lf 175926223028256) (lf 8389615707) (lf 1597536)) (node (node (lf 10477894764999764770828) (lf 122610311200836) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 134155184259220) (lf 3285391) (lf 983064)) (node (node (lf 100617059360903) (lf 6979878920) (lf 100617059360903) (lf 100617059360903)) (lf 1990887) (lf 3227973) (lf 11677925422))) (node (node (node (lf 2885787659) (lf 12818350088) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669463) (lf 6979878948) (lf 135802102669463) (lf 135802102669463)) (lf 1974509) (lf 107212048367632)) (node (node (lf 1220629) (lf 1004396186532397094) (lf 1220629) (lf 1220629)) (lf 178125514752004) (lf 14020102025499227619436) (lf 85771570872336)) (node (node (lf 221199) (lf 1062972121162809418) (lf 221199) (lf 221199)) (lf 104576584825608357357895706) (lf 3277077) (lf 98966515908636)) (node (node (lf 129205167055019) (lf 765688907030675468) (lf 129205167055019) (lf 129205167055019)) (lf 16443613413) (lf 3277139) (lf 12214796342))) (node (node (node (lf 1946296333) (lf 122607895674892) (lf 1946296333) (lf 1946296333)) (node (lf 12550824107) (lf 1062940778773151782) (lf 12550824107) (lf 12550824107)) (lf 16846315731) (lf 927848736091652124)) (node (node (lf 3691192343) (lf 101166478778410) (lf 3691192343) (lf 3691192343)) (lf 1053962173398212802) (lf 1007727) (lf 9664659472)) (node (node (lf 1564815) (lf 101164465094664) (lf 1564815) (lf 1564815)) (lf 14832853149) (lf 3178789) (lf 11677319208)) (node (node (lf 11745452175) (lf 81368558370836) (lf 11745452175) (lf 11745452175)) (lf 1925227) (lf 3490145) (lf 119860592590926))))))
set_option maxRecDepth 524288 in
private def p15829 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x161c2e24b338ab20e7a2abcaeb0aad2cc6162856d022d2cbe1ba861486d713441b54615831201fc57786150bfa057c21880ac963f10e458f4b29806a0212593c2c5164e02b2590cb2d0c8b188422945738ae61912578c121098a09f231dcb27058918ae09483688c2b062459044fb8a422ca45774457898218ac21d81d70c2a2bac2d38af103f1059e26084e302ce18ec57581f888a3115c27d8450965b061c5954b298bf217f4313861b16512cae29782c49653138c27f8452964f156c2da4b25832a2c8e29882c50b6a17fc1cf4b2195de15bc0a145958bfe165258fc08f0621191e0478646960b15bc1cd46218b6e188257ec5390b752bd6264856695bb2b741cf456d8ada16d2578c15f04f92b9e21c845495bf0e6c56ec5ff0c3d07ee21f81fa959b177c2e0464f897e0d72326c39b0c97138c324c6270bf1191e2ac80ae8c7f05a4305463d8a460dd41cd463784fa16ac301463187122b32315c52115e118760138afc8c03069c58242c3855a0b0a172c2d105c90b8616882e08beb00c457a45ed87162b9a2e8c2d30ba116e60cf8adc85db00c456f40cd835203320fcc2b303f10ac616982ec84ab0ac412a41bd834206f20ddc1a1037507ee15981fa85f30b5417c41b1833e06c2114c1a50451089e0d2822685830ab416042bf855a0afa194c2d706510bae16982ea864b0b5c192432785ae0c9a1afc38b06bd0c461c783108aef16e42bb45b78b7216da2d5c5b90b5505a630081688ae318042b845d58c0217522d6c6010bd9156e300855a8adb18042b640098b5a00222c3c5ad0b0d15562d685548aa316b42a8459d8b5a16722a0c5f50a81186e30e861a8b2318742c8459f8c62167a2f1c6310bc5189e31f863c8b5318fc2d4458f8c7e163a303c6490c0d151632485448bd319242f445e18c9217822e9c6490ba5169e32485a68b4319242d046138c26189a2f9c6130be517c631585f08aa718ac2a946058c6e181229cc6370a71176631b85d88a071934281460b8c9e140a304c64b0a05181e32385028767181c1d946058c0a0eca2bec60b076515ee30483b282d315ec0b445798af205a22bbc57d02d115d62bb81688a8b15d40b440098a8a00222a0c541001114e629c800884f70abc13d427d855e09f21b0c38b06c10d761c5835c868b0e341a24349871a0d221a3c38d068d0d2e1c6834a85ef0b5417b42fb85aa0bea195c2d706550e6e1c4839a872f0e241cb439987120e62587c1a9161d02761c8809c961706545854aef83260e7255dc53115752bb616c8aec95d3120c577430585b20c12568c2d115a12b861578ae086c70b6457442098576082218ac393062907860d481e083cb06a40f241e38352078a183c39106c50c0616c830685ff0b64180428b85b20bfa133c2b904cd09a615c826884570adc14541c9834e07220e2c1a70389072e0d381ca83cf06a40f341ab835608aa117c1ab045d0cbe16d832e8387069c0e14233835608ca116c1ab045908c60d5823083d306a40f4430385b20c0a1b5c39106d50d9e1c8836686cb0e441b2436987220da2580c1a916012c760898b1b8bf615a631885688153061403f80a902be04fa58cc3bf09352c5e2d285e58c0217922d1c6310b452c562498b1395aa2c462e18628961f07fc03981e495871584314409d825a2b0a04dc09d0136007a586c3c1002e071a585c3890a620e6a584c1890c0605042b9c5b90ae52b8e0ca8ae2873f0e241cf4b078bf618be318862e960b07f40f146918a0e143427b42e385a200c40768af305c5197e348867300a6197a571c3890a620e6c57182c4960700d45604abd87de0fb428e4225834a08922a7c5f50a9d164e55e85929603106c03c81e695ff0f3c1fe4afd879e0b8a57dc80f103a0dbc40a4af9856e11d423c828a85cb0f5417245c38bea170a2b0c5f50ac12bde1ef84f109352bd6168813d15a22b7c579c5c50ac716b42b144d3877a0efc2694af18876108c22942c38a4a0b0a1cec3890a5a0e722cbc6370b2d2ae6211881887a70f4c1ed83d715710f4e53083d314c52bbe06d832e84a70ac4129454b8a9616f255dc2ad15750b8601382e095db01c41804aeb8c92164a2b7c5f9099318fc2b744c7957a174a045c4c9098e0f22044c089001a022a0e3c1a7038d2ba6038830295cf047c1af4ae5887611520dac43b036a07ea182c07106092b8e2da85ff8c0217fa570c4c5024209ea56fc23b017e03ba56ec3d1036118e602a85810a9718e42a54adb8172021a56cc45f15af13d421642dd85a20b7256ac2d105c92b4e2df86118c56184229fc53f0c4e12522e6c5cd0c6e16ea568c3d900620b92567c0c101dd2b360c48169073615d432485f6959703bc564c5830abf184c2af4ac78202128c08b84b9158b15b430086329587132c1b34ac180de020a55fc2d9083601e418140cd80de07f40f240cb819a032c0c0458b8726110c18a45478a8e162a2e5c5f50b952af632486148b8f18dc2e6453b8a76171a306c2c704ed177e29f85de8ba30fa4175453d8a7a18322ccc53f0b31150e2a185d08b1318dc2c445598bfa10c630e8558885b10c41db842c938b0424083801e82cf059c0af84c104fa138c2d386490c750b1615682c4815301fc05442df85a20b7a4bbcabd12ee008401289c492ef2af44c3802b12ed2af60118029005e25e255dc1950585) (q (ReplayFast.packedGroup 6 0xe4439381ad0e3d2626385823903d6247448682c704fe0a824b8c3710e71254e14e894104ee24ba4a0c92f128208d426a824309e2093448e8975115e235c05f846707b600bc0768945958612524a0c5110a161d3e12784f68e970dbc3a047138e261d3c3a383750e951d3e1b883730e9d24d61c8839315da2afc46c8891121a07bc4b9491f812a2d1a405c391100e0dbc40549038066235a2a9caf301d115362a9854c91fb2cf427048f581a20cba477c23710f92386470889091cb0b6c57448e191c221dc0e9884a91c323841e78ad50b7617142ec858711ca23bc43a88f5112a21dc47cc23d036123d60b8817907220e4c2788af706720f0c23b8479111a0554445887d01920d3c444830100f22be415348ef846a06c443b48e591ca093443f48e58c1a21fa470c03310ed23661c8839311ab103c145446f88de13041134717960e12da389c7130e2e1c52466cb5107f5232622f842c88d7018423548c583d626b245fc8bf047208ec4c348bf931208f44c848998822226245dc1ef131d22de19480030561229616382a2913309fc0f3488f89960c1a217c411085d22160fe8b669103117c2154303881e0c0a437c3bd038d017616b80c700ba14e2433c3e900820baa0dec3eb0379218e5668ad490bf183c25b485787b6119c0d882250b2e15fa429c1871699213e05c808881930324238832a90770e3c30547db87be103c217460f8b6e18d22cec2270b3a15f20d0c52b0589010e0d08063008600222a3c5470b89172e007801915b517260078019010d16e60098086810b00640424513801e006405c808488d70d3c17d4449804e2b542a58054877f172c2bd40db8a7e172201cc03901b60f441e788c481b725041ee88d48073036c01c82bb056a117c10a42ab876a0ef4215422382020364110cac5022507a622383fa8397010402b41c38786126a0bfc033166a06c201cc2b705720aec01c817f0386005411983bf0389070e15c82bb038505fe15c82bb117e247c0e1817f077a0adc15d801303d207b447e417f85720aec0e24039807223544b88b8f03e2223a01cc17f0442217c43781cb006600e429d85bb15a900e615c82bb0386071401c8013077a218c4338303061217420e5c2ef0a260adc28d82b90576088c1de841d0396004c0f04223856e0aec0f681e310ad0886427817f856e0ae415d817f03a6070c0e288c51192236401c8013077a0f8c01381e91176088446683030612174429d85bb05c1088620182d1034a0adc15c806915aa16ec3028539044608843ed417f856e0ad40bf89351192254c0198ad50b8a161c2dc8235046e07c44528b8d110905fe155817f118a20ec46c846b08922332235c02707d2010416981a508022b542dd85c50b7a14ec302855110a51126013883b07d2010416981a50556226445d84031102183c2bd83fb07fa11c4237846b0a4e112430585e515aa16ec2e2853b0aa20ac45bd80569103009c10dc5c315a905fe1f480410a3605fc012821b128a22040f685850b02240c2a7853d113201541fd83151143028c223831c91030adc15a85b9046a08dc45082a103e20544440421b85c200941f4804105760ad42e285bd0aa214f402a821b07f5226615b82bb083601e40f448538a7a1744158847108de11ac02b83fb07fa10e45bd85270b071794305438f871e02540b443058a821612137c40f0609036e06d8899172209ba2b0c06908120bea06dc8b7005e09bc11a88e511f20f6c06d81b110a623d206dc8e511f2238445b83db01b600bc13782350b0a160c2b0861311dd2396137824f11c923be077849509aa23ba429c1d310a52e4612688e491df04cc15b82b5054923862338b9111c1036e06080bf11de238415b82b901b6120c1194b91856e0ae423184650466036c4774b8b856e0aec5c54b8f85760ad405c8212971b05441504b17962e2e025c5c06f03c12b260768ac903612de60198b78964f1ca4393836f0e59086e05184470435192658b834a8ab315645c1426f85720ad413788e489030644593447d890211f231ec5230312192431e4b89820214a45c3c18f170b044c2b485fb073d134609784d106cd2d762918b5c9697064c5a54b8383260e7a5c0c4a7020a09525bfc1d716852df61ba814296f70404251834896f30f7456a4b7786de20425bac0ff094a095255ccab910292abe1fb8aae96e7128c06c86330bfe17941cf815706912b9e1fb8ae68e2f0dbc38b4b71831e045a06cc4a3096d035606c80d503012dbe3a083750e1d2db62948aef831e2bba5b5c18d05852da60eb8af08b5316a42d84b67882207922bcc57901592cce0c98b33015d2d961ef849a837b00fc0de4b63831218f25b0c4bf09c52d7e40b83750ee92d761cd86498c9213825adc32f067d059e0eb81668c9b148c3264b5985b60b641b24b5782c602ba57ac01501f104fe57a813e8baf15dc2eb4b558ae6050a5a9c5690ae913ee21184fa96a314f42de4b4f8ad216cc1624b4d858a050c2b885b49697023c0564b35966a2b525a4c5e10bee0e7a2c9c43b036a164c22941238246049400f4579886215e223ec47d0a392d1e21f81f8968b14541044b43823a130413e4b418822078a59fc525058a138c59ec6270b612cee0eb827c967318242f1834a96372b742294aef873e2c6c08b464b8a5a192c5774b218a5e2c8259bc1b1166b) (ReplayFast.packedGroup 6 0x20e44618851048a18940e8827304ae22e2003c33500b624ec4a4893d079a119426b85db000e140c4634007869e0b5423585cf0a86177c2bd80070655176e1f489368a070e1c41f840500b612bc25884070a06186c20083a5005611941e6886103a618942ed853d08a60fea312c405070e101c30585e50bfe0d3c030839107260c9419580030206031c1a5854d073e0344411454d8276029c2a6808089af252419a893d08ca016c1e6883f070e1c7c48988c7033e135c1d28409120a1c84312853d07fa1c9e0e988608e43124424984d5046a1c9c49244d7869e11941e682d508d6173c2a186130bbe15ec248832506560f941f383e909ae13640818b388e3f119406485d90c46124c11c88c68c230e4447a45eb819e08c22a9c05b0aa621b42f5805b076225bc1e684db127e2b542de853d10da253c0208393089222841fd45eb83a6234a2a9c02d127d136e1f4894e89770ccc45543b1867a0d7445883df09e2225c0f5842f113503261a780c8874709fc44d435d83e2225a02dc35d00b6224446b81eb03e224344b9841107be13c439b405b86ba0ce44b5833312ca024c4ae834f0126257402d895081270e441c98aec80b70d74199896512860cf44578031067225ac16f85bb0bb2030419583b105a217142a985eb05d2002402d846d07460eb4064891d012621241c3806900ce243425d889912e512ee2df86110b8217cc25d837906ee060c26d80d08977063c25d80d08bd70e441c987fe8aa70e441c985530e4116ae31786088aa70d7419c896b066625941c8834f100d15362a68054897714b4291842488df11944a28ace86bb250c481897507b22b542e0861306ba119423785530976124a1afc18f073617ec2fb85690bd2151408b835f00ca02940404553812625d41ae846507b22b542dd85d908de030419480df063e154c251833f06da16ac24680e30bd617be0c78529073617b658384b88bd720641c187708b570db4049846507b22b542dd85d901820ca425181010b82184c2e285630b8e21241c38acf092a060c25f851f0972047c319862d0b5a05a430385ed00ca0c3c20282f888df22bc1ae8553067625ac1a7893512b90d762a9897507b22b542e086130b76165c2e2809310920e1c1c8896505b62ba448e8043066a22ba021c4670ac60f64168823b05da02fc24a84930306047c2378227044a0dcc1ae80ff0bd617bc2d185ab0aee2dd40218b428aa725d41ec8ad50b82184c2e285630b76165c168809310920e442a9896505b62ba448e81a508ce0cc44b58335115e08ec17680bf0926060c09a8225020a0dd424a4105870e0e441c9882b104604145bd80910aeb178c2ba455392ea0f6456a85bb0bb2119419580c1115e154c19d896a8e2704040c78523163a0e6a2a9c97507b22b542dd85d908ca0cac06088af0192247419285c10c26024c1c88553092609245c487d68aa70f6456a85bb0bb2119419580c1115e031c0028093064a04042e085c50aaa21241c383910726154c246882f104a063c1ba81130ef615940a885451122023c04045538be6184c1ec83771712124229fc53f0b8113ce3e6875f06e21f2a1a0c2c705490a2e1c8839305fe0a2c00c83c3065d0b9e1c8839300f2106c18040ed88f208c2073c4d5070903461a18341061a0c2c31f4093812613540688391070a04cc19d8331067222bc4a1896512ea00c456880c10aa5024e39d80d10e820e0c387818907221ce408f80ed12e60db4279897506760e6445785f70bf2039c2d384c90476050c48e8ae10e5e07bc13f890c81230244049853881db1d0427a80d081cf25d44a1839100620f6456885c50b82158c30980ed092a02f40608463065e2592068c0e712d60e440688713125e093c173871f0e5225cc3a18151115e235c0f68237121a09fc48e4743912207c446b472981a2039c1ef88d70e5222440f5842f12191cde22f84288e5325ac1c880d10e2624bc073824f11ae0b9c0a8826f115e257411b891d0e2225941a787388e3f093c45240e792d60e440688713125e25d407388af0e3e0b9c0a8889111ae08e448e81eb121a1c9e163827f05451c7e07388af12d60e4406880f70e25039e4ba896b072203443898133125e1c7c11a82430532247446b80bf08ce00bc073855d0b2e089412882748e3f25ac068897505ce12ee11e88d685cf0e4459340d191ae03444578941005e0b9c0998297097613c43928973046e0f5c48e8479046202f4074855f0b821c7a390caed12b91c7e56a894289770344457894112ea08f439242e781a222bc4a0896b07220b9c4ba823d0e521c9c1b8870a85cf0344457802f033e25044b5873710920e1c1c88393090a13c43928973046e0f5c48e871112ca0b5c06089510686250c56a85bb0b8a158c0748139026a0b9c3a387430e920ba429484bb0a7218cc048816885cf034445789410e4a08dc48e871112ca25ac173871e8e230e4447242e792d61c4406888af12821c9411b891d09e225cc1eb802f033e1cdc1c882d915d22594060832112a20b5c1c8839305d20b9c4a18ad50b76181429c83ff00b60c02388c3930e220dc43a240d1867a034238fc34f12b903464a0895311ae25ac288850b072225d427b871f112200d413780f912ba03440678965123a0d3c11c87268e3f24bc4a0895311ae25ac4c4871f06e21ca40d687208e3f))) (q (ReplayFast.packedGroup 6 0xffc200830111d9016602c8003110e0c941ab895503da054448380b91605016602c8865004a074c1e88063036215fc2c285970bb2170c564810d018e2454074894d0186043c42b833312ad030e34780c2821f2c5c1a340e988e208941948b81094e1922063c8650e22253416b80c38c3a24da02cc0c1017e01644a684831229018e11a8237124e0ebc48a4059872202f4060832f129900f6278842880770fa44328255046a0fa401d8957007a000c1928887018600d411c8915019e0de201ec3e900760f8c4ab403b87d2176c013884107ce0e841d383a907560e1c19e813706720ccc56a84db129a16ec06085d906520cac1a78353018e0b9c01e810f021a0d2c2f38577007614e40318906807b0fa4199894d0672136c1d3833d026e03042ed802707422b542dd85d906560d4c19485c50aa2158c42083e7070e03a41b8803d07e61d3201ec05900ae061401e803b0aea0d2a1f1c255047a030a12ac2550bb50ec60e981b084ab0ff401883a107620fa41f583f912ae2b542dd859707ce0e9c1f188eb0806219412a891508f2091c1178015039109560188ad50b7617642cb80bf05c6089408682550b4a0ccc2f2894d06960ca2201c25104ae245405f822487f30ff401880c307420e9c1fc43fd87d20e841d3832501860cf4019895707f32c5456a83f3166d0ec61f48926875f23ac1d2c25704db0b1c13643a38b121522122c1cf03a62152081c3250006040c12280cf072b00d41bcc15101f10d7e24a803316250d6619e832486af000c1aa8102864b000c43a832511620d561c9845f06890c96001887506ae225c0cf835906aa22d4192805b026e0f4416a857b0b86228c0198ad486ab0d54127889e86ab0d641aa430187220e4c038830086b3100420188a905ce226a1aac4bb112e000c43a805b06aa228a1abc09311510d5601982d707a2067c09b8ad50b7618142318471113a0d541ab81ed11350d5e0378ada86ab003c11881ed07450d1605c831c864b0e4423284671156239444e430b90f60b9c44442f9869e24a217bcb4f0225088e4af834f12cd040e47088828007000c46c82230206000c17382f183de22f2158cb5115fd088e46d81038006040c173813b83e207ac487410391b2000a073c13301cd001e1f5803f03a206ea001c0030676001a062c41103cd030e1f488ca800f000c4548007114d0116163821c800f228c016805b079e2b542de853d0b82184c2e2855500c204dc1b6839107260ce419888b51156119400383f90922111c26a831d070a028c0998080800f228c01683cf15aa17142aa85bb0a76018416a8137106e0e1c258884d0082219c158830d0686150c192835906ae1ae4333863106bd000e02d83b1000622a445388b5115a228c1e6802d15aa16ec2e3806100fa05c40bc8155008a0bec2038405075e0eb417b81370a760b5418680c3000e0ac4020884c800f0f340168ad50b760ba4003853881870c7c19f400782060f340168ad50b8217cc3098837070e0e4445582db15d2227406280c30946001a061c3490bce178c2bb860902760e541bc4045826e0f340168ad50b82184c2dd853b05aa20dc1c38391069e0d5445582db15d222740d28467018612bc2588605080a0bc430585e504460d141a4804505d5088e1c9882106e21de209bc3e9114d030e2338007892608e444b40038aa60ec402d8335000e0b441e7802d0006030c4ac896108ca2b542dd80c70c0a067c46740c787d2252a061c02d00b60f3c1688335070e0184111884512d2031c30e85bb0b8a16f429d85c70aa214f417d82f906aa030c4a683e900820c2c09b82b0844700b423585cd15a9031e19a886a8007154c1d8800700b60cd41d2800312b225a40308401081210142038967121221ac01683cf15aa16f429e85c50aa216ec29d8335108a0e1c06380a308be253402082b1026e074410b81fd11e104de1fe8057095e12c42c18b7a818f031c01683cf15aa17142aa84d90b7a14f44228387010204dc46881d30b9e112425784b1007a18fa063c3cf0076029422480c383a62342001c3ad0aa60ec4003802d00b60f3c1c38ad50b76171429d85d90aaa088c421896110d2130c19580050006030c06384d7087a13642a680a50892074c467454d8bae0c4226cc02d0276029c04044c3805a0f3c56a85bb0a76130c26bc8671295130e2618843005a0f3c56a85bb0bb214ec1d782d1070e153426b83230122136226bc4d71295136621e8843070e205c25784b109b2182a2a6c43d098600b41e78ad50b82184c1d6836f092212bc25886070c1617dc26c8159073d13662ea831089af0eb41d288b6864b0c8c17485388447154c1d88007005a016c1e78ad50b7617641d683a500c20d3c192832b0006135c46e88730b7a14f42e28551005a0f3c0e985cf07f6153402b85270445135e1d683b10aa6001c016805b079e2b542dd85d9069e0cac19280bd0b8e018417b80c9081216f429e85c10be6184c2e2855507fe0e9426b85430b9e216c42c84d904fe00340f345cf879e074c1fe4543872220345c4873889b3124424984d9046a03e4099808106f2140e0478b3289af0ec42a98007075a00b402d83cf15aa16ec2ec834f064a0cac08180610b7a14f42e086130b8a15541d284d709220ff426c8391105e1d241ba8aef00a6020226bc05b096212bc1d680c91182) (q (ReplayFast.packedGroup 6 0x28b40e88a568c7f074c0e68a7687af0f441eb83dd156918760e7899e8b9f176c53f85cf0c39001e0e880068bb707342ed463994be28bc0e889948c6326ac0e7899c8c4b119424a41a58312069230ec1d30bad182610285f3853608522f6c5ed03a2074c51445ed947a073453945e792fa07b44bc45e583da27522efc1eb152d17764c288c51331176e01f85d7804a18e40d845d5808200fc4ec45cf808200fc53d43d387aa0f4a223c9a703da264a04bc447012d16f628785090e9d169608e88528af714b40c78b1a812f025c2bd45a386da126427b451b83ae247a112c11f06e2089228cc52d1635138e2978452888f025c0c681870e2905060a084e2874f14a4223427b8a520e9c09a425384a6057413d44af8a5612ba1d6c52909460eb2257c51f0ff50a0628d85190a2a09a40c082810a36146406984ae8b3b0dc43f74583940608ec524444d84722852084c52b0899025e0ca809680d301a405f8538812f06240c7870c809b025c084804c8aef0ed42bb457b8e66060c3b3454d820215322bbc3b7088901b61ea844880d701b403581808aeb01d40c0457386de1f2a203c371023e18c21c7c375160a0e3a110c4a30202088425c432d86fe0cb207fc0ff094a101a2b8c36d067d120e0718183058a16cc2da85690ae2120a2b7c0ff094a15222a9cb6b091a217a241c48302250d4e205842a865b0cb41a9454d831a038c17b434b831e150c2fd85e30ad2128c080834b16da044c174802300a90e6625184b8814302840c041a5834a0e620a0c573028106ee08081ba89b318bc313848d09b1152e2918aee87030e043154549844212da2a1c529073d136e584839a88db063c0c586e8834b15bc0d24119823211b226cc4df09fa12da26bc291053608c2253c37515c50eae07f84a70755130e06f833e874b149c1d244bb89460d2a23cc52d073d0c9e1938478827f060c09f811289632d4c08944af81ae0602253cac5022d124e01981b08923035c1404157823e2d545b04119917e263411b89b0822b04640ab8114890705740a041bb831a2cc2023c047037511e653289ff0476291223bc4230fed11c621187a688db22fc4cd444d858a183c25c4447891a1c5c1cf4409825e04a41534281850208c2203c5690b4618bc1298113047612da202c51f091a12da201c529031e0e7a042c0350109100625f860687fb010422443fb850a079a1fcc18d16450fce067822e87cf054c04443e3819603e21d8c48d156102160a8808501f10ebe06a832e875b17b41cf43ab894a12e21d4c54b05c10e9e583839e874b113425c862f0c310e8e30d844c840f081c2224007804e00fc00383a300a90c4e18983628743233456a438f83122df2171c18905c5091e1b8824686f30f441d8403d87be00f21b3c02d15a90d66159838e836b0acc0da41bd83a206f21abc3cf05c1094e252825286a704a41b3416d82e605b40aa41bb87d606ea193c327047208dc5114327942608f4551430188fa08c204cc3930132060217dc18d02250b8e1b8839a85af19b433783c884df0d3c064837b0be2177212bc4230a42114a12ac06f03cd091e08f81a4844b06240a041a58312050a09ac52901b1043e294818f16922dea082c23d04762302074c39106e2201a031c39108ee0cba021c35900c6010c4a383df118e0f44199893d01d20304087888309e2041409a8235046e244c09bc479093504d60178acb0361043e031804306aa251a021c063118e0f44199893d00860164169803b06b203040cf81f103da220c482806f03fa03340f083ff04f209fc4898471046e1672082c13d067224fa074c0630e4e231a031c063049e09dc16380639186018c43f80e903e224c2074c3df09e21cdc20881eb120103461ef84110079030e2f0862c80c7018c1ac8031079e2b542e2858700860ccc495886b11a20ec411a8237074a2462031c35901d2018c1e7804300622b542dd85d9020a034446d81d3018624c2068c03100b20f3c56a85bb0bb2171c060810f01a20ce446940d1872209bc467883901a1043e03180e9020a00c41e78ad50b7617640e9804301862172082c031079e2b542de853d00760fec2238103079e00c456a85c50b0e010c46d81b1046e24c41d2892082070f7c57b84f1078610a2074c359046a018c1e7803115aa17142c3835511b60ec4438406380c6031e127860c81870ce4436809310d2032442d8257048e09ca031c0631186074c42e4063879e010c19e832500622b542e28587118606c411b81ed1222240413f806f03fa0782021c043064a000c43c88b9066a23c41e8819f00b20b4c01d80c711f6119447388e901862b542dd833b0bb2181447983ff00c60c0447b88ed0206032447140c786b2010e47480c3079e2b542e086130b8a158c02188f1018e23cc19c88fb01d208f445c40e988ca0e4456780e70929031e02c88e901860f3c56a85bb0bb2171c02188f1018e20f41c8839301a223b417388d915da237c47b81ef10f103461c3839107260d3c193880d06561ffc1d6846d05f61ce44088067031e14a4068404391d2016416983cf01862b542e086130b8a158c2dd859707220b6c57488e3034a0c7c063883d070e0cc419988f311f608ec2338042818f0e4406080bf11e2239447140c3806622e202cc0591195010e1768b1505c6125411281350272010c1ba810480c7) (ReplayFast.packedGroup 6 0x5d425e850f055e0c5433f86810202128c20686770aae217c161440d887e20ea1b5c40d04f20b6416d836b097a130425f8307051a1aaa206c1951616180c2db82c2872f121419c8397081a176a1cbc523072e148c2fc86030c4e16dc270818f0586177a270c40d0ce212fc27045df853209e22edc36f0d6d0dae1b58b5d031e198a2eac66106321b121d4c08f011a0ea22d1ca5b152607ac4f940c980660f7443180c88a7f117c10e449387ba124a16ec53f05b916862ab869a871f148c1c743a98d32109c35940578752015a2c5c18d165515861a7856086fb0df42c540ad832602b20d8c45f0361155e2ab820b0d61166e1bf840c82af1a9c35085210846055a2cbc66f03a61c5a2abc5570d6111fe29383f708fd162e16c82db111d15d621c85188aaf109c2a1c20d0639136e26d837306ea1b2a26dc68506de1a0a26cc151067d11ee07b833e84f3007400b801b002209e2213c44305b2027c18a441b8cb2014c345440b83ae102a206c12916b1102e5a58557123d0ede04f858a87430f642f3438b86e2136a1aac3750312193210dc47b04350d16205840d0a39028603580a083870edc0e14341879e0fac1d042b18326150a119c2b106ad086e10d8a6280f301e420d81e482af0dcc0ab415988fa08ca066c3dd06cd02c60fe886f019902ae055815901610bb60e884b885c30784039857484f31ac4357801e844f19ac334801e843711ec55082371441073e1e7866683630f141dd8426821b06a42ea40858b462a5453081eb13e901b6294838a80cb0194469406787260d12032c19f036224fc168803307ba21b40e7895b00ca2234001806109b20b8410d8afc80cb073c4ad886d127e0f7401982d10362067c423838700fa0d544b682e10b7617142a8821b0172089c0bf805700da08d40c58085115a1364086853900ce01942bc422790da06c40e68042843700fc02141cf83620b9c48581ed0bb61f6c4b641b18362242c0f681eb0bbd06c64b785a107b6179426c802f047a086c44681f112da104449f83670b7617142cb8587044e06c430088f3039e016a113c27904fe089c48d421b80de179406f893f0436246c388833e843717944b7823d005e13642d085110a16086c4b684f705ca16ec2e285970ac6089c176827902660d04496421b847a00bc1ed80c504f2089c10d859a8bcf0d9c58886248bcb22b4001888d00de054405c8b288bbf22341aa896c8bb707b4278896c89b3030405f84d88b43119c23284d992361c444b144cd8a4a0b0c2d984d90b61113e232832a84a7087c25284c104a618b420242538b42169c129436b86ea18f2096c4df09fe113a095c12d0256007a097c12f06d512ee26684cf079112ce1ec836687030e0440640558042015223fc18b00a62b1a23dc47b047a08e4508447b93fa08ec521447588fe11ec28e41858306061436d447388ea11cc28e4143830a01fc0a1445581e603d404d41fb812a07ea1c5c5b50bfe2e0a0c8c41104a902be0c8863b015d0d6e08084ba86b3149c5c185fb0bfa18bc30d84b30a0211521a4c43f05660e2c2d985b50b5e178c1ac860706b60d22271c1ad03e90dee271837a8bab069c10445cf96020822297cb4504d10b0630782c081d710e407540f18a4a23f45b540438086016a075c52f0c8a0b02000c0f1000203aa257c52d0a461ff220ac7b506e61d620d7c415035d0f4e20f83d2882714a42574379804a0de2196c4cd06590e0626583808627104c18945938566164a2dfc1f1147116f6294839a8b47168c0f881ef1475168e4ef81ed139d15b653585df13ed142608b856d057d0dde1bb84e38be216fa0bfc3dd02fd001609e80ef000a0202003c45b000d0fb62ea866d03a6073453e42078a5a2b7c22941af87da081a023c497035e173c2f64007800e0a6c02386090c3a143c28485a309c515de52c89b9039a29e21ebca5913e207ac54841af83e215da003c007008e16f41b685f3040202e411a80a307ae18240d785db117625e22edc1f10dd106be2f681af0b9f07bc33743d78416138a003c5f3040207dc02380b9046a028c30485dd000e0f5c2e7400794d628d40038a60892f125c2f34577839a1792271c79515c61e8224bc1ef03e2263a219c43314fe29ac0e689c2886710cc4cc81cf134910ce0e9864884b3096415f43538aee0d4a1e5c189031e1c2212cc62109c5027604e8302808f0c641a985770416107c30480470c3a10cc14f871f012e1e8c28c8b210f31011e126831904b20d4c05c8577040218240fb8497079608d427a8243008e175438685da8bab268c4cb81cf1381011e4bb85d5008e06c42edc99b132a25e44c385f51321011e2bf85850b12170c56a89bf1342011c4de45d58d1e265a12cc31906a602e42bb82010c12082c051829f0a2a09d41a98497079610cc12c824304d1096613a841f046a096427a85d50bb618fc38b81af14da297c50085f5148d18fe0e881d3146e27e44e58a2f0bea28aa2edc66d0bb6074c53e45d58e3e175431f844914ba27f409e89ce8e3f1c243ac857b0eb51c5e4e881cd13b51c3637481eb0c611ba64bd81cf13051a3e4c081eb135119be4e881d1139519b653481d1146517562eb85db0baa01040f58a70835f17b40d785db03a607ac4ed466787b229b2324ca3503a229aa31fc03f008228c230ec63f132618744db463f8c7e)))) (q (q (ReplayFast.packedGroup 6 0x1f320fcc1f909fe2cea113c9cd13e608e44f14225847a283a0fdc1ef14dd07960de825104e1011e023868c83b701fc2404123824605520ecc3bf05d5002600484ba8257002409541cf80121152091c0090245022e004808a837300244e2401f8012007a0d8c0090791069e2f68631131d011e07281f703620b1c10980b9036203940fb82c7042a069c0d4804708be10ca0dbc18d0a1106c60d3861c82cb00b416f416183120e3a0aec52b0a99055e1ee81ce828314c4257409b801207dc072809a800b00a4002412f8a522dca08bc3d508490456182837881cb1aec592869701ca082c35740e581ca2c9435740e58d2e03942a140af811e02ba07cc5970dd225e2078c4391641039604f84430219038621c819504b1036e07180530229030e290842309bd02a62b3856b099210c405440918732030c1ad408383fa085202bc52d170d007622389b88037125c2ee4017804e015a004c0090d8500460c986470561002635a8017003600241be82db0202007424c80830d06060c00885650bee024419f80df022502461be836d0b7a1b2a008c00906fa006c0418683002217845bd837d0d961354294818302022e1413d83ad01c2113c1e685d90c461892041c6bf0012007424c81010022128c26a82db0a52063c04880a302c2045c08980df067e0db42de85fb0bee180c2f1862f15d616dc5bd835b096e12e41908041079a020c24a831b0c52153c1a583f705da2aec0fd85a08123007400d8009031e14a4080838d0122037c20180db023e0e2a048c18f093204041c682db067e0db42de809101b717dc32b80db01ca1514047808d0cfe109c33b40e582420a5433d40db855a0acc2ab8676812314a40808091080e0ab415782b30aae09e4146869481230ea432d4083879a036c2e8401d80221a7a00dc0110012006c332800900360e0c351810105b614a40c7827b170a1214261401b87060b6c24c847a8023005c08084a30012004413c852b0a9a063429582db058a0bdc2d985b501be18bc2ff84b7090a0cfc1b6838316161a12008c009053a006c2518101046a004400e80f90d7e0b6c294818f0a92044c2428569067e17ec1b685bc8037038c33e40098122020c36b8675072e0f1c1dd849b05b6002413c852b031a0b1417b85b501be17fc19f836d16161b4a004c2c700360f1415e855703ca020c34e83bb01221a9c36b86750caa0f1c24d82cf05b20b6c5868693035a296c5288a3914a628b4247848903ae076c0ec81b703721ab42be812f0d9e1b241a7832314aa002419d80e513f5020e048808304f203c4332818d058616d42ff86a316160dbc25386a10b3619e2078c091010609e429283bb078e126c078867316d616d42ff81410d0e166c36886cd06de2c2a0a0c01d00220b6c099848301f215c207ec10105f503c629280f101fa0b0420240fd878e0eec1e283c109460b5a078c48d0a4a0b3c16d8b6b031a154c2d985af099a13f424f84a1094a15a42cf85a708420f4c078836d067e037c17d8241047e057407e819f03da0ecc13e85990451020e16383c70776024424d82db0022007411280f9067e0db400d83c5057a155c0f282d9054e04bc041842902ca050433983b10cc905061e383bb0936055c0a0416588461b020abc3b10d4a19e40c1815700fa0f5a0a0c1650fa21a1c36686d50306038c25f811f08460502041c22500360f1415e855703ca0eec0088091078e126c10880830362089c1eb83110cbe125a188c5a307ae123420d8496844f19cc332848d0b45089616383bb0122006c1e282bd0aae07941e3849b044a168c34f848d0d85089616d815309b1024604886be82cb148428f86d48123103404883750a4606241cd85f70b4e0c5416c82db02ca129c2ab86990d6e04bc5bf86a882cb04cc16d834d02ca037c1c2833e82cb0dd42918189073617e42648224802f007400b801b0022089a048c01d002e006c00882270d8602440b0c5690bf6100a048c40d062a08d416d809101ee0cfc1b6837f02c2128c35a41618ca6148c0c7839b0bf618bc25b848b090e12e42f182cf02c205945b8811306222dec35a431180460f940608acf0aba14ec2ec8605065210f4433835a82cb040435a41618a46063c1cd85fb0c5e12e425b85f70bd2178c2ff838902c21004188811702ca04041b54401831e148c1cd85f70712044c389816506d71004363416196f61b1c25f864f02c2182a188c023090e17ec2f185ff059e0b640608acf0aba157c29d85d90b82113c1948357097e0d6c305804110ce24e417985388123063c29182cf05b619441b5868102022dc408980df00460cfc1b6839b0bf617dc2f1862f0ba60d6c5bd843f096e12e41f480410182122c567855d0a76176430285390ba2113c17a8091087a0c4221fc469090e12da206c6750dae063c294840d06da0e6c2fb86030b6e12f4344837f0d9e10fc344812105261ab225ec2d905b612f408f811d0d9e04bc35644bd8cea063c36b8529081a0db41cd86030b6e17dc21fc675072e063c1c4843f0d3a2aec2ab443f8566151404680950ba9103633a83970dae063c18a82db067e037c58e8402872f04043644315862a1b5c33a8485081a18cc1cb440d8bfe100a1cbc1350d910c561cb833906290dae2518680862b12141b5852307120b6416d837509b6198c343812f16b20c1c0c7867b0236) (q (ReplayFast.packedGroup 6 0x16c02c81148127220c0f8894680772184011884b01fa00c406685c50b0e07c4249887103d62164163805b048a117c04140238046000c032833110d60ce4439846510c22144018823f000601941c884d502a60e12011c09300b6016401d80310192008c1928051033e0f441bc81050afe16142c385d905aa000c03283390662252449e827901820cac2be82f50a810146018800300ca0e4446383cf06720cc41ab88dd11a217142e080510182158c309849501ce03ba049c09310d224ec07488ce820b0f74018805903a6175c05183dd00620e4c01d81d306f2160429e81e9063903f642e88c3124a03a6018805b01c3074c0bf4031806208d43064031806224cc461823d0192227a06cc00b15e90326001833b00c900c6001833900c9008e0118031004e2132011c8a30046218205ec29d0439019e1b7875680c700c40778af305bd0146232846711a21c444604043887214b458f84c708a5000e1c8806700a2203402187cd00060c7c0318295053e0a6c06c87e70ee21fc440b81870722203426282af072620044048387094614ac0d085b50b5e16b42d3860706c22da418787bb03b60322031c05100861f34001831f07222034167881905320a4c3f887e702421cec1568391101a12fc1c9880110120e1c080818d058616cc2da85e30b5a05a41a3830d06c1000e031805100861f341c8880d1012036414f8771017a037c001873b020204fa05ec05100c60db402187cd09320cfa031c05100861f341c8880d06da05c40bc8393059e03dc0aa8aed067e093c17c892a80870e4403188e500860144406839301fa2bb4082406380860e44028880d0726018c05e80e115da03f205ec06305160382031c04300a20e4440686bd0d720e4c400880901d20cdc1458063017a0b5c46d88c7112e233c01882e505e616ec29c82e9119503a6021839100a2203407480fd823e03f4173813b05e2236a07ec22303e203f2074c0e907220144406839315da03f4097834f1232054411b88aa825f245c0a882371151047e4498877111607b41a7830a81d301442888771046a019c0bc83910726047c07482e715da08ac15082110f421bec0d6807f10ed047e028877100860cdc0318513025e047c43b412f827a0b1208fc8ef10e903a61c8811e8087014407483df025e04d40be804302b61f720bec51102f20a5c217822a808705f428b82690366010a0adc7e7043e0b5c460413581d213c4167412f872223941c988d5023f0144406810585ae03f6467834f11a103861c8805101c22032074c05107220e4c46a80e90f4103860708105066a03f41a789610472245a07ec96904722462074c39100a220340d680e1919e0d3c4688711066a041206cc11f02421dc414b87e68193083c37d405180a20b3c1c8806701d203241b680d90a22142c1c880e108be13da070c4850566204206cc39100a2019c07480c9164a0364080837104221b7c3aa805316da1dd206cc59d0ec903264b8870e80a303241c8805101c10326028829d00db2c943fa405180a20e44064829d164a1e52028c0510532014414e82bd035a0b1c461405186da019c06c806d046a0654294813302e205e41c880f7053e0554405813900fa06ec55d84a300a216cc2d881090ad2178c317858f07ea074c07e8b7b026a07d426e846e80db09dc46181950a520e441c981ad15761f243e587c70e4a128c080806d069204ba06cc39101b20a7c3e28277035a230a097c7b7041e1bba070cb77103d03663f7836f0fed03263d3836f0f3d019e06c80c900ce037c39d880902020e44406811f000604fa06cc0c90266019c06f839101d20dc440787390a5a0362064c06701be0e44097815b019203840a08139101604041c8826f164a1fda137c18f06de0bdc3f740e1885a037c13d40c980ce0cf41b68067025e056c07b80f309aa14442858391072613dc20f88d50562054414b80e10c2208c406488d1118209bc46740c9854e08e44b4894901922582153c87d1232245c48980cd069e0dea0adc15b00ce037c14e842d04f72ae40a880031125056e0ad8391053a2bea0adc06701be0e44296829d1016036409cc74b0e7104be03380df0ee61c3c3b8852d0eda03660808b8680cf0db4288850b02e205e40338155054e0b3c16c81390ee610e429680d909ee107c2bd870e81b30e443b780e9070e12143ba84a3025e09ec06c835102b616aa159c18f04f504e61b6817902e2019c0aa82d907220b3c192837102721264159413986da05e40b8806702aa0a9c1c882d906e2203c21c832502720b3c288850b09ee107c12c87ef05360ace15980e30e710b661b6817902e2019c0aa82cf064a0a9c1c88393101a20543b88439027204f416c841f11aa13c44448895069e222c388887d04761f3414d82590fe10b66192836d02f205c403381550ee204f416785110a1613dc1b6817902e205541678499056621dc16bc1ad0f410b3e1c882c1103220341b9877085830b043bb836f0edd0b161ae88b085830dc41ba8812857b0e44114c2290fa50ace1c884f2820b041445a889704722272070c3930f9e1f343e380e10f8904160828923046e2372158c3c3077210aa153c39107261ffc40083710ed5016601f804100b109f600585b884f31194233893d0e22244a074c0e90ed909c62c1823d089909060a68ac0847f0f741af42298ae6) (ReplayFast.packedGroup 6 0x1e843aa877f034a1e8a004c2350636021c003829b052a046c05c80b50176043418c801b054e2c0413a897709aa0f8418d804d030203e4219800909d2077c198816907fe07c431c81a300da045c1d083f714cd002621980f9006e13541f08691067e0fc401d800903e20cbc31c81e90345006e01b811b021a09d426a83e10636096c04181bf0382009403b808b083a06040d880850136006c23181d3026a07ea043c3e106360b24163811b017202d405d8275054a07dc01b80e501aa021c0a780f2810f046c1638243010d035612d80d502b1021e04381730a5d0a1e40f84231035083e55c8ae30565081627e84b4810f0c6c04382a683bf13bc1644093836600e404981ab89da139c082820505d10566102815882a71f4c0a987cc834b062414541a1860e139c204413f816a0092095caab143604f44f7411b858e0772075c213004903063d480eb0f6102be2688b0103ce133c183409b8ada06840ef856c808f0b1c13b8243049a0b1c230845b015e0a5414f813f011200dc10483e1008e09d40ee809b09ee1a44143808a81370774109808906da0cc409d825f04ba026c0ff80250236030407c81a5041d02be1638317030204ac37d88170fe21cec4008053082602ba095cb25025501460d580508413117c02241e988c604d20ecc2d105a62aca06ecb5f103d026e10480dd013504d624281e881eb0b4c0ec40f3835204d200fc0f501e6007a087c7610ec6043c385421988222c3a092c22d043101ee092807a856f12440aa415785ce055c53183cd14bd06ae15b81aa85930b2429b42c38586071a17bc5210b250bd625183a485e713fc10341718de205c436c42f183120e7a176c54703790ba61748028813b027446a42eb887610e43c042e980621112173c15707b60f4455b4245848a071a170c3f708a10b7e0c78574859f04a41b2422d845a0c720d1c99b14da074451b412b8fda1be439887f700a604aa034ca4f147227ec5288a410082068c03440e9882e0d8a060c0c115c603a2060c6fb00fe1dc2039c073018103a607486f884cf1fdc592881883b71d5403f86e6822f045c17241cf9716076c12a40ff88be03fa0b7c16f039e055207fc22b01fe0c5c0c3820d03aa18743ce87a50e3a1e843bf891f0b2a100a07fc46101fe08ae30e818081ff0c6c10982cf0b92116c18b807d041a0a3c14e82990c3a018407f8267093a0c6c170871d0f4a1e843c2846d074d03fe115831706360b84291871d08da0e7c2fd85fd08620b7c37286eb01fe1b8a08bcad3022d019e1ba806685c31e0c3c986ed0f56102c3da42df815a2d2c046878085870054161425788be095a16ec031043d0b6e221831c85b325fc4f781d313990b5e22183b7013e173a0a8c151011108b6221822c859f0c6c044422d813e08220f1c1fd03ba0a340f1822d03c10b1602986fa8587004c09880c883f7274c0fd8a3e857b054442742b388ee1fca153c21d054e0772156c4f108590a9e05a8208854702e41f3425781720872109c2b50425030e06182568543108c22840c389fe030a145c43b0a31034e0698230851311c43d14213857607760ee8212850f07041f8412b8a46140a03bc12b00ed085618d842c83bb0c6c10a41b98b522bc20a7c1dd037105260a78149004909ee0a681470049035e1da8b1881a7034c06b427982520dfc0bc426f9436295c11b8a9a84d313fc59f4169857205a2043c50f000e021a129c77307ee1dd2122c4d3006108fe1fb86fe8477001c08240b7809602da018c1b3006108be2938ae6834b2b8c0d2422d877a004c0e340d781ae0092036c06d102d08ae3c687b50f0e1ecc12987908447063c39841a5834a1d4a03bc07705fd087e06481c6806300e401840e781ce0a8a108c9b51556074c52a420f8f321ecc3c887590a5616920f7ca8513ce07ac52641e982ae0b720efc1ed03e2278209bc24b026d076e20c8028837725fc4c981f1137106864e881ef147906763e28b250f99061e1eb818703de16fa0c3c9cd03da27720c0c71d0f420fe43ca417d80ea0fea0bdc27f045a0f0c12a413583be09fc09a826881fb01fc07e40878552021c152410b8a4e12e2050c32704360ff408c406b821601aa043c2430455016e20c817a80b301645b2400b828e016c050800b010d05ee14381e282f3065c0aa413b89d204ea0b8c10f0de905a609a802882c3296c520823b13f5049e52c81271439056e01881c882b30974014415386ea1d7a09fc31b033904ee2778028826b12ac25481b080130024097c12b06d1049e11b8a9c823f1cac3ea810f0fb1045614280750189042e1428024820b139c276802881fb04740b040ef80ee0c0a074c07f0ec902de132810a816702dc059802481cf065c093815481bb05d40bd80dc805f0f6c01788f880a3014411740d585120092065c9cd14aa04f44fd409b8136082203cc1fd00f1032602580490049030603a80248007000c1f140a180060282049c003068901ae00182e080cb000c0ac406180060c0202dc00300d50166001847280a3000c23e403b80060352018c003157900ae00180ca8053000c28e402580060602011c00308ea0eba010c02b005227ea001c00310a2008c43b805b0192225c0108050800700ec07480030192228a001c03b004a067c0118031000601941c8839301262354441893b05aa0184198893d0182))) (q (q (ReplayFast.packedGroup 6 0x1645058037140e03fc0688017143901664fd81ed143a0164086810280b313c422c845d021a0162032c9fb142e05fc0f68a0b004a08d4007c27f04aa01bc0bd83c300ca08c424880d3001e041c0588240809704740eb81f880231c3c025831b0dbe1d54029801080971dd43aa87730eda012c36f847f0e1d012e3b987750eda128c3aa8253021618d42db804b00321d92025c58b0e1d004618b801080471484011862f009612d432185010745008e29086190c8204b2006c52b011e1202001c45f002614fc56b842d082205f410c82cb059a0344009821704020a74148829b09ce03145808369001a008c001833e822f0f6456a408b8a52014c045411585ae085a018c031038d01960ff81e0802b098c1f781c9002a0192077c0ef0961043e0778578820b13ac272802881f32ab452a8239153103be1c68389101102de05980b6815f108c1034033815e04c2012c16101de009411b803281df08e411240ed8b4608f450581eb138d002e109800a81bb084c0d540d984260562069c21301a50356109827a8193084c08240c1842604ea02cc21300b102de109815a8167084c06440b1842602ca011c2130045000e109800280cb084c03240618426018204cc213013100ae109802a8053084c01440118dbe1dd43b580110ee102b60c781830ee102865958abb1029016e16287a0806f084c0fe805b03ba0b2c166803705b900160ee8019042d000609e823d0ac615542c380050002014c017404b8096137a04ac44105b5021612484908013002415a82b904e901a637e823f0dcd00e6207888080330c6c04a842d010a0b1c14e80190c3a0f2c05840198072066c05a831b012a0ac415a842d058e0a4406984f102ae2b5c14e820b06320aac009841f010a02e410f81c7058603bc06c81a1063e028400c87d1023e149c170810f0c3e17fc178401992ee00640d6821b02322b5403485ba81430c6c05180a10159025616380b7012a1c7205bc085031e02c404ac0b90416066c15a80948163021418c820b06361e8c3ce877f016211e42fb829115d6146c3c740858f42021415a819b041602e41638095859a061c30e803700b60b72042c2b50636066c10580b900720b1c56b842d05560a4414e87a109aa187410882c3038e0d3406c82d9023604f43b8403980720c6c40a809500720c6c163829b085a2ae455787a080730a6c04a831904160c6c01c818f080617f430d828d010a200c3de84030bee2bac48f81d70fd10216294808501630a24058408587ee021c04240b185d6146201cc28d06360254294820b05322dbc01c40958e7e1e9405c831b012a09ac14d842d0161025618c820b063602dc14d8ab910621f043f18827106a025417b40b7816e0a6c14c80dc816f0c64105831b031e206c3df88050fbe0e7404a8595036902c60c381e30c39012e27c82048093092c076403782ea00da00cc2d503b1004e18d841f0092082c00983190095004e02481fd0c3a012410580b10576080458080c5001a0064009842d01a206a413a827709ce13d41268105025e12a45ad40b1809210b410580f9009207f430e4049809210b2056c77d0ea21c643c487870876060c28c404996820a440ee403f83ae069a01dc0d514ad00e639e87230e8202c439740278ab202b2012c0251409005e01f802707aa0d5c0e883eb0b760d04224801704661624225818b0ade06f2012c025144e03040128a27131a289401d8038804b012408b842d063202e44e4898d017602d450288b3144a00e40f58a0d022a22140d78105004a006405b41178092011450f404988be289c4c68a2500922812060c1f11391012601c81f1139200ee45981ed0092283201cca0903a228841ab817f0b7608d450f803b0071024e22f842d017202f4427406b8a6a083412240398b12079201bc17302ee01aa00dc037083e0c6c18c82ab012600e415a82cb04160a7410f861d003500e620f831b05620aac06081b3007204142568265017604fa025c31b0095030618d861d0097012c59280c080970c6c025871a81270c6c1a9820b04561454276831b012501ce4dd8239135d00de30681170572001c14d8295047600dc12f831b054e02ec208807303cd046e50b89c714320ddc0b2403784ba00dc1058274816310ec211816680971e6c3cc82df0f2d00de2868507006200da024c1fd01620774024804b059601aa08bc275053609ca086c23501c100ce0868a75149600cc0e689b08067292c5508033022e2a9c08d85850b860b9208bc45f021a048c4f280b9109e045c21641239542046c2c285c3019a292a08dc11b1549045e08b829d0249046e5508a4b092608d44d88a4b00660f4456a85bb0b12043453a81bd153e094413641178322022414b842c80ab010402a410d953e04340fe8a831496045c4f281ed154e0b1c12b4117949604340fe81eb1505043608d8a9e81f30a5413b40f3856e172411840e584aa05f40aa40d583d62a3a023c31b008d026e029854a81172db40b18b32810f14b456e822e810b2b943dc4077853a0772026c04d0fe2063439d404d832a088a01dc2c7143d00de12e81c48013002414c829f04ea02d401b836d0292096c18d8181041e10ca01bc009053e0a6408d82750172090c0bc8129016a0c6c0c0803703c60fb42198afb0846099a01bc16d03ee03940cb852f037e00dc091401b8636) (ReplayFast.packedGroup 6 0x216003811480b7001c02d4083800e0252034c00700d1002e003800a8103001c0b8407b800e076a03bc00704f901d60038184808b001c022406f800e1972036c0070ded019e003870480cb001c3804063800e1c0a030c0070df5017e00386ee80bb001c36e4057800e1bb202ac0070dc1014600386fc8097001c18e4043800e1be2019c0070e0d00b600386f2805700cc3d780670f59007e163801908be00b200cc31b0112006414f829d04ed0066299831b02a202242e4829700ee05340a3829f053a110407f80610406035400c80250339006627280430209004e003821c801313c40448226800f007c40b80070f9a004c00b8009002205744044009800e007c18d80130032013405085af0b4e09dc004829701721f9c00081d516022bc41c0401f964a004e00c87f1002e004c00c80568027063c00c83190fea1fb404381808013006400382a900320c6c026800906da007c57182b30fee1fcc179864c801302e400380190096039a003c0550932004c02a80510536025c003831b002e0044004818100da017c1fb805d018200aa02fc815164a1fca015c0b9005604aa004c24d0011017624e869102120db42f787f080ab0c6c02a881500aa014418d83191572006400887f101e2200202ac01900aa0144008837515c600f402bc31b0fe50156028801900aa015c592876880ab0c6c02a87fc80af014400c8097063605041cf86030b6e2cb418d83190ff20acc2ba405580aa2b8c1ba801080ab0c6c40e40518172014400081d501ee02e413c829300320c6c00b804d00aa1fc440a87e7101a06e42c54055964a1fcc3f287ef08f21314090863680a303dc12780390011007e55c88190fe2007c40a404b81be02d400c806f01f6012a019c34d082a019c1b8875c8057006406f804b01f60cec05c801900a202ec05a80eb00de00ac19a800100ea0a140194051849a09da025c31b002e013408985690b6602843f880570fe500e600982088037014c06d80e30151004e05c803900320854009831b09da139c00d816b02e605d4158827503ba0c6c06c82a7000e0a02021c265016d01060108010805b00b407f403f858e009200ac5070029002e0a6800a805301441318028805f0b1c0c34027858e0002010c07f0ddd007e1348258802f00bc39d80270e82008439e842d0846006436d8b2f00220664020872f0982192c1b6813905320cb4392804b002e01f42e4871d09c616442c783950c86185c13880c2802f015439d80270e82008439e80190db62cbc00881990846010439784c10c9604e41b68129007e1c8c3348155002e007c059822c802f19a439d80190db6008439e80270e82010439784230982192c1b68b2f002200fc391801700aa04e403d82ef05fa010c39a40558e76009c3a080210e7a006436d8b2f0022108c020872f0982192c1b6813902520664580862b059e1434282850f039e0cd40aa40418e76009c3a080210e7a006436d8b2f051e004201fc73b004e1d04010873d00321b6c597801108ae0a3c397403d83120dd421180af09fe0d52013c73b004e2c94398402785360084013821d0172009c13b8021043a1c7401c81870106187201cc0130001009e14e8011004e01fc00c86da804f0a74163802704160224392871d035a2732013c00500430c6c36d802f00721c940138291053a1cbc008807f041a1c8c38e808d03ae06b4010858d03e5009e39d874100721c940178027051e1cbc020836d027204a401e871d035a00fc1638a5a807f0cf4017828f0e5e066401c831b02aa09f406b81c301ca083438e8723038e00fa025c5eb01e500f601c803d0e490106260831b0db6064c01c872516ba00f6246873e804f1d040088b6f16c617e4264852306361b6c03f814302be009a01cc02f06361b6c39d829b05320a343a0801101fa1cba017c731164a1cea016c037030d008657585a7009500060c3845f00ca00bc00081ef004207ac546802d0b460f7c01e833700720ffc5458a89019a1734235402d800207bc0178021007612cc2e285510b7607ac02f81eb066a2a2c54385d90a7607ac47f819f005a037c1f488b70686010402e89a703a6015405281cb014e03ba020c041134d017e232833515150086032802f030e117c00081ef147210b427885a3096616ec29d85c7007629544c98a4f10ce0c2419a8a53013a158452840018006061c032802f03de00841ee81eb151a0d9c2e2805f0b4600044d3405f800607ac546813d07be13c409b8a81017e08dc0314021830e117c15681ef005e019451c805f019600840c385a3022e17142aa80810146117c21680bd0021019656c8186805f061c22f8ad7030e279c058845f005e00e420783b9085a27bc4e6808f00ca03b4042408f939a089c042c0e112fd01960678065010a135c128809913ae023c4bf409988be098c10e826101ba02ec04c402f93da279c4ee89e9005e000c4e68b790b76171c2b0833513d500be4f389f315a217142c389cd05b200ba058c45f0559023e176835680e701cc4c9406f828a052c075402980520a0c030406584920fca02cc08f021d005e0ba816e8007016450e89fb002e000c4e3405993f6005c0f889c6802f016450e89fb1316286c0e9801700c9016622f82b1085a286c4c58a170172213c2e489fb09e20a5c14f8231004a0382001c1eb0006282a00bc485142e)) (q (ReplayFast.packedGroup 5 0x43a68001006a0014033801b001a0a34012807f0036003414d882d0fd620a408082af023a0162000c017006a00b4011800100061ed40028291001d000e29380ad07ee000c03280330442038c017400387ee149c00d805308fe003400183ab04d61f82000c013003e000400d802f85360032011c023003e00c400040238a3e108c3d083f7005e008c029804f0916121c037806501220bd421c8435086e03d201ac02d0e2a00b402a87590063014c017c2c7000500b61478029800a003e007802580220b5a010c00108461e8401d8056803b001c2bb80118022008400740118016009400382c70052172c42782bd002a0a6401c8049001a00441378003005a00c400b805300390096012802980f2001c017800a804b01c42e58adb109e0c4c01a800900160b3414c800d00520092016c03707ee00c2010c3b700090056147884e8023003419e8126801b1f340068133002a00f4008806d02a61852008c05f00221f3400680150c2a001c3e884cb00160b341b684f7090a0d641fb878480231f3400a852d001a04cc00884f30c29004601682e30bf213240108246801b0054005800d0022017414e806c802300340058011053a1e2c006800b00220a743e6872d01161f42006c7cd09aa017c27d815300160a3c00687c308ae1eda006c04100be003c04f800b0f9a13ec21184d505960b1c00384790bf617e42fe85690b1e10c430d82a1001a01f405581f503a605fc554400d86da08a409480eb02aa005c07d80df001a0442020c7cd0326017a01dc6150eb9000600087a280730004043403780020a1a018c0010511007e0008062803b00040284019800220c200ac0010f9d004e0008832800b0004002400f809600060048000801b00543c2400b802e007c005801f009a003400b400b964a016a000c0ff00160002006c2bf0b6a156c59281b716ae0182005c009109e0064230845b01fe0c5c03b85cb001a083414c828f0062071c15e802901ae0a8c005801301d2009407d82cf0fa20c7c0408003001e005c3c2809b0f99003618b807d003e2c9440b8061001a2002007c72d00da014c3c540038006001c4dc4003883e007401b841f037618744c989b3083e0af4001817f046a08dc00e800f135d000601b8000803f1fc40218795002e022c3fa401580a6017a009c01f00d5002e005884e800f232427888c908be021c22f88c9008a032401c8013000a0a4414d8007008201ec30e801503fa01cc00b805300d200ea003c8c908be004c14d80450192024c01c82d90096021400a80070f09011622f80830009002602280c7008d001e0038008810f001c05e4021800e0082020c0070081) (ReplayFast.packedGroup 2 0x1600a400a800104fe009a000c00300520a340068291058e0004016800506760cd426882c101f100160018029051a00fc006400380520a340068291058e0054016833d06720ccc2688003000e0044093861d00560082001c00704fe061a000c001003200d403a87a10006108c004801c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15829 : (runProg 6 (evenMask 217) (s15829,get4 s15829 0) p15829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h38 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15829 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R (R Z7050 u82 82) u116 116),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R Z269 u38 38),(R Z6062 u98 98),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 Z1479 94),(R Z7411 u28 28),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u113 Z2956 113),(R Z4168 u107 107)⟩,⟨⟨(R u15 Z519 15),(R Z6304 u28 28),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1919 u102 102),(R u63 Z3241 63),(R (R Z4890 u107 107) u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z6727 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2384,Z3489,(R Z5214 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5824 u107 107) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1251,(R Z7136 u98 98),Z1251,Z1251⟩,(R u22 Z2762 22),Z3832⟩,⟨⟨Z349,(R Z6130 u98 98),Z349,Z349⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z7596 u98 98),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u63 Z3023 63),Z4404⟩,⟨⟨(R u15 Z634 15),Z6444,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2095,(R u63 Z3266 63),(R (R (R Z4933 u76 76) u84 84) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6769 u68 68) u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2509 49),Z3572,(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5918 u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7215 u28 28) u82 82),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u127 Z2841 127),Z3876⟩,⟨⟨(R u1 Z415 1),(R Z6184 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1628 u24 24) u28 28) u30 30),(R u63 Z3128 63),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R Z694 u30 30),(R (R Z6558 u98 98) u116 116),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2203,Z3325,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩,⟨⟨Z961,(R (R Z6878 u68 68) u116 116),Z961,Z961⟩,(R u113 Z2532 113),Z3637,(R (R Z5504 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5992 u68 68) u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1381,(R (R Z7255 u82 82) u98 98),Z1381,Z1381⟩,(R u104 (R u88 Z2905 88) 104),Z4048⟩,⟨⟨Z460,Z6242,Z460,Z460⟩,(R (R Z1735 u36 36) u38 38),(R Z3200 u30 30),(R Z4764 u112 112)⟩,⟨⟨(R u15 Z733 15),Z6628,(R u15 Z733 15),(R u15 Z733 15)⟩,Z2321,Z3418,(R Z5109 u107 107)⟩,⟨⟨(R Z1070 u86 86),(R Z6943 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3716,(R (R Z5639 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z7067,Z1181,Z1181⟩,(R u49 Z2719 49),Z3773⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6072,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u94 Z1483 94),(R Z7426 u28 28),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2969,Z4188⟩,⟨⟨(R u79 Z555 79),Z6328,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1977,(R u127 Z3250 127),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z6735 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3498,(R Z5232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5834 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1261,(R Z7173 u82 82),Z1261,Z1261⟩,(R Z2801 u86 86),Z3848⟩,⟨⟨(R Z374 u24 24),Z6140,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z7650 u28 28) u98 98),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R u127 Z3057 127),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R u79 Z648 79),(R Z6464 u28 28),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2107 u42 42),(R u63 Z3270 63),(R (R Z4975 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6789 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2516 49),Z3591,(R (R Z5288 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5942 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1320 94),(R Z7225 u82 82),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2860,Z3881⟩,⟨⟨(R u1 Z426 1),(R (R Z6198 u82 82) u99 99),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u94 Z1645 94),(R u127 Z3152 127),(R Z4692 u107 107)⟩,⟨⟨(R u94 Z707 94),(R Z6568 u98 98),(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z2212 u44 44),Z3351,(R (R Z5049 u76 76) u124 124)⟩,⟨⟨(R Z967 u84 84),Z6900,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u113 Z2540 113),Z3647,(R (R (R Z5553 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6000 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1393,(R (R Z7287 u82 82) u116 116),Z1393,Z1393⟩,(R u49 Z2926 49),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z481 u42 42),(R Z6256 u98 98),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1783,(R u94 Z3213 94),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u15 Z741 15),Z6672,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2345,Z3434,Z5147⟩,⟨⟨Z1075,(R Z6974 u28 28),Z1075,Z1075⟩,(R u49 Z2597 49),Z3733,(R (R Z5677 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1228 88),(R Z7097 u98 98),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2733 113),Z3813⟩,⟨⟨(R u15 Z315 15),(R Z6092 u116 116),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1530 94),(R Z7432 u28 28),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R Z2986 u42 42),(R (R Z4248 u84 84) u124 124)⟩,⟨⟨(R Z587 u44 44),(R Z6404 u28 28),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z2001 u40 40),(R u127 Z3255 127),(R Z4913 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z6751 u68 68) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3531,(R (R Z5254 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5869 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1286,(R (R Z7179 u82 82) u99 99),Z1286,Z1286⟩,(R (R Z2805 u86 86) u102 102),Z3861⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6164,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7687 u28 28),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3082,(R (R Z4520 u38 38) u102 102)⟩,⟨⟨Z669,(R Z6488 u28 28),Z669,Z669⟩,(R u108 (R u106 Z2163 106) 108),(R u63 Z3274 63),(R (R (R Z5003 u38 38) u76 76) u102 102)⟩,⟨⟨Z888,(R Z6817 u68 68),Z888,Z888⟩,(R u49 Z2522 49),Z3615,(R (R Z5307 u84 84) u112 112)⟩⟩,⟨⟨⟨Z155,(R (R Z5964 u68 68) u82 82),Z155,Z155⟩,⟨Z1341,(R (R Z7230 u28 28) u82 82),Z1341,Z1341⟩,(R (R Z2882 u24 24) u40 40),Z3902⟩,⟨⟨(R u65 Z441 65),(R Z6212 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3166 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u94 Z714 94),(R (R Z6592 u99 99) u116 116),(R u94 Z714 94),(R u94 Z714 94)⟩,Z2301,Z3359,(R Z5059 u84 84)⟩,⟨⟨Z980,(R (R Z6914 u82 82) u116 116),Z980,Z980⟩,(R u49 Z2545 49),Z3668,(R (R (R Z5557 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6024 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z7298 u99 99),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u49 Z2932 49),(R Z4104 u76 76)⟩,⟨⟨(R Z485 u42 42),Z6272,(R Z485 u42 42),(R Z485 u42 42)⟩,Z1885,(R u94 Z3221 94),(R Z4820 u107 107)⟩,⟨⟨(R u79 Z746 79),(R Z6702 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2352,Z3456,(R (R (R Z5161 u38 38) u102 102) u112 112)⟩,⟨⟨(R u22 Z1095 22),(R Z6980 u28 28),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R (R Z2645 u99 99) u116 116),Z3745,(R (R (R Z5721 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z7114 u28 28),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u113 Z2744 113),Z3828⟩,⟨⟨(R u79 Z335 79),Z6106,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1538 94),(R Z7574 u28 28),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u106 Z3010 106),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z6428,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u104 (R u100 Z2063 100) 104),(R u127 Z3260 127),(R (R Z4923 u76 76) u84 84)⟩,⟨⟨(R u79 Z787 79),(R (R Z6762 u68 68) u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2476 u40 40) u44 44),Z3559,(R (R Z5264 u84 84) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5886 u82 82),Z88,Z88⟩,⟨Z1297,(R (R Z7190 u28 28) u82 82),Z1297,Z1297⟩,(R u63 Z2814 63),Z3868⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z6172 u82 82),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7768 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z3096 u28 28) u44 44),(R (R (R Z4605 u38 38) u102 102) u112 112)⟩,⟨⟨Z684,(R Z6537 u98 98),Z684,Z684⟩,(R u108 (R u106 Z2174 106) 108),Z3317,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩,⟨⟨Z924,(R (R Z6827 u28 28) u68 68),Z924,Z924⟩,(R u113 Z2527 113),Z3620,(R (R Z5473 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5972 u68 68),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1370,(R (R Z7236 u28 28) u82 82),Z1370,Z1370⟩,(R u88 Z2889 88),Z3996⟩,⟨⟨(R u65 Z450 65),(R Z6226 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3189,(R Z4737 u76 76)⟩,⟨⟨(R u15 Z728 15),Z6608,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2313,Z3395,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨(R u22 Z1026 22),(R Z6923 u99 99),(R u22 Z1026 22),(R u22 Z1026 22)⟩,(R u49 Z2549 49),Z3697,(R Z5581 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6040,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R Z7341 u28 28),Z1447,Z1447⟩,(R u113 Z2947 113),Z4136⟩,⟨⟨(R Z506 u76 76),Z6290,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1894 u38 38),(R u63 Z3232 63),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R u79 Z750 79),(R (R Z6714 u68 68) u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z2370 u38 38) u42 42),Z3464,(R Z5166 u107 107)⟩,⟨⟨(R Z1153 u24 24),(R Z7037 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2668 u36 36),Z3759,Z5731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5793 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R Z7051 u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R Z294 u86 86),(R Z6064 u98 98),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1480 94),Z7422,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2958 113),Z4172⟩,⟨⟨(R u15 Z525 15),(R Z6310 u98 98),(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1920 u102 102),(R u63 Z3247 63),(R Z4898 u112 112)⟩,⟨⟨(R u15 Z759 15),(R (R Z6728 u68 68) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u106 Z2393 106),Z3493,(R Z5221 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5828 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R Z7144 u99 99),Z1254,Z1254⟩,(R u22 Z2768 22),Z3842⟩,⟨⟨Z353,(R Z6132 u98 98),Z353,Z353⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z7604 u99 99),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,(R u63 Z3024 63),(R Z4408 u112 112)⟩,⟨⟨(R u79 Z645 79),Z6448,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2096,(R u63 Z3267 63),(R (R (R Z4957 u38 38) u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6775 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2511 49),Z3575,(R (R (R Z5282 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5922,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1315 94),(R (R Z7217 u82 82) u98 98),(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u127 Z2852 127),Z3877⟩,⟨⟨(R u1 Z421 1),(R (R Z6188 u28 28) u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1629 u28 28) u30 30),(R u63 Z3138 63),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z695 u30 30),(R (R Z6560 u98 98) u116 116),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2204,Z3326,(R Z5031 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z6881 u68 68) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u113 Z2534 113),Z3639,(R (R Z5523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5994 u68 68) u99 99),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1382,(R (R Z7256 u82 82) u98 98),Z1382,Z1382⟩,Z2912,(R Z4052 u76 76)⟩,⟨⟨Z471,Z6244,Z471,Z471⟩,(R (R Z1736 u36 36) u42 42),(R Z3201 u30 30),(R Z4770 u84 84)⟩,⟨⟨(R u15 Z735 15),Z6660,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2342,Z3420,(R Z5111 u112 112)⟩,⟨⟨(R Z1071 u86 86),(R Z6959 u28 28),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2594,Z3719,(R (R Z5648 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1216 88),(R Z7070 u28 28),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2727 113),Z3774⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6080,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1499,(R Z7428 u28 28),Z1499,Z1499⟩,Z2976,(R Z4200 u84 84)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6336,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1989,(R u127 Z3251 127),(R Z4907 u76 76)⟩,⟨⟨(R u15 Z763 15),(R (R Z6736 u28 28) u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3506,(R Z5234 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5853 u107 107) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1282,(R Z7175 u82 82),Z1282,Z1282⟩,(R (R Z2802 u86 86) u102 102),Z3854⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6148,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1553,(R (R Z7682 u28 28) u116 116),Z1553,Z1553⟩,(R u127 Z3062 127),Z4496⟩,⟨⟨(R u79 Z657 79),(R Z6472 u28 28),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2108 u42 42),(R u63 Z3271 63),(R Z4976 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6790 u68 68) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u49 Z2517 49),Z3596,(R Z5291 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5956 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1321 94),(R Z7226 u82 82),(R u94 Z1321 94),(R u94 Z1321 94)⟩,Z2870,Z3883⟩,⟨⟨(R u65 Z434 65),(R (R Z6200 u82 82) u99 99),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 (R u88 Z1646 88) 94),(R u127 Z3153 127),(R Z4696 u112 112)⟩,⟨⟨(R u94 Z709 94),(R Z6572 u99 99),(R u94 Z709 94),(R u94 Z709 94)⟩,(R Z2214 u44 44),Z3352,(R Z5050 u76 76)⟩,⟨⟨Z969,(R Z6901 u82 82),Z969,Z969⟩,Z2541,Z3649,(R (R Z5554 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6008 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1421,(R (R Z7290 u82 82) u116 116),Z1421,Z1421⟩,(R u49 Z2927 49),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z482 u42 42),(R Z6260 u99 99),(R Z482 u42 42),(R Z482 u42 42)⟩,(R Z1788 u36 36),(R u94 Z3216 94),(R (R Z4782 u84 84) u124 124)⟩,⟨⟨(R u79 Z742 79),(R Z6692 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2347,Z3436,(R (R Z5157 u38 38) u102 102)⟩,⟨⟨(R u22 Z1082 22),(R Z6976 u28 28),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u49 Z2598 49),Z3737,(R Z5704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5810 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z7098 u99 99),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u113 Z2738 113),Z3823⟩,⟨⟨(R u15 Z318 15),Z6096,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1532 94),(R Z7433 u28 28),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R Z2989 u42 42),(R Z4252 u84 84)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6412 u98 98),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u104 Z2006 104),(R u127 Z3256 127),(R Z4916 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z6752 u28 28) u68 68) u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3536,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5870 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1287,(R Z7184 u82 82),Z1287,Z1287⟩,Z2806,Z3863⟩,⟨⟨(R u88 Z382 88),Z6166,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7733 u98 98) u99 99),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3092 u44 44),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z671,(R Z6492 u28 28),Z671,Z671⟩,(R u108 (R u106 Z2165 106) 108),(R u127 Z3292 127),(R (R Z5008 u76 76) u112 112)⟩,⟨⟨Z917,(R (R (R Z6819 u28 28) u68 68) u98 98),Z917,Z917⟩,(R u49 Z2524 49),Z3616,(R (R (R Z5308 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨Z158,(R Z5966 u68 68),Z158,Z158⟩,⟨(R Z1364 u28 28),(R (R Z7232 u28 28) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z3938 u38 38) u102 102)⟩,⟨⟨(R u65 Z446 65),(R Z6220 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1675 1) 49),Z3175,(R Z4720 u112 112)⟩,⟨⟨(R u94 Z717 94),(R Z6594 u99 99),(R u94 Z717 94),(R u94 Z717 94)⟩,Z2302,Z3375,(R Z5062 u84 84)⟩,⟨⟨Z986,(R Z6916 u82 82),Z986,Z986⟩,(R u49 Z2546 49),Z3680,(R (R Z5558 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6028 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z7304 u116 116),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u113 Z2940 113),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u106 Z492 106),Z6280,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1886,(R u94 Z3222 94),Z4821⟩,⟨⟨(R u79 Z747 79),(R Z6704 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2358,Z3458,(R (R Z5162 u38 38) u102 102)⟩,⟨⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z6981 u28 28),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,Z2656,Z3746,(R (R Z5722 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z7115 u28 28) u116 116),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2745 113),Z3829⟩,⟨⟨(R u79 Z340 79),Z6112,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1539 94),(R (R Z7575 u28 28) u116 116),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z3013 u124 124),Z4360⟩,⟨⟨Z618,Z6436,Z618,Z618⟩,(R u104 (R u100 Z2075 100) 104),(R u127 Z3261 127),(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R u79 Z792 79),(R (R Z6763 u68 68) u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2477 u44 44),Z3560,(R Z5265 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5887 u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1298,(R (R Z7192 u82 82) u98 98),Z1298,Z1298⟩,(R u63 Z2815 63),Z3873⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z6174 u82 82),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,(R u127 (R u79 Z1599 79) 127),(R (R Z3097 u28 28) u44 44),(R (R (R Z4606 u38 38) u102 102) u112 112)⟩,⟨⟨Z686,(R Z6540 u98 98),Z686,Z686⟩,(R u108 (R u106 Z2175 106) 108),Z3318,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112)⟩,⟨⟨Z940,(R (R Z6828 u28 28) u68 68),Z940,Z940⟩,(R u113 Z2528 113),Z3632,(R (R (R Z5477 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5980 u68 68),Z194,Z194⟩,⟨Z1375,(R (R Z7237 u28 28) u82 82),Z1375,Z1375⟩,(R u104 (R u88 Z2895 88) 104),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u65 Z452 65),(R Z6228 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3191,(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z729 15),Z6616,(R u15 Z729 15),(R u15 Z729 15)⟩,Z2314,Z3397,(R Z5070 u84 84)⟩,⟨⟨(R u22 Z1027 22),(R Z6929 u116 116),(R u22 Z1027 22),(R u22 Z1027 22)⟩,(R u49 Z2550 49),Z3699,(R (R Z5589 u38 38) u102 102)⟩⟩,⟨⟨⟨Z244,Z6044,Z244,Z244⟩,⟨(R Z1470 u30 30),(R Z7368 u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2952 113),Z4144⟩,⟨⟨Z512,Z6292,Z512,Z512⟩,(R Z1896 u38 38),(R u63 Z3234 63),(R (R (R Z4872 u38 38) u102 102) u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6715 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2373 u38 38) u42 42),Z3465,(R Z5185 u124 124)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7041 u28 28) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2670 u36 36),Z3760,(R Z5749 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),(R Z7052 u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2712 49),Z3765⟩,⟨⟨(R Z295 u102 102),(R Z6066 u99 99),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1481 94),(R (R Z7424 u28 28) u98 98),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2965,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z6312 u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1922 u102 102),(R u127 Z3248 127),(R (R Z4899 u112 112) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z6729 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2398 u102 102) u112 112),Z3495,(R (R (R Z5226 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5830 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1259,(R Z7171 u116 116),Z1259,Z1259⟩,(R Z2774 u38 38),Z3843⟩,⟨⟨Z354,(R Z6134 u99 99),Z354,Z354⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z7631 u116 116),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u63 Z3025 63),Z4412⟩,⟨⟨(R u79 Z646 79),(R (R Z6456 u28 28) u98 98),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2104 u42 42),(R u63 Z3268 63),(R (R (R Z4970 u38 38) u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6777 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2514 49),Z3578,(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5930,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1317,(R (R Z7218 u82 82) u99 99),Z1317,Z1317⟩,Z2855,Z3879⟩,⟨⟨(R u1 Z423 1),(R (R Z6194 u82 82) u98 98),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1630 u24 24) u30 30),(R u63 Z3140 63),Z4648⟩,⟨⟨(R u94 Z703 94),(R Z6562 u98 98),(R u94 Z703 94),(R u94 Z703 94)⟩,(R Z2210 u44 44),Z3327,(R (R Z5032 u76 76) u112 112)⟩,⟨⟨(R Z965 u84 84),(R Z6884 u82 82),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u113 Z2535 113),Z3641,(R (R Z5533 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5996 u68 68) u99 99),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1387,(R (R Z7264 u82 82) u99 99),Z1387,Z1387⟩,(R u49 Z2920 49),(R Z4068 u76 76)⟩,⟨⟨Z473,(R Z6246 u28 28),Z473,Z473⟩,(R (R Z1737 u38 38) u42 42),(R u94 Z3210 94),(R Z4771 u84 84)⟩,⟨⟨(R u15 Z736 15),(R Z6664 u116 116),(R u15 Z736 15),(R u15 Z736 15)⟩,Z2343,Z3432,(R (R Z5139 u38 38) u102 102)⟩,⟨⟨(R Z1072 u86 86),Z6970,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2595 49),Z3722,(R (R Z5654 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1217 88),Z7081,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2731 113),Z3794⟩,⟨⟨(R u15 Z308 15),Z6088,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1527 94),(R Z7430 u28 28),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2978,(R (R (R Z4218 u38 38) u84 84) u102 102)⟩,⟨⟨Z567,(R Z6340 u116 116),Z567,Z567⟩,Z1990,(R u127 Z3253 127),(R Z4910 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z6747 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3527,(R (R Z5243 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5859 u107 107) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R Z7176 u28 28) u82 82),Z1283,Z1283⟩,(R (R Z2803 u86 86) u102 102),Z3858⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6156,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7684 u28 28),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z3068 u107 107) u124 124),Z4512⟩,⟨⟨(R u79 Z659 79),(R Z6480 u28 28),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u106 Z2115 106),(R u63 Z3272 63),(R Z4978 u76 76)⟩,⟨⟨(R u22 Z875 22),(R Z6791 u68 68),(R u22 Z875 22),(R u22 Z875 22)⟩,(R u49 Z2518 49),Z3613,(R (R Z5303 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z5960 u68 68),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u94 Z1326 94),(R (R (R Z7228 u28 28) u82 82) u98 98),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R Z2880 u40 40),Z3884⟩,⟨⟨(R u65 Z437 65),(R Z6202 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 (R u88 Z1647 88) 94),(R u127 Z3162 127),(R Z4704 u124 124)⟩,⟨⟨(R u94 Z711 94),(R Z6580 u99 99),(R u94 Z711 94),(R u94 Z711 94)⟩,Z2295,Z3353,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨Z973,(R (R Z6905 u28 28) u82 82),Z973,Z973⟩,(R u49 Z2543 49),Z3661,(R (R (R Z5555 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6016 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z7291 u82 82) u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u49 Z2929 49),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R Z483 u42 42),Z6264,(R Z483 u42 42),(R Z483 u42 42)⟩,(R Z1789 u36 36),(R u94 Z3218 94),(R Z4783 u84 84)⟩,⟨⟨(R u79 Z743 79),Z6696,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2348,Z3437,(R (R (R Z5159 u38 38) u102 102) u107 107)⟩,⟨⟨(R u22 Z1083 22),(R Z6978 u28 28),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u113 Z2633 113),Z3739,(R (R Z5717 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7105,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u113 Z2739 113),Z3826⟩,⟨⟨(R u15 Z320 15),Z6100,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1533 94),(R Z7451 u98 98),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R Z2990 u42 42),Z4324⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z6416 u99 99),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z2029 u99 99),(R u127 Z3257 127),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2470,Z3542,(R (R (R Z5259 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5871 u112 112) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,(R Z7186 u82 82),Z1288,Z1288⟩,(R u63 Z2808 63),Z3864⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6168,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7766 u98 98) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z3093 u28 28),(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨Z678,(R (R Z6534 u98 98) u99 99),Z678,Z678⟩,(R u108 (R u106 Z2166 106) 108),(R u127 Z3299 127),(R (R (R Z5021 u38 38) u76 76) u102 102)⟩,⟨⟨Z922,(R (R Z6825 u28 28) u68 68),Z922,Z922⟩,(R u113 Z2525 113),Z3618,(R (R Z5309 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5968 u68 68),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1366 u28 28),(R (R Z7234 u28 28) u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2884 u24 24) u40 40),Z3970⟩,⟨⟨(R u65 Z447 65),(R (R Z6222 u82 82) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1678 1) 49),Z3177,(R Z4724 u124 124)⟩,⟨⟨Z719,(R Z6596 u99 99),Z719,Z719⟩,Z2303,Z3380,(R (R (R Z5064 u38 38) u84 84) u102 102)⟩,⟨⟨Z1023,Z6917,Z1023,Z1023⟩,(R u49 Z2547 49),Z3686,(R Z5574 u107 107)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z7331,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u113 Z2943 113),(R Z4120 u76 76)⟩,⟨⟨(R u106 Z503 106),(R Z6282 u116 116),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1891,(R u94 Z3223 94),(R Z4822 u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z6708 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2364,Z3460,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z6999 u98 98),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,Z2662,Z3756,(R (R (R Z5723 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5815 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z7116 u28 28),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2750,Z3830⟩,⟨⟨(R u79 Z343 79),Z6120,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1542 94),(R Z7576 u28 28),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z3018,Z4368⟩,⟨⟨(R u15 Z621 15),(R Z6440 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R u127 Z3263 127),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6764 u68 68),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R Z2478 u40 40),Z3561,(R (R (R Z5277 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5890,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1308,(R (R Z7199 u82 82) u116 116),Z1308,Z1308⟩,(R u63 Z2820 63),Z3874⟩,⟨⟨Z406,(R Z6176 u82 82),Z406,Z406⟩,Z1606,Z3124,(R (R (R Z4607 u38 38) u102 102) u112 112)⟩,⟨⟨Z689,(R Z6548 u98 98),Z689,Z689⟩,(R u108 (R u106 Z2178 106) 108),Z3320,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩,⟨⟨Z941,(R (R (R Z6839 u68 68) u98 98) u99 99),Z941,Z941⟩,(R u113 Z2530 113),Z3633,(R (R Z5478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5984 u28 28) u68 68),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1376,(R (R Z7253 u82 82) u98 98),Z1376,Z1376⟩,(R u88 Z2900 88),(R Z4033 u112 112)⟩,⟨⟨Z455,(R Z6232 u82 82),Z455,Z455⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),Z3194,Z4754⟩,⟨⟨(R u15 Z731 15),(R Z6620 u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2318,Z3412,(R Z5072 u84 84)⟩,⟨⟨Z1063,(R Z6934 u28 28),Z1063,Z1063⟩,(R u49 Z2551 49),Z3701,(R (R (R Z5621 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨Z247,Z6052,Z247,Z247⟩,⟨(R Z1471 u30 30),(R Z7392 u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2953 113),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u15 Z513 15),Z6298,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1912,(R u63 Z3237 63),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u79 Z753 79),(R Z6716 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u106 Z2380 106),Z3467,(R Z5208 u84 84)⟩,⟨⟨(R u88 Z1156 88),(R (R Z7043 u82 82) u98 98),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R Z2671 u36 36),Z3761,Z5751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1168,(R Z7056 u28 28),Z1168,Z1168⟩,(R u49 Z2717 49),Z3771⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6068 u99 99),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u94 Z1482 94),(R (R Z7425 u28 28) u99 99),(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2966,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z550 79),(R Z6316 u99 99),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1923,(R u127 Z3249 127),(R Z4900 u112 112)⟩,⟨⟨(R u15 Z761 15),(R (R Z6731 u68 68) u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2401,Z3496,(R (R Z5231 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5833 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1260,Z7172,Z1260,Z1260⟩,(R Z2800 u102 102),Z3847⟩,⟨⟨Z364,(R Z6136 u99 99),Z364,Z364⟩,⟨(R u94 (R Z1551 u86 86) 94),Z7632,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u63 Z3037 63),Z4420⟩,⟨⟨(R u79 Z647 79),(R (R Z6460 u28 28) u99 99),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2105 u42 42),(R u63 Z3269 63),(R Z4974 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6781 u28 28) u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2515 49),Z3589,(R (R (R Z5284 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5938,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1318,(R (R Z7224 u82 82) u116 116),Z1318,Z1318⟩,Z2859,Z3880⟩,⟨⟨(R u1 Z424 1),(R (R Z6196 u82 82) u98 98),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u94 (R u88 Z1643 88) 94),(R u127 Z3151 127),(R Z4676 u107 107)⟩,⟨⟨(R u94 Z705 94),(R Z6564 u98 98),(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z2211 u44 44),Z3328,(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z6889 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u113 Z2537 113),Z3642,(R (R Z5551 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5998 u68 68),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1389,(R (R Z7280 u82 82) u116 116),Z1389,Z1389⟩,(R u49 Z2921 49),(R (R (R Z4085 u38 38) u76 76) u102 102)⟩,⟨⟨Z480,(R Z6248 u28 28),Z480,Z480⟩,Z1782,(R u94 Z3212 94),(R (R (R Z4775 u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z738 15),Z6668,(R u15 Z738 15),(R u15 Z738 15)⟩,Z2344,Z3433,(R Z5144 u112 112)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6972 u28 28) u98 98),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2596 49),Z3724,(R (R (R Z5676 u38 38) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5808 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1218 88),(R Z7095 u28 28),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2732 113),Z3799⟩,⟨⟨(R u15 Z309 15),(R Z6090 u116 116),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1529 94),(R (R Z7431 u28 28) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2980,(R (R Z4231 u84 84) u107 107)⟩,⟨⟨Z576,Z6344,Z576,Z576⟩,Z1993,(R u127 Z3254 127),(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R Z6749 u68 68) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3528,(R (R (R Z5249 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5864 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1285,(R (R Z7178 u82 82) u98 98),Z1285,Z1285⟩,(R (R Z2804 u86 86) u102 102),Z3860⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6160 u116 116),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7685 u28 28) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3073,(R (R Z4518 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z6484 u28 28) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2135 u107 107),(R u63 Z3273 63),(R (R (R Z4993 u38 38) u76 76) u102 102)⟩,⟨⟨(R u22 Z877 22),(R (R Z6806 u28 28) u68 68),(R u22 Z877 22),(R u22 Z877 22)⟩,(R u49 Z2520 49),Z3614,(R Z5306 u84 84)⟩⟩,⟨⟨⟨Z149,(R (R Z5962 u68 68) u82 82),Z149,Z149⟩,⟨(R u94 Z1327 94),(R (R (R Z7229 u28 28) u82 82) u99 99),(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R Z2881 u24 24),Z3885⟩,⟨⟨(R u65 Z440 65),(R Z6204 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1659,(R u127 Z3164 127),Z4708⟩,⟨⟨(R u94 Z713 94),(R Z6588 u99 99),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2300,Z3357,(R (R Z5053 u76 76) u112 112)⟩,⟨⟨Z974,(R (R Z6907 u82 82) u98 98),Z974,Z974⟩,(R u49 Z2544 49),Z3666,(R (R Z5556 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6022 u68 68),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z7292 u82 82),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u49 Z2930 49),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R Z484 u42 42),Z6270,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1871,(R u94 Z3219 94),(R (R Z4817 u38 38) u102 102)⟩,⟨⟨(R u79 Z744 79),Z6700,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2351,Z3452,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R u22 Z1086 22),(R (R Z6979 u28 28) u116 116),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2635 113),Z3741,(R (R Z5720 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z7108 u28 28) u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2743 113),Z3827⟩,⟨⟨(R u79 Z331 79),(R Z6104 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1536 94),(R Z7486 u116 116),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z3009,(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z6420,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u104 (R u100 Z2062 100) 104),(R u127 Z3258 127),(R Z4920 u76 76)⟩,⟨⟨(R u79 Z786 79),(R (R Z6760 u68 68) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2475 u40 40) u44 44),Z3553,(R Z5260 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z5882,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1296,(R Z7187 u82 82),Z1296,Z1296⟩,(R u63 Z2811 63),Z3866⟩,⟨⟨(R u88 Z393 88),(R Z6170 u82 82),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7767 u98 98) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z3094 u28 28) u44 44),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z680,(R (R Z6536 u98 98) u99 99),Z680,Z680⟩,(R u106 Z2172 106),(R (R Z3316 u112 112) u124 124),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107)⟩,⟨⟨Z923,(R (R (R Z6826 u28 28) u68 68) u116 116),Z923,Z923⟩,(R u113 Z2526 113),Z3619,(R (R Z5422 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5970 u68 68),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1369,(R (R (R Z7235 u28 28) u82 82) u116 116),Z1369,Z1369⟩,(R (R Z2885 u24 24) u40 40),Z3980⟩,⟨⟨(R u65 Z449 65),(R (R Z6224 u82 82) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1679 1) 49),Z3183,(R Z4732 u124 124)⟩,⟨⟨(R u15 Z727 15),(R Z6600 u99 99),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2312,Z3392,(R Z5068 u84 84)⟩,⟨⟨(R u22 Z1025 22),(R Z6920 u28 28),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u49 Z2548 49),Z3688,(R Z5577 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6036 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z7340 u28 28) u116 116),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R u113 Z2946 113),Z4132⟩,⟨⟨(R u106 Z504 106),Z6288,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1893 u38 38),Z3224,Z4825⟩,⟨⟨(R u79 Z749 79),(R Z6713 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2369 u38 38) u42 42),Z3463,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨Z1129,(R Z7034 u116 116),Z1129,Z1129⟩,Z2665,Z3758,(R (R Z5724 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,(R Z7117 u28 28),Z1236,Z1236⟩,Z2753,Z3831⟩,⟨⟨(R u79 Z346 79),(R Z6124 u28 28),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1545 94),(R Z7577 u28 28),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u63 Z3019 63),(R (R Z4388 u38 38) u102 102)⟩,⟨⟨(R u15 Z622 15),Z6442,(R u15 Z622 15),(R u15 Z622 15)⟩,Z2083,(R u63 Z3265 63),(R (R Z4932 u76 76) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6767 u28 28) u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2479 u40 40) u44 44),Z3566,(R (R (R Z5280 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5914 u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7201 u82 82),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u63 Z2826 63),Z3875⟩,⟨⟨(R u1 Z414 1),(R Z6182 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1627 u24 24) u28 28) u30 30),(R u63 Z3127 63),(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨(R Z692 u30 30),(R Z6556 u98 98),(R Z692 u30 30),(R Z692 u30 30)⟩,(R u106 (R Z2187 u98 98) 106),Z3324,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124)⟩,⟨⟨Z960,(R (R (R Z6845 u68 68) u98 98) u116 116),Z960,Z960⟩,(R u113 Z2531 113),Z3635,(R (R (R Z5479 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5990 u68 68) u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1377,(R (R (R Z7254 u82 82) u98 98) u116 116),Z1377,Z1377⟩,(R u104 (R u88 Z2901 88) 104),(R Z4044 u124 124)⟩,⟨⟨Z459,Z6236,Z459,Z459⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z3199 u30 30),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),Z6624,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2319,Z3417,(R (R Z5106 u38 38) u102 102)⟩,⟨⟨Z1064,(R Z6936 u98 98),Z1064,Z1064⟩,(R u113 Z2572 113),Z3703,(R (R (R Z5623 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6056 u28 28),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u94 Z1478 94),(R Z7395 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2955 113),Z4160⟩,⟨⟨(R u15 Z518 15),(R Z6301 u28 28),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1918 u102 102),(R u63 Z3238 63),(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨(R u79 Z754 79),(R (R Z6719 u28 28) u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u106 Z2381 106),Z3488,(R (R (R Z5213 u38 38) u84 84) u102 102)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7044 u82 82) u99 99),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2700,Z3762,(R (R Z5791 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15829 ok15829)
