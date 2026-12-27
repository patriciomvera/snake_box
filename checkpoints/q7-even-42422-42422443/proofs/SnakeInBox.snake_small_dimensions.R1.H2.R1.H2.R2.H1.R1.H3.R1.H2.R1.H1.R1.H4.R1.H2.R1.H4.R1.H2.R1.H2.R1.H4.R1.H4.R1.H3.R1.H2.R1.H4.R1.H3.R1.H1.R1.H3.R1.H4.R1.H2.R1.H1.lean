import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s40676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 8560117987306438590472) (lf 90117)) (node (lf 15906349227) (lf 131954818703472) (lf 8560199080687033729084) (lf 15906349227)) (node (lf 16309215443) (lf 1117010363385823272) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159669) (lf 738667311078342668) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155085) (lf 3383707) (lf 1044912086343942156) (lf 1155085)) (node (lf 64325524299813) (lf 1080943082922541072) (lf 64325524299813) (lf 64325524299813)) (node (lf 1135030266232520908) (lf 131955086458932) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8255266907) (lf 1099000915631702052) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946378259) (lf 138549404860444) (lf 8560280132286187012132) (lf 1946378259)) (node (lf 68723839311931) (lf 9150512881256066826256) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 1135017070146060352) (lf 7047274535) (lf 7047274535)) (node (lf 2023663) (lf 101160975851576) (lf 2023663) (lf 2023663))) (node (node (lf 1400995) (lf 109963377926198) (lf 9002902914162754109482) (lf 1400995)) (node (lf 127556839325832) (lf 1008923970718318620) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175177963) (lf 1135039061183922288) (lf 16175177963) (lf 16175177963)) (node (lf 3522847) (lf 129749620613208) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73733) (lf 3318163) (lf 1044909887320686600) (lf 73733)) (node (lf 11142112669538808283150) (lf 136353133650040) (lf 9002920943954426413126) (lf 11142112669538808283150)) (node (lf 65426780905495) (lf 900819992709611566) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1004418175020449804) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 6936741473815424745508) (lf 5301985295)) (node (lf 101717107859607) (lf 7084333429808762830864) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709958095008) (lf 1117024657037197364) (lf 123709958095008) (lf 123709958095008)) (node (lf 68727329366109) (lf 1044940128051331110) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 131954482479144) (lf 7453286337776762372134) (lf 85837127663781805736280076)) (node (lf 516143) (lf 131948911853596) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 9150593972437638709312) (lf 62129454243881) (lf 62129454243881)) (node (lf 8657838145) (lf 103360469073980) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628003266567) (lf 1135014320695902262) (lf 8707709977384637136946) (lf 56628003266567)) (node (lf 129207314800843) (lf 13422198824) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 8855446079352376918102) (lf 7584211051) (lf 7584211051)) (node (lf 3440943) (lf 1099008059235991647) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 1974465) (lf 1080981569252753494) (lf 1974465) (lf 1974465)) (node (lf 50033349713947) (lf 9150593962542034059310) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 747687704472633380) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 1080971122617221136) (lf 6936804524210208047140) (lf 2214731789)) (node (lf 35737953542185) (lf 900819990696345616) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 1008918478931623990) (lf 1876131) (lf 1876131)) (node (lf 141304224719037) (lf 105014769680426) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 927848737299611694) (lf 846767995316830246) (lf 1319055)) (node (lf 17248559289) (lf 864793387331960860) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465828) (lf 1135020369217814606) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3252619) (lf 1044943978019749958) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 1135009371618508858) (lf 8707709980683172020280) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 109963645501480) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 860277697908342792) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391803) (lf 7453223270889304653832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812045835) (lf 3277173) (lf 8560090967907697573900) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 1117015865977405536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 1008911876090232884) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 945846088077295652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 107215269134364) (lf 9002857874867945439268) (lf 5838921751)) (node (lf 103916399648939) (lf 112163608985616) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 1008918479200059450) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 105015306551346) (lf 1007727) (lf 1007727))) (node (node (lf 6509830173) (lf 113262784528436) (lf 8560090984400371990570) (lf 6509830173)) (node (lf 118211393167559) (lf 119860189937692) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 963883583645859918) (lf 15906726059) (lf 15906726059)) (node (lf 3326221) (lf 115455096979538) (lf 3326221) (lf 3326221))) (node (node (lf 12550791339) (lf 1116998271643877440) (lf 1062950674377670712) (lf 12550791339)) (node (lf 1071978770998018190) (lf 119860189937704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 909832137216704520) (lf 7852679251) (lf 7852679251)) (node (lf 3260741) (lf 6936741458422261956616) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 7453331357280361742344) (lf 155655)) (node (lf 1548429) (lf 138551888470140) (lf 9002956967253887303740) (lf 1548429)) (node (lf 1810643) (lf 1117012562409111592) (lf 1810643) (lf 1810643)) (node (lf 68727329300533) (lf 860280996711710732) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1206973497100812292) (lf 3506559) (lf 6272640672762163413028) (lf 1206973497100812292)) (node (lf 1499191) (lf 837748699420753936) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1008919572671742004) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 1004400584578973734) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 100066497314856) (lf 9003074047650059616292) (lf 3959644179)) (node (lf 35738221977629) (lf 8265123208911926280208) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 1008918479602712640) (lf 16040927463) (lf 16040927463)) (node (lf 1958079) (lf 1004423675531460664) (lf 1958079) (lf 1958079))) (node (node (lf 55528894308389) (lf 927841589735833654) (lf 9003074050948594499626) (lf 55528894308389)) (node (lf 58829979639883) (lf 1080987063388209180) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 8855401038958056620110) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260709) (lf 134155384815704) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3490145) (lf 8707908112678497615880) (lf 1105927)) (node (lf 11745452199) (lf 1008919577168183374) (lf 9003074066341757288518) (lf 11745452199)) (node (lf 999917328870719638) (lf 900825490267832366) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 990896930777956364) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 109962102702096) (lf 765702102512386084) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 837748699420852240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 9297996782744185028662) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 1098983323579875366) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 138551552344104) (lf 8707664934791293583398) (lf 270351)) (node (lf 1564847) (lf 1116988373152940060) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 113263389507662) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050817) (lf 1004423675799896124) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005875364007) (lf 109964250529850) (lf 9002956961756329164850) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 119852807651368) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960495) (lf 9298167939321234718810) (lf 7449960495) (lf 7449960495)) (node (lf 3162419) (lf 6567671468958578475016) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 6936723446222775697420) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1135024764781297750) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1008906378532012084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122649) (lf 860285396368900132) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 828752497295687716) (lf 9731940489)) (node (lf 12953526455) (lf 9150404794865009737744) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 9150548930943806783542) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 1044957720505810986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 1008913530592428078) (lf 9002857875967457067046) (lf 1269903)) (node (lf 1728707) (lf 1080966172666970140) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449416) (lf 1117010368754810966) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 1062972120894373958) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999369) (lf 112163072270400) (lf 8560181064089500958776) (lf 57728185999369)) (node (lf 5302214727) (lf 1116994970222805032) (lf 5302214727) (lf 5302214727)) (node (lf 70926084186217) (lf 1004393985495842824) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522875) (lf 8707601867903835865096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 7305739392490930634764) (lf 5033517067)) (node (lf 133053122240674) (lf 1117024662070427760) (lf 133053122240674) (lf 133053122240674)) (node (lf 68725987057693) (lf 13691846708) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 122606553071652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 13691805724) (lf 8707755005684329529380) (lf 12282159239)) (node (lf 138001394393243) (lf 1008916277358231568) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564517) (lf 8265105217603160948794) (lf 7852564517) (lf 7852564517)) (node (lf 974943) (lf 1044957721042681906) (lf 974943) (lf 974943))) (node (node (lf 1319057) (lf 123156241842228) (lf 7453313361573549899818) (lf 1319057)) (node (lf 118210990497927) (lf 138551887888412) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1117005970976735310) (lf 16846250155) (lf 16846250155)) (node (lf 3490065) (lf 1044957723190165586) (lf 3490065) (lf 3490065))) (node (node (lf 15772115115) (lf 13691846819) (lf 9003002001051137835064) (lf 15772115115)) (node (lf 7583948817) (lf 138551887888424) (lf 7583948817) (lf 7583948817)) (node (lf 7718199347) (lf 122604674023432) (lf 7718199347) (lf 7718199347)) (node (lf 3211591) (lf 6936777487219280986120) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 8707709954294892953608) (lf 1138823)) (node (lf 15906349221) (lf 117661435977814) (lf 1098981670956761148) (lf 15906349221)) (node (lf 1761367) (lf 1117024657037197352) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 860288693293219852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472331) (lf 89619861569552) (lf 7453232293481722200100) (lf 13758472331)) (node (lf 65424633258007) (lf 927820693310341136) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 1080981565829988404) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 1004406082137194534) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 13423370280) (lf 7453250308979743342630) (lf 14698111115)) (node (lf 12953559227) (lf 9150666003643397701648) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 7896134310629814681664) (lf 16040911047) (lf 16040911047)) (node (lf 8658067569) (lf 1062972119954849848) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274414891845003001860) (lf 981891933365026870) (lf 828760193877082162) (lf 88255274414891845003001860)) (node (lf 1486246156383641610) (lf 1135043453861691420) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16980517101) (lf 9150593980134220103758) (lf 16980517101) (lf 16980517101)) (node (lf 3309863) (lf 1062972122370768988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 6567779557548658819084) (lf 4764803079)) (node (lf 16040452263) (lf 1117005968225271886) (lf 990907372917162066) (lf 16040452263)) (node (lf 66526963769431) (lf 1080973873409556526) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130803) (lf 1044957718492545036) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 6789203550022498926628) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 927820693310439440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 9150449851752004452406) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 860288695306485802) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 837765199141748782) (lf 7748461264554416341030) (lf 221199)) (node (lf 96718788228421268288241696) (lf 13422198812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 131955087179888) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952545) (lf 1044957721713770556) (lf 17248952545) (lf 17248952545))) (node (node (lf 1035923583015338118) (lf 963872585778118714) (lf 8707908135768241799218) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 864791188308672552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 9298276029010826690656) (lf 16175194343) (lf 16175194343)) (node (lf 3391797) (lf 8559919828922833928200) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 8560036924712169029644) (lf 9740061023700435124228)) (node (lf 63225878454323) (lf 1080983768276009050) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733373595) (lf 112162668757044) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 860290893927120932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570256915) (lf 107214061027356) (lf 9002839860469435924516) (lf 5570256915)) (node (lf 136352328261814) (lf 900825488254566416) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990819) (lf 918839889582620730) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131196) (lf 1099000916034355242) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564823) (lf 1116999921649516590) (lf 1098969576328855590) (lf 1564823)) (node (lf 21744091140) (lf 112163071459356) (lf 21744091140) (lf 21744091140)) (node (lf 7315742795) (lf 1117012567778066522) (lf 7315742795) (lf 7315742795)) (node (lf 3211529) (lf 122609103208522) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 963875884313002048) (lf 909828285704781880) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 927847081589604392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107241) (lf 1004400582565707784) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440961) (lf 6789149491433807593480) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 8707691942095406694412) (lf 11476770955)) (node (lf 31339638579237) (lf 1135043458626453624) (lf 31339638579237) (lf 31339638579237)) (node (lf 139103322218715) (lf 123158724870196) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315186360) (lf 1044940127917113380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1515671) (lf 119857706909724) (lf 8560199067492894195748) (lf 1515671)) (node (lf 7010609527555859234970) (lf 927853683088670736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241445) (lf 9298140900131284402234) (lf 15638241445) (lf 15638241445)) (node (lf 2105591) (lf 860290895269298232) (lf 2105591) (lf 2105591))) (node (node (lf 15101075617) (lf 136350381572148) (lf 8560118005998136262698) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 123158993305628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 1008926176989413466) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391773) (lf 1099000918718709842) (lf 3391773) (lf 3391773))) (node (node (lf 8633913991695749628042) (lf 117661167280214) (lf 7453376421863937851452) (lf 8633913991695749628042)) (node (lf 184725470298128) (lf 131955086458920) (lf 184725470298128) (lf 184725470298128)) (node (lf 16443662515) (lf 1044909887320743944) (lf 16443662515) (lf 16443662515)) (node (lf 3162443) (lf 8707664918298619166728) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597579) (lf 3473755) (lf 909801897425715208) (lf 1597579)) (node (lf 1433647) (lf 123158994116704) (lf 8707908141265799938108) (lf 1433647)) (node (lf 65426915254343) (lf 837765192095268910) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980582645) (lf 1004411577950584844) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973575) (lf 878297594512916496) (lf 8560036937906308562980) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 1080943082922639376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8657838169) (lf 1117012562409111604) (lf 8657838169) (lf 8657838169)) (node (lf 2072701) (lf 105014501244966) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 119857706909736) (lf 8707628905994274553894) (lf 51131384569869)) (node (lf 138551351550138) (lf 105557411561500) (lf 138551351550138) (lf 138551351550138)) (node (lf 15503777959) (lf 8043744292016778559552) (lf 15503777959) (lf 15503777959)) (node (lf 8658034785) (lf 1004411581171810364) (lf 8658034785) (lf 8658034785))) (node (node (lf 30239724216359) (lf 1080971125167358006) (lf 9002839868166017318962) (lf 30239724216359)) (node (lf 113813212455051) (lf 1080959575597105192) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 8265123247394833252438) (lf 15906676941) (lf 15906676941)) (node (lf 3162411) (lf 1062977070374420584) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3424615) (lf 7748371178268217606156) (lf 10134560903)) (node (lf 1433745) (lf 981902377450422358) (lf 1098999263142838360) (lf 1433745)) (node (lf 189124053827673) (lf 1008918478394753070) (lf 189124053827673) (lf 189124053827673)) (node (lf 16577880279) (lf 1098983321835044876) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973581) (lf 981891930814890000) (lf 801730899531415588) (lf 1140973581)) (node (lf 66524279136309) (lf 1080943082922737680) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 1080973873946427446) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 891817740988891178) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778255) (lf 109964250431534) (lf 8707691956389057855526) (lf 778255)) (node (lf 141300197728441) (lf 123151745187868) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789388489) (lf 981897981886939214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162371) (lf 1099000917242314812) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 1008913531397734458) (lf 7748479288848530505784) (lf 22542605918217)) (node (lf 130306960629901) (lf 1008906378532012072) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 122610311200831) (lf 16040943791) (lf 16040943791)) (node (lf 3424567) (lf 6567779555349635563528) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004103) (lf 3457393) (lf 765688908372852748) (lf 13490004103)) (node (lf 63225878437907) (lf 1135026965952036954) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 109964048203828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445145505848) (lf 909832139095752740) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691175955) (lf 107214597963804) (lf 846766895805202468) (lf 3691175955)) (node (lf 67623924949035) (lf 8265006115321614434320) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 927851486883987514) (lf 7315726437) (lf 7315726437)) (node (lf 9445872510601273245884) (lf 1004406082942500914) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627507527822) (lf 105564055535668) (lf 9003056034351061729318) (lf 8191210140627507527822)) (node (lf 1468229559387799623) (lf 1135012667535654940) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7181262891) (lf 1135030264822464608) (lf 7181262891) (lf 7181262891)) (node (lf 3178765) (lf 1062960569982378058) (lf 3178765) (lf 3178765))) (node (node (lf 10994736881380318601250) (lf 1008911880586788928) (lf 8560235107285029503032) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 1135012667535654952) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952557) (lf 860290892048072712) (lf 17248952557) (lf 17248952557)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3416479) (lf 8560136003903971360780) (lf 11476885643)) (node (lf 64324987412517) (lf 109960826683408) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305037) (lf 113263388508212) (lf 15101305037) (lf 15101305037)) (node (lf 8389615723) (lf 1062939679261450276) (lf 8389615723) (lf 8389615723))) (node (node (lf 1515657) (lf 131952334995484) (lf 990882084149723172) (lf 1515657)) (node (lf 9224227823600260169882) (lf 1080976070419546128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611172) (lf 963880284305670208) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2056439) (lf 909832140437930040) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 837769597188259894) (lf 8117414162626811232298) (lf 352291)) (node (lf 128106595147913) (lf 1008919572671741980) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399517284) (lf 1080987069562355808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359007) (lf 127556167467096) (lf 3359007) (lf 3359007))) (node (node (lf 1941675) (lf 123158725419104) (lf 9002902924058358759484) (lf 1941675)) (node (lf 1522279352254513235) (lf 1080977167783411752) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16846315699) (lf 1062972116733624328) (lf 16846315699) (lf 16846315699)) (node (lf 3342667) (lf 7453313342881852227592) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 8707691939896383438856) (lf 155653)) (node (lf 1548453) (lf 136352864952440) (lf 945859281747066940) (lf 1548453)) (node (lf 16309248211) (lf 1135024762163740712) (lf 16309248211) (lf 16309248211)) (node (lf 68727329415221) (lf 1004392886252634124) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944059559947) (lf 3408255) (lf 1062926485121859596) (lf 15944059559947)) (node (lf 11363464596172608782372) (lf 1134986279256293392) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1826911) (lf 136353133035572) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 860280998456541222) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 138551552344092) (lf 9003001990056021557284) (lf 1946378251)) (node (lf 33539064504349) (lf 9298086833846011674640) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798631) (lf 927853686309896256) (lf 7986798631) (lf 7986798631)) (node (lf 2023647) (lf 105015709204536) (lf 2023647) (lf 2023647))) (node (node (lf 1466531) (lf 109964250497078) (lf 9002956957358282653738) (lf 1466531)) (node (lf 127556839325832) (lf 1117010363385823260) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639757) (lf 1135043459230433400) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178789) (lf 129757338239064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1062924286098604040) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 138552156643452) (lf 945864779305205830) (lf 11142328850567594852390)) (node (lf 103367511432038389123694614) (lf 9150404811357684154414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147507) (lf 105012756414476) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 7305676355290286866468) (lf 9731956875)) (node (lf 135802102669479) (lf 900815592649768976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564941984) (lf 1135039055815114804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329366077) (lf 1044957720237375526) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020038606860) (lf 136350381572136) (lf 801731999043043366) (lf 10478164998020038606860)) (node (lf 1581247) (lf 136347495235612) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 9298167925027583557696) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249050873) (lf 122608163684412) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811084653856798556166) (lf 864793393975787578) (lf 9002857882564526833714) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 13690634280) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 9150593984532266614870) (lf 7584211047) (lf 7584211047)) (node (lf 3457327) (lf 1099008066416705644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 6272640659568023879692) (lf 11208417415)) (node (lf 1974417) (lf 1080981571400237142) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357961290) (lf 9298276001523035996206) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 1004393987374891044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 1116982327450206224) (lf 7305739405685070168100) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 918834389205827600) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 1080976072969682998) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 122606955724842) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564833) (lf 963865988708352046) (lf 8117414160427787976742) (lf 1564833)) (node (lf 9445602264933595545760) (lf 109963645501468) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080992019110461640) (lf 981902379933450326) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260675) (lf 1044957722384859206) (lf 3260675) (lf 3260675))) (node (node (lf 31338833158153) (lf 1135014320964337722) (lf 9002857885863061717048) (lf 31338833158153)) (node (lf 1062970472097464460) (lf 963872580610506792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 738665112055087112) (lf 1974385) (lf 1974385)) (node (lf 3440955) (lf 738665111585325064) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3309941) (lf 8707664920497642422284) (lf 2885787659)) (node (lf 133603213631667) (lf 1135030262339436640) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 1080969471201902644) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 1004418176631062564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237127) (lf 13423108124) (lf 7453376408669798318116) (lf 1237127)) (node (lf 103916399648923) (lf 927851484065415184) (lf 103916399648923) (lf 103916399648923)) (node (lf 893029) (lf 1135019268766662714) (lf 893029) (lf 893029)) (node (lf 1007711) (lf 122607492595762) (lf 1007711) (lf 1007711))) (node (node (lf 4362346513) (lf 117660831105076) (lf 9002812842170206535722) (lf 4362346513)) (node (lf 127007486189767) (lf 123158724870172) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 981897982155374670) (lf 16040943819) (lf 16040943819)) (node (lf 3375377) (lf 122609640079442) (lf 3375377) (lf 3375377))) (node (node (lf 11745452171) (lf 1116999922857476160) (lf 1098979471933505592) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 123158724870184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1004413776705437704) (lf 7852679219) (lf 7852679219)) (node (lf 3293509) (lf 8560054936911655288840) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3293523) (lf 846751502642413576) (lf 155659)) (node (lf 1941693) (lf 113263389204558) (lf 990895278289256508) (lf 1941693)) (node (lf 2007251) (lf 1080987063388209192) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250681444) (lf 1004396184787566604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094170578948) (lf 3539327) (lf 6567788577942053109796) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 864770297587630096) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 1080977167783411764) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 860288695038050342) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 102265520603176) (lf 6567806593440074252326) (lf 6107127827)) (node (lf 68723839311925) (lf 9150566924451595370512) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 1080976073640771648) (lf 16577798375) (lf 16577798375)) (node (lf 9445859000902036996286) (lf 1044940129259290680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773132748219717271556) (lf 963870386754863158) (lf 6936804531906789441586) (lf 10773132748219717271556)) (node (lf 50033081278475) (lf 1117015860944044060) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057823949) (lf 9150548944137946316878) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309861) (lf 1044956066809110620) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 9003056017858387312648) (lf 1006706695)) (node (lf 11745452175) (lf 1008919579315667022) (lf 9002956974950468698186) (lf 11745452175)) (node (lf 1108007568553951382) (lf 918839888777314350) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798679) (lf 990868890211549196) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222795) (lf 109964250185744) (lf 8560054952304818077732) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 864770297587728400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 900825490804703286) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 1099000915765919782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516129) (lf 95668450787374) (lf 9002812839971183280166) (lf 516129)) (node (lf 1581121) (lf 100059182432284) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 117661436018774) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249018097) (lf 1044938474622804028) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005875298439) (lf 112162669617210) (lf 1044932977064869938) (lf 127005875298439)) (node (lf 8043708269824413548682) (lf 123151745187880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 9298276025712291807322) (lf 7449927727) (lf 7449927727)) (node (lf 3227955) (lf 6789032397843495747592) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3195245) (lf 7453232280287582666764) (lf 1122313)) (node (lf 32439284441139) (lf 1135024766928781398) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825607806998102042) (lf 1080963973643681844) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077785) (lf 1004400584444756004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805715085) (lf 10939072540) (lf 8117396144929766834212) (lf 10805715085)) (node (lf 136902151184567) (lf 9297978747454954586128) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 9150593966940080570422) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 1062942977796333610) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 1080959579020197934) (lf 8707773021182350671910) (lf 1564827)) (node (lf 2654308) (lf 1116994970222805020) (lf 2654308) (lf 2654308)) (node (lf 1925227) (lf 1135024767264325718) (lf 1925227) (lf 1925227)) (node (lf 3326211) (lf 1099000917913403462) (lf 3326211) (lf 3326211))) (node (node (lf 10920940896786378440740) (lf 112163273834560) (lf 8707755016679445807160) (lf 10920940896786378440740)) (node (lf 7449731147) (lf 1135009369000722472) (lf 7449731147) (lf 7449731147)) (node (lf 7584194665) (lf 860280996443275272) (lf 7584194665) (lf 7584194665)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 7748461250260765179916) (lf 80396297311661228071944203)) (node (lf 133053390676130) (lf 1135039058432458864) (lf 133053390676130) (lf 133053390676130)) (node (lf 1567320846489067610) (lf 113263120072756) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302812360888) (lf 990896932388569124) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 113260637044764) (lf 9002902910864219226148) (lf 14429642887)) (node (lf 102816351084699) (lf 1080973871396290576) (lf 102816351084699) (lf 102816351084699)) (node (lf 827429) (lf 8265123232001670463546) (lf 827429) (lf 827429)) (node (lf 909407) (lf 1062954527366152242) (lf 909407) (lf 909407))) (node (node (lf 1581217) (lf 123158389325876) (lf 7748461266753439596586) (lf 1581217)) (node (lf 127008023109831) (lf 113263388508188) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 981902380201885782) (lf 15772246187) (lf 15772246187)) (node (lf 3391763) (lf 1062964968028889170) (lf 3391763) (lf 3391763))) (node (node (lf 15771984011) (lf 13691846851) (lf 8707908139066776682552) (lf 15771984011)) (node (lf 7584096273) (lf 113263388508200) (lf 7584096273) (lf 7584096273)) (node (lf 16577896691) (lf 990866691188293640) (lf 16577896691) (lf 16577896691)) (node (lf 3260743) (lf 7748434226463977652232) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 9002857859474782650376) (lf 1335431)) (node (lf 15906152589) (lf 119860458971226) (lf 8560280145480326545468) (lf 15906152589)) (node (lf 48934106587207) (lf 1135039055815114792) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 1004403881369075724) (lf 16712114419) (lf 16712114419))) (node (node (lf 13758505101) (lf 107212047613968) (lf 7748380198661611896868) (lf 13758505101)) (node (lf 65424633159703) (lf 963849490866176016) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827023) (lf 1117010363385823284) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 1004411579695415334) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 13691543592) (lf 765703202024013862) (lf 14698373275)) (node (lf 139101174472891) (lf 9298239956233342550032) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 8265069192104676802624) (lf 16040911015) (lf 16040911015)) (node (lf 8658067553) (lf 1098983324787834936) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348927598900822020) (lf 1008906383028650038) (lf 8117396152626348228658) (lf 10773348927598900822020)) (node (lf 1486246157188947978) (lf 109962840096808) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175177933) (lf 9298167932724164952142) (lf 16175177933) (lf 16175177933)) (node (lf 3326247) (lf 1099000919389798492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 6789140486433576091660) (lf 4764917767)) (node (lf 16040452239) (lf 1117005970372755534) (lf 1098993765584666706) (lf 16040452239)) (node (lf 1549304248956297302) (lf 1117002670428586030) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130791) (lf 1062954524816015372) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 6936777502612443775012) (lf 13892968591)) (node (lf 1515577) (lf 963849490866274320) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 9298023804341949300790) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 1004403883382341674) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778267) (lf 864786796906020910) (lf 828753596807315494) (lf 778267)) (node (lf 11806492703664705601568) (lf 13690634268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789404873) (lf 136353133691000) (lf 132506789404873) (lf 132506789404873)) (node (lf 17248952513) (lf 1062952873400983612) (lf 17248952513) (lf 17248952513))) (node (node (lf 1035927981061849222) (lf 963877535123947578) (lf 9003056040948131495986) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 109963377033256) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194319) (lf 9298276037806919712880) (lf 16175194319) (lf 16175194319)) (node (lf 3424565) (lf 9002641686692668473352) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188972292462395396) (lf 3285391) (lf 8707610877302113878028) (lf 1188972292462395396)) (node (lf 32439284424723) (lf 1080983770423492698) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 1080966172666970164) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943320) (lf 1004406082002976804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570453523) (lf 10939170844) (lf 7305757420083579682852) (lf 5570453523)) (node (lf 1531963) (lf 918839886764048400) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 8043645209526441345082) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345000124) (lf 860288695843356722) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 1135002774548742190) (lf 8560280133385698639910) (lf 1826967)) (node (lf 21744091140) (lf 963875879145439260) (lf 21744091140) (lf 21744091140)) (node (lf 7315742763) (lf 1135026966287581274) (lf 7315742763) (lf 7315742763)) (node (lf 3293449) (lf 1004423676739420234) (lf 3293449) (lf 3293449))) (node (node (lf 32438747488267) (lf 963877535526600768) (lf 8560199078488010473528) (lf 32438747488267)) (node (lf 131405532717255) (lf 1008911876090232872) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 860288693024784392) (lf 16175194349) (lf 16175194349)) (node (lf 3473729) (lf 6936723444023752441864) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 9002839847275296391180) (lf 13624254603)) (node (lf 64325255864371) (lf 79167521783824) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832853197) (lf 131954818023476) (lf 14832853197) (lf 14832853197)) (node (lf 1153058410180968632) (lf 1044925280483532836) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416376969) (lf 119859854393372) (lf 945846087607533604) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 963882480107700240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 9298167921729048674362) (lf 16443613413) (lf 16443613413)) (node (lf 2105583) (lf 1004406083345154104) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 136352529055796) (lf 8707691958588081111082) (lf 1335331)) (node (lf 8486430125394151096454) (lf 131955086458908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 1080983771027472474) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440925) (lf 120959097602136) (lf 3440925) (lf 3440925))) (node (node (lf 1400997) (lf 117661167542358) (lf 7748524327043827548220) (lf 1400997)) (node (lf 1728595) (lf 136353133035560) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1044957718224109576) (lf 16577880275) (lf 16577880275)) (node (lf 3195211) (lf 9002812823478508863496) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 106663500660870) (lf 3490139) (lf 945830694444744712) (lf 106663500660870)) (node (lf 25841409253391) (lf 131955086876784) (lf 9003056046445689634876) (lf 25841409253391)) (node (lf 48934106488855) (lf 1008901980485484590) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 909832137485139980) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 89619861766160) (lf 8707610890496253411364) (lf 3154255887)) (node (lf 101717107957927) (lf 1116971880478474256) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288929) (lf 1080987063388209204) (lf 6510288929) (lf 6510288929)) (node (lf 68727732084845) (lf 122606687289382) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478020867438799962124) (lf 123156241842216) (lf 9002776811174164250662) (lf 10478020867438799962124)) (node (lf 532543) (lf 13422100508) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 9150548936441364922432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034753) (lf 1004413780195098684) (lf 8658034753) (lf 8658034753))) (node (node (lf 25841275035655) (lf 1116992774085738550) (lf 846774592386596914) (lf 25841275035655)) (node (lf 129207314784459) (lf 100059182432296) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980484301) (lf 8855419057754612645974) (lf 16980484301) (lf 16980484301)) (node (lf 3244331) (lf 1099005865245966440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3506535) (lf 738667310608580620) (lf 11208302727)) (node (lf 1974447) (lf 981902379597906006) (lf 1099005860212703320) (lf 1974447)) (node (lf 1794139) (lf 1080976072432812078) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 1098955282677751820) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 8117369123332002562084) (lf 1140973577)) (node (lf 35737953558569) (lf 1116971880478572560) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 1117002670965456950) (lf 1925349) (lf 1925349)) (node (lf 139105067049149) (lf 1004411579963850794) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 112161864310830) (lf 9002839861568947552294) (lf 86441664369572614215221262)) (node (lf 12953559201) (lf 131948911951900) (lf 12953559201) (lf 12953559201)) (node (lf 136904835899593) (lf 1008919579651211342) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 1004413780866187334) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 1080966176089964602) (lf 846777890921480248) (lf 57727112241189)) (node (lf 129757137707210) (lf 1080963973643681832) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911055) (lf 129755190755423) (lf 16040911055) (lf 16040911055)) (node (lf 3506487) (lf 6789140484234552836104) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490069641) (lf 3482023) (lf 9002776796880513089548) (lf 13490069641)) (node (lf 92484965266054652776169490) (lf 1080987066810892384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675162) (lf 112163071459380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 909817291058266148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 102265520603164) (lf 8117414159328276348964) (lf 5838659603)) (node (lf 67623924883483) (lf 8855301925681393827856) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852597349) (lf 1008916280176803898) (lf 7852597349) (lf 7852597349)) (node (lf 1056879) (lf 1004411580500721714) (lf 1056879) (lf 1056879))) (node (node (lf 1318945) (lf 13423370292) (lf 9003074048749571244070) (lf 1318945)) (node (lf 1468220762757849094) (lf 13691846684) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040960235) (lf 1117024662405972080) (lf 16040960235) (lf 16040960235)) (node (lf 3195149) (lf 1062972121162809418) (lf 3195149) (lf 3195149))) (node (node (lf 10994736874783047434250) (lf 1008913531800387648) (lf 8707809059874974351416) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 13691846696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952553) (lf 1004406080123928584) (lf 17248952553) (lf 17248952553)) (node (lf 3178821) (lf 8707610875103090622472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624369291) (lf 3506557) (lf 9002857861673805905932) (lf 13624369291)) (node (lf 33538930286629) (lf 112159849938960) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980386013) (lf 117661435084852) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 1062972118612672548) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458889) (lf 131954482479132) (lf 1044925280483475492) (lf 12416458889)) (node (lf 1548349) (lf 1117004867438575632) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 1008916280579457088) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 1004413779926663224) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 878304194132918326) (lf 8560136020396645777450) (lf 417827)) (node (lf 15570903238) (lf 1080977167783411740) (lf 15570903238) (lf 15570903238)) (node (lf 1639378441600868452) (lf 1117015866581385312) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3408159) (lf 127550328922200) (lf 3408159) (lf 3408159))) (node (node (lf 12684976293) (lf 123158725681248) (lf 7748542341442337062972) (lf 12684976293)) (node (lf 1522279351986053138) (lf 1117005965339246632) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16309182643) (lf 1098983321566609416) (lf 16309182643) (lf 16309182643)) (node (lf 3359055) (lf 7748461248061741924360) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 9002839845076273135624) (lf 286725)) (node (lf 1351821) (lf 136352865214584) (lf 8117513251714218213436) (lf 1351821)) (node (lf 1089990970954113218) (lf 1008926169741606952) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867109) (lf 860278797688422412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944059559941) (lf 3441023) (lf 8707908114877520871436) (lf 15944059559941)) (node (lf 11363716799950966136882) (lf 783705503087001616) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 794719) (lf 138552156323892) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 1004396186532397094) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 95668450738216) (lf 8707908128071660404772) (lf 3959660571)) (node (lf 68723570860085) (lf 8265105194513416765456) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 963882483328925760) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 101161445818424) (lf 2023615) (lf 2023615))) (node (node (lf 1351717) (lf 112162401181750) (lf 1044928579018358826) (lf 1351717)) (node (lf 15570903176) (lf 1008926169741606940) (lf 15570903176) (lf 15570903176)) (node (lf 16980484331) (lf 8043744299713359953998) (lf 16980484331) (lf 16980484331)) (node (lf 3195173) (lf 134153237332056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3408225) (lf 1098953083654438920) (lf 106501)) (node (lf 11142328850567594852366) (lf 138552156905596) (lf 9002956972751445442630) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 900822191732899886) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 76972190007308) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 7453250307880231714852) (lf 9731956871)) (node (lf 100617327796375) (lf 918829991159250960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 1135043453861691444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 1062954526560845862) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958028) (lf 136352529055784) (lf 8117369124431514189862) (lf 10478164998020239958028)) (node (lf 1564859) (lf 138546786926620) (lf 1564859) (lf 1564859)) (node (lf 62129454227497) (lf 9150666030031676768320) (lf 62129454227497) (lf 62129454227497)) (node (lf 17249050865) (lf 990896933999181884) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120682653817520134) (lf 878307492936286266) (lf 9002902918560800620594) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 113254932578344) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 9298167937122211463254) (lf 7584211023) (lf 7584211023)) (node (lf 3506479) (lf 6051162634893771505672) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 6567788564747913576460) (lf 13355901063)) (node (lf 16174817425) (lf 1117010363385823267) (lf 16174817425) (lf 16174817425)) (node (lf 104575551798932480008470554) (lf 837769590141796404) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 860280998322323492) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 1116999919636250640) (lf 7453313358275015016484) (lf 9731956877)) (node (lf 66524279119913) (lf 8264961079325340647440) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990887) (lf 1117004869988712502) (lf 1990887) (lf 1990887)) (node (lf 141304224522429) (lf 1004423674591936554) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 981880387217866798) (lf 8560136018197622521894) (lf 1826977)) (node (lf 1630403) (lf 112162668757020) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 1008923977697722454) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 1062958376529264710) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999397) (lf 109964049014848) (lf 7453376419664914595896) (lf 57728185999397)) (node (lf 129757137707148) (lf 1008908577555300392) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129856946281) (lf 1004392885984198664) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473723) (lf 8117306057544056471560) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5033271307) (lf 3342709) (lf 9002812825677532119052) (lf 5033271307)) (node (lf 102266796662946) (lf 1135030264486920288) (lf 102266796662946) (lf 102266796662946)) (node (lf 53332555816989) (lf 1116998268757737524) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 105014367027236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1499287) (lf 13423370268) (lf 7748524313849688014884) (lf 1499287)) (node (lf 138001394393267) (lf 963880281084444688) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 8043708259921224646714) (lf 7315693605) (lf 7315693605)) (node (lf 1007679) (lf 1004423675128807474) (lf 1007679) (lf 1007679))) (node (node (lf 6509830161) (lf 119857706909748) (lf 6936804527508742930474) (lf 6509830161)) (node (lf 113812943986823) (lf 131954818023452) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 1008919579919646798) (lf 16040943787) (lf 16040943787)) (node (lf 3408145) (lf 1004423677276291154) (lf 3408145) (lf 3408145))) (node (node (lf 15772016811) (lf 1135012670153392192) (lf 8560280143281303289912) (lf 15772016811)) (node (lf 7584096335) (lf 131954818023464) (lf 7584096335) (lf 7584096335)) (node (lf 7986896947) (lf 945830694914506760) (lf 7986896947) (lf 7986896947)) (node (lf 3342661) (lf 9002776794681489833992) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3342675) (lf 8117414143935113560072) (lf 286731)) (node (lf 1941645) (lf 113263389466702) (lf 1044938474623008828) (lf 1941645)) (node (lf 2007261) (lf 1117015860944044072) (lf 2007261) (lf 2007261)) (node (lf 13724918087124272316468) (lf 860285394758287372) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940491) (lf 13086654499) (lf 6789149506826970382372) (lf 9731940491)) (node (lf 30239992635415) (lf 109960826781712) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 1117005965339246644) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 1004403883113906214) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 105564055535656) (lf 6789167522324991524902) (lf 6107389979)) (node (lf 68723839311901) (lf 9150593946049359642640) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 1117004870659801152) (lf 15638257863) (lf 15638257863)) (node (lf 2105473) (lf 1044957721445335096) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927599102173218) (lf 963877534855512118) (lf 7305739413381651562546) (lf 10773348927599102173218)) (node (lf 1486246157188972619) (lf 1135030259721961500) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175177957) (lf 8265123242996786741326) (lf 16175177957) (lf 16175177957)) (node (lf 3326245) (lf 1044957723861254236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 9003074032256896827400) (lf 1543577607)) (node (lf 16040452267) (lf 1080977171206242382) (lf 990902974870650954) (lf 16040452267)) (node (lf 1108007568553853078) (lf 112163609231406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 1004423672578670604) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 112161125957648) (lf 8707628904894762926116) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 109960826880016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 918839889314185270) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 860285396771553322) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 107214061076526) (lf 6936804525309719674918) (lf 778273)) (node (lf 11806208975238779568160) (lf 102258474123292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 119860459274330) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018081) (lf 1044940129527726140) (lf 17249018081) (lf 17249018081))) (node (node (lf 819750800901554310) (lf 112163273785402) (lf 1098976173398622258) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 131948911951912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 9150666047623862812768) (lf 7449731119) (lf 7449731119)) (node (lf 3277107) (lf 6936606350433440595976) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293831) (lf 3244397) (lf 747674509863337996) (lf 22541129293831)) (node (lf 63225610018867) (lf 1008926174237950042) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510733439179) (lf 864793387331960884) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 860288694903832612) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 13086556188) (lf 8560118002699601379364) (lf 720655664502898824)) (node (lf 16711622839) (lf 900822189719633936) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 9150666024534118629430) (lf 1925283) (lf 1925283)) (node (lf 139104127525053) (lf 1062972119015325738) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 1080971124630487086) (lf 1044926379995103270) (lf 1826971)) (node (lf 2654212) (lf 1135009369000722460) (lf 2654212) (lf 2654212)) (node (lf 7449976939) (lf 1008926176720978010) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 1004418179181199434) (lf 3350935) (lf 3350935))) (node (node (lf 10920940896786378440712) (lf 927847087293972544) (lf 9002902921859335503928) (lf 10920940896786378440712)) (node (lf 5302214671) (lf 109964048203816) (lf 5302214671) (lf 5302214671)) (node (lf 8657969261) (lf 1004396184519131144) (lf 8657969261) (lf 8657969261)) (node (lf 3375425) (lf 6272640657369000624136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 3506553) (lf 828739303156154380) (lf 9597722763)) (node (lf 1089973376620322978) (lf 1135039060579942512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101305051) (lf 117661166649396) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284664) (lf 990882084351082532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 117658683621404) (lf 7748542328248197529636) (lf 14429905047)) (node (lf 138001260109995) (lf 1117002668415320080) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 8855419042361449857082) (lf 15906709733) (lf 15906709733)) (node (lf 115457138689183988937637950) (lf 1062972119552196658) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1843361) (lf 131952334995508) (lf 828755795830571050) (lf 1843361)) (node (lf 118211393151111) (lf 117661435084828) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 1008923977966157910) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490067) (lf 1062972121699680338) (lf 3490067) (lf 3490067))) (node (node (lf 102816082649227) (lf 113263120769102) (lf 9003056044246666379320) (lf 102816082649227)) (node (lf 184725470445646) (lf 117661435084840) (lf 184725470445646) (lf 184725470445646)) (node (lf 16846332147) (lf 1004423672310235144) (lf 16846332147) (lf 16846332147)) (node (lf 3293511) (lf 801715506368626696) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 891787498916200456) (lf 1597575)) (node (lf 15906349197) (lf 119860459233370) (lf 8707854098070271393852) (lf 15906349197)) (node (lf 65426915254355) (lf 1135043453861691432) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549875) (lf 860290892316508172) (lf 16980549875) (lf 16980549875))) (node (node (lf 112159850864778) (lf 89619861667856) (lf 747687704002871332) (lf 112159850864778)) (node (lf 93696104730989123407855654) (lf 981863889644093456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 1008926169741606964) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 1004413778718703654) (lf 16846119099) (lf 16846119099))) (node (node (lf 119859250946186) (lf 113260637044776) (lf 8117333095634495160358) (lf 119859250946186)) (node (lf 16980091067) (lf 3489988636) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 8855365002464456196160) (lf 16577781959) (lf 16577781959)) (node (lf 8658067521) (lf 1099000916973879352) (lf 8658067521) (lf 8658067521))) (node (node (lf 15302172834) (lf 1008913531129298998) (lf 8560118010396182773810) (lf 15302172834)) (node (lf 120410416455883) (lf 112161863352360) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 9150666037728258162766) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375401) (lf 1062977068226936936) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 6936714439023520940044) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1135020366734786638) (lf 9003074072938827055186) (lf 8781505959233624260750)) (node (lf 189122443157590) (lf 1135017068938100782) (lf 189122443157590) (lf 189122443157590)) (node (lf 16712130775) (lf 1062926485121916940) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 963859940119330832) (lf 7305712384087305895972) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 981863889644191760) (lf 35737953558581) (lf 35737953558581)) (node (lf 876579) (lf 112163609296950) (lf 876579) (lf 876579)) (node (lf 139105067245789) (lf 860290894329774122) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778263) (lf 878307492130979886) (lf 8117396146029278461990) (lf 778263)) (node (lf 11806492703664705568800) (lf 113254932578332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915977) (lf 138552156946556) (lf 136904835915977) (lf 136904835915977)) (node (lf 17248821441) (lf 1062972120223285308) (lf 17248821441) (lf 17248821441))) (node (node (lf 8486322024707295297670) (lf 981886984287633466) (lf 9003074055346641010738) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 112162400288808) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 122606552866852) (lf 16175194287) (lf 16175194287)) (node (lf 3359031) (lf 6125057697579801018376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292932182020) (lf 3375473) (lf 9002758782482003574796) (lf 1188972292932182020)) (node (lf 63225878470707) (lf 1117012567442522202) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 1116994970222805044) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 891817740586237988) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10109185075051814371347) (lf 13086654492) (lf 7453331372673524531236) (lf 10109185075051814371347)) (node (lf 33539064487979) (lf 7600923328666862616592) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 9298023806540972556346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 1004403883919212594) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564815) (lf 100066497314868) (lf 8707854085975643488294) (lf 1564815)) (node (lf 1630279) (lf 1008911876090232860) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1080987069293920352) (lf 7449960523) (lf 7449960523)) (node (lf 3326217) (lf 1044946177043005514) (lf 3326217) (lf 3326217))) (node (node (lf 58827831894059) (lf 981890282822516800) (lf 8707773031077955321912) (lf 58827831894059)) (node (lf 113813078204559) (lf 1080969471201902632) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 1004403881100640264) (lf 16175194345) (lf 16175194345)) (node (lf 3506497) (lf 747672310840082440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476787339) (lf 3375485) (lf 7305757406889440149516) (lf 11476787339)) (node (lf 33538661834789) (lf 79168327090192) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353243) (lf 136352864600116) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1044957720103157796) (lf 2056315) (lf 2056315))) (node (node (lf 1319049) (lf 123156241842204) (lf 8707809048879858073636) (lf 1319049)) (node (lf 9224227824150620029082) (lf 981896878617214992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 112163609378880) (lf 15906676901) (lf 15906676901)) (node (lf 2105567) (lf 891817741928415288) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 138549404860468) (lf 9002839863767970807850) (lf 303139)) (node (lf 8486466154191170060422) (lf 136353133035548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 1117012568046501978) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490077) (lf 120952655151192) (lf 3490077) (lf 3490077))) (node (node (lf 1548459) (lf 119860190535770) (lf 8117459208518689669180) (lf 1548459)) (node (lf 63228026216531) (lf 963883575726948392) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 1062954524547579912) (lf 16577880243) (lf 16577880243)) (node (lf 3244363) (lf 6936804508817045258248) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 9002956938666584981512) (lf 872488965)) (node (lf 61026049810471) (lf 131955087138928) (lf 9003074060844199149628) (lf 61026049810471)) (node (lf 65426915254295) (lf 1080959575597154350) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 1004413776973873164) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 107212047810576) (lf 9002758795676143108132) (lf 5301739535)) (node (lf 101717107957911) (lf 1134986279256391696) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095537184) (lf 1117015860944044084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889558125) (lf 990896932522786854) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164982626875817996) (lf 123158389325864) (lf 6789203551122010554406) (lf 10478164982626875817996)) (node (lf 516155) (lf 13690535964) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 8265123235300205346880) (lf 1908841) (lf 1908841)) (node (lf 8657969249) (lf 1004418178241675324) (lf 8657969249) (lf 8657969249))) (node (node (lf 56628003282983) (lf 1116999922186387510) (lf 8117414167024857743410) (lf 56628003282983)) (node (lf 120410282221707) (lf 102258474123304) (lf 120410282221707) (lf 120410282221707)) (node (lf 9298240007368016167116) (lf 9150566962934502342742) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309867) (lf 1099005860212703327) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 8560027917512914272268) (lf 13355786375)) (node (lf 16174669969) (lf 1008923975214694486) (lf 9003074085033454960744) (lf 16174669969)) (node (lf 51133398278219) (lf 8265069182209072152622) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 1099000914021089292) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 1008913528579162128) (lf 8707664933691781955620) (lf 18143082815497)) (node (lf 66524816023607) (lf 1134986279256490000) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1135017069474971702) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 1004413778987139114) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 112163273687086) (lf 7305757421183091310630) (lf 1319067)) (node (lf 17248559293) (lf 136347495333916) (lf 17248559293) (lf 17248559293)) (node (lf 136905372803273) (lf 1080977173689270350) (lf 136905372803273) (lf 136905372803273)) (node (lf 3219847) (lf 122608834773062) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174537) (lf 1116994973108994106) (lf 8117414170323392626744) (lf 31338833174537)) (node (lf 120960038027404) (lf 1116992771199516712) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911023) (lf 860264503768612872) (lf 16040911023) (lf 16040911023)) (node (lf 3522871) (lf 6936714436824497684488) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109960827576454) (lf 3539313) (lf 6789203536828359393292) (lf 109960827576454)) (node (lf 92487031319406406334308386) (lf 1080987068958376032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029609626) (lf 927847081589604404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1004413778584485924) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691175943) (lf 107214866432028) (lf 8560136017098110894116) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 9150449830861283524624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 860261) (lf 1080973874214862906) (lf 860261) (lf 860261)) (node (lf 1056863) (lf 1004413779524010034) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 13691543604) (lf 6789203553321033809962) (lf 2214830097)) (node (lf 1468229558850871302) (lf 113263120072732) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16846266603) (lf 1135039060915486832) (lf 16846266603) (lf 16846266603)) (node (lf 3244301) (lf 1099000918181838922) (lf 3244301) (lf 3244301))) (node (node (lf 10994736881380117200906) (lf 1080969474624847936) (lf 990893079266000952) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 113263120072744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 891817738707189768) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3195205) (lf 9002758780282980319240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624500363) (lf 3539325) (lf 9002902897670079692812) (lf 13624500363)) (node (lf 64325524332597) (lf 927820693310242832) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218701) (lf 119860458373172) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 1098983323445657636) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808402568) (lf 136350381572124) (lf 1062939679261392932) (lf 101165808402568)) (node (lf 35738222026805) (lf 1135019265948090384) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 1080973874617516096) (lf 7986815079) (lf 7986815079)) (node (lf 2056415) (lf 945860937456959544) (lf 2056415) (lf 2056415))) (node (node (lf 1351843) (lf 864791194952532022) (lf 8707709972986590625834) (lf 1351843)) (node (lf 13490503816) (lf 1135020364117164060) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091627) (lf 1135030265090900064) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473695) (lf 127558314950744) (lf 3473695) (lf 3473695))) (node (node (lf 11476967565) (lf 131954818023459) (lf 909830484728037436) (lf 11476967565)) (node (lf 1522279352254488594) (lf 1008923970718318632) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 9224480056519836713138) (lf 1099000913752653832) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408207) (lf 828737104132898824) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 7305757404690416893960) (lf 90119)) (node (lf 1941669) (lf 138551888207996) (lf 8560235109484052758588) (lf 1941669)) (node (lf 16443482323) (lf 1080983764853276712) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867061) (lf 1004393985764278284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 9003074034455920082956) (lf 9887580933094851559428)) (node (lf 11363716799950966136868) (lf 79168327188496) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 778331) (lf 963883575726948404) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 860285396503117862) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 10939170856) (lf 9003056033251550101540) (lf 6107144219)) (node (lf 68723570860061) (lf 8855401004873196158992) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 981896881838440512) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1958111) (lf 122607895248952) (lf 1958111) (lf 1958111))) (node (node (lf 29139809902597) (lf 112163273752630) (lf 1098971775352111146) (lf 29139809902597)) (node (lf 1663051) (lf 1117012562409111580) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 8265105228598277226574) (lf 15906726093) (lf 15906726093)) (node (lf 3227941) (lf 134148203995224) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3440993) (lf 8560280116893024223240) (lf 303109)) (node (lf 11142328850567594819598) (lf 963883583041880142) (lf 990900775847395398) (lf 11142328850567594819598)) (node (lf 1108007568553951430) (lf 9297996778346138517550) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 122604942458892) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 7748398213060121411620) (lf 11745239183)) (node (lf 135801968418983) (lf 819734300642934800) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668512) (lf 918836590779252790) (lf 140752589668512) (lf 140752589668512)) (node (lf 68726792364093) (lf 1062972118746890278) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270363) (lf 138549404860456) (lf 8560090982201348735014) (lf 270363)) (node (lf 1564855) (lf 109962840096796) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 9298276011418640646208) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050849) (lf 990895278490615868) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059360903) (lf 109963646361658) (lf 9002920932959310135346) (lf 100617059360903)) (node (lf 129207314768011) (lf 117653515960360) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 9150593986731289870426) (lf 7584210991) (lf 7584210991)) (node (lf 3522863) (lf 6124949611188743929864) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 6789149493632830849036) (lf 13356032135)) (node (lf 131954281660560) (lf 1117010368419266646) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 864791188308672564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393817) (lf 1004396186398179364) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731956873) (lf 1134996725959720976) (lf 7748461263454904713252) (lf 9731956873)) (node (lf 66524816023593) (lf 8855256889685120040976) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 8265105215404137693238) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 1044940128319766570) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 1008901984982138926) (lf 8707709970787567370278) (lf 1269911)) (node (lf 1663171) (lf 981886979388424220) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465800) (lf 1080981571735781462) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293443) (lf 1062958370959122502) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 109964250579008) (lf 891813887195267128) (lf 57727112224777)) (node (lf 1695823) (lf 1080966172666970152) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 860278797419986952) (lf 7584211053) (lf 7584211053)) (node (lf 3506491) (lf 8560027915313891016712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885902347) (lf 3252619) (lf 6936804511016068513804) (lf 2885902347)) (node (lf 1089973376620322978) (lf 1117024659922944112) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 1135012667535654964) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 90166329540644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 13691543580) (lf 891802892078989348) (lf 1761431)) (node (lf 103916399583387) (lf 981894679593959440) (lf 103916399583387) (lf 103916399583387)) (node (lf 958565) (lf 8265069188806141919290) (lf 958565) (lf 958565)) (node (lf 974959) (lf 1044940128856637490) (lf 974959) (lf 974959))) (node (node (lf 6510092321) (lf 119859854393396) (lf 7305739408983605051434) (lf 6510092321)) (node (lf 127008023060679) (lf 136352864600092) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1080977173957705806) (lf 16846250187) (lf 16846250187)) (node (lf 3457297) (lf 1044950575089516626) (lf 3457297) (lf 3457297))) (node (node (lf 12550758539) (lf 1135014321366990912) (lf 8707854095871248138296) (lf 12550758539)) (node (lf 6510206993) (lf 136352864600104) (lf 6510206993) (lf 6510206993)) (node (lf 8255332435) (lf 1004418174752014344) (lf 8255332435) (lf 8255332435)) (node (lf 3162439) (lf 6789203534629336137736) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424599) (lf 8560136001704948105224) (lf 9518673074317735018500)) (node (lf 12684927117) (lf 117661435715670) (lf 1062952873400926268) (lf 12684927117)) (node (lf 16376365266) (lf 1135030259721961512) (lf 16376365266) (lf 16376365266)) (node (lf 13724936101522781798452) (lf 1004400582834143244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112709673787531) (lf 13423370275) (lf 6936723459416915230756) (lf 112709673787531)) (node (lf 65424633258023) (lf 112159850037264) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 1008923970718318644) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 860290894061338662) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 13423108136) (lf 6936741474914936373286) (lf 12550627467)) (node (lf 68723570810909) (lf 9298167898639304491024) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1135019269169315904) (lf 15638257831) (lf 15638257831)) (node (lf 8658067577) (lf 1062954527768805432) (lf 8658067577) (lf 8658067577))) (node (node (lf 10773348921001831055364) (lf 981884785264377910) (lf 7748461271151486107698) (lf 10773348921001831055364)) (node (lf 1486237360290619402) (lf 1135039055815114780) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104396091597) (lf 9150566958536455831630) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162407) (lf 1062970465587028060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 6125057699778824273932) (lf 2617319431)) (node (lf 11745419407) (lf 1080977173353726030) (lf 1098989367538155594) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 1008916279371497518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1044940126306500620) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 112163273441296) (lf 9002776810074652622884) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 112159850135568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 8855301946572114755638) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 1004400584847409194) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 819750800632234030) (lf 7453313359374526644262) (lf 221207)) (node (lf 11806492703664705601592) (lf 105557411659804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860028456) (lf 123158994157664) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249018049) (lf 1044938474623066172) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035927981531652258) (lf 927843788759089210) (lf 9003001997752602951730) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 138546787024936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 9298240000213807661152) (lf 16175194347) (lf 16175194347)) (node (lf 3375413) (lf 630578720528236552) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188959098322862084) (lf 3309933) (lf 8117315066942334484492) (lf 1188959098322862084)) (node (lf 32439150206995) (lf 1008926176385433690) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003542139083) (lf 109963645501492) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528305946681) (lf 1004403882979688484) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570224147) (lf 95668450738204) (lf 8707691955289546227748) (lf 5570224147)) (node (lf 16711688377) (lf 918836588229115920) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 900825491073138746) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 1098983323848310826) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 1116988376039227438) (lf 1062940778773020710) (lf 1237135)) (node (lf 21744091140) (lf 109964048203804) (lf 21744091140) (lf 21744091140)) (node (lf 8255283307) (lf 1080983770759037018) (lf 8255283307) (lf 8255283307)) (node (lf 3178761) (lf 111063492919370) (lf 3178761) (lf 3178761))) (node (node (lf 10920940896786378424328) (lf 927848738507571264) (lf 7748542339243313807416) (lf 10920940896786378424328)) (node (lf 43435743043599) (lf 112163071459368) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 860285394489851912) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 6567788562548890320904) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 8560117989505461846028) (lf 10403029131)) (node (lf 33538930286643) (lf 1135043456478969976) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709890977997) (lf 119860189937716) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933496) (lf 1004423674189283364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237129) (lf 117660831105052) (lf 909817290588504100) (lf 1237129)) (node (lf 138001260109979) (lf 1135017066924834832) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 9150566947541339553850) (lf 16443580645) (lf 16443580645)) (node (lf 2105595) (lf 1099000916571226162) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 131954482479156) (lf 8117396148228301717546) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 119860458373148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 1080981572004216918) (lf 1941613) (lf 1941613)) (node (lf 3375389) (lf 1098993765584617535) (lf 3375389) (lf 3375389))) (node (node (lf 129204361715851) (lf 113263121031246) (lf 9003074058645175894072) (lf 129204361715851)) (node (lf 184724396556304) (lf 123158993305640) (lf 184724396556304) (lf 184724396556304)) (node (lf 16443662547) (lf 1044940126038065160) (lf 16443662547) (lf 16443662547)) (node (lf 3342663) (lf 8560090965708674318344) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 9002902895471056437256) (lf 1335435)) (node (lf 1062952877562298508) (lf 123158993854560) (lf 9003002003250161090620) (lf 1062952877562298508)) (node (lf 48934106587159) (lf 819750793317351470) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 1004406080392364044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 783715955024183312) (lf 8117315080136474017828) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1008885487810969616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321753) (lf 1080983764853276724) (lf 6510321753) (lf 6510321753)) (node (lf 9298289549712696230074) (lf 1004418176765280294) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025421) (lf 117658683621416) (lf 8560054953404329705510) (lf 33537051025421)) (node (lf 16980123837) (lf 102258474024988) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 9150512907644345892928) (lf 16577781927) (lf 16577781927)) (node (lf 8658034801) (lf 891816085010505788) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 8707691962986127622194) (lf 1368103)) (node (lf 129206509478091) (lf 1008901980485435432) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484325) (lf 9298239990318203011150) (lf 16980484325) (lf 16980484325)) (node (lf 3424553) (lf 1062977062656868447) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 7305649320498383061004) (lf 9597689991)) (node (lf 1581231) (lf 1135020368882270286) (lf 1062970465587003480) (lf 1581231)) (node (lf 189124053770326) (lf 927853685101936686) (lf 189124053770326) (lf 189124053770326)) (node (lf 16712130743) (lf 1062972117002059788) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 963877532305375248) (lf 7748434241857140441124) (lf 1187857)) (node (lf 31339772813353) (lf 1008885487811067920) (lf 31339772813353) (lf 31339772813353)) (node (lf 13060808272824844976162) (lf 1008916279908368438) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105067245757) (lf 1004406082405629994) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 516111) (lf 109962841055278) (lf 8560118003799113007142) (lf 516111)) (node (lf 12953559225) (lf 117653515960348) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803301) (lf 963883583377424462) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482761497348356702400) (lf 1098983325056270396) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 31338833174565) (lf 1008908582051905594) (lf 7305757431078695960632) (lf 31338833174565)) (node (lf 130305886871693) (lf 963870381587218472) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 122608163479612) (lf 16040943823) (lf 16040943823)) (node (lf 3408183) (lf 6272631650169745866760) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 6936741460621285212172) (lf 9731907719)) (node (lf 63225610002451) (lf 1135026963804553306) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956933029675210) (lf 1135009369000722484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950812216) (lf 1004411579561197604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 100066497314844) (lf 7748479277853414228004) (lf 1237015)) (node (lf 32439015923739) (lf 8043645186436697161744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 112163609329722) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 860290894866645042) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826959) (lf 102265520603188) (lf 8707908129171172032550) (lf 1826959)) (node (lf 47834057990151) (lf 1116998268757737500) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 1117015866312949856) (lf 8255266891) (lf 8255266891)) (node (lf 3440907) (lf 1044957722653294666) (lf 3440907) (lf 3440907))) (node (node (lf 10994520702000933650442) (lf 981891934036115520) (lf 945857082723811384) (lf 10994520702000933650442)) (node (lf 131405532717199) (lf 1116998268757737512) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177961) (lf 846751500964691976) (lf 16175177961) (lf 16175177961)) (node (lf 3522881) (lf 8117315064743311228936) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624270987) (lf 3391869) (lf 7748479264659274694668) (lf 13624270987)) (node (lf 64325524299827) (lf 864770297587531792) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053766861) (lf 138551887888436) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389615731) (lf 1062954526426628132) (lf 8389615731) (lf 8389615731))) (node (node (lf 1515681) (lf 123158389325852) (lf 9002956954059747770404) (lf 1515681)) (node (lf 9224227824150619963546) (lf 1008918476381487120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547813) (lf 927851487286640704) (lf 16443547813) (lf 16443547813)) (node (lf 2105535) (lf 1004411580903374904) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 138551552344116) (lf 7453331375972059414570) (lf 319523)) (node (lf 8486466157489704943750) (lf 138552156323868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 1135026966556016730) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522845) (lf 122610311200856) (lf 3522845) (lf 3522845))) (node (node (lf 1400973) (lf 119860190797914) (lf 8560181066288524214332) (lf 1400973)) (node (lf 50033618214931) (lf 1008919572671741992) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1062924286098661384) (lf 16846315731) (lf 16846315731)) (node (lf 3293515) (lf 7305739390291907379208) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 2483101701) (lf 3277149) (lf 990866690986934280) (lf 2483101701)) (node (lf 61026049810447) (lf 136353133387896) (lf 909835982286176326) (lf 61026049810447)) (node (lf 65426781003799) (lf 1116988373152989230) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982863588) (lf 945860934504169484) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239495) (lf 819744752043212816) (lf 6789167521225479897124) (lf 3154239495)) (node (lf 135802102669491) (lf 783705503489703952) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589668572) (lf 1135030259721961524) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889492573) (lf 1004423674323501094) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164998020239958042) (lf 131952334995496) (lf 6936777503711955402790) (lf 10478164998020239958042)) (node (lf 516151) (lf 123151745089564) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 8855446067257749012544) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969217) (lf 105015977639996) (lf 8657969217) (lf 8657969217))) (node (node (lf 56628540203047) (lf 1135007172595253302) (lf 8560136024794692288562) (lf 56628540203047)) (node (lf 129206375243915) (lf 105557411659816) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 9298140915524447191126) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 1099005867393450088) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8707601870102859120652) (lf 11208351879)) (node (lf 1581201) (lf 1008923977362178134) (lf 1581201) (lf 1581201)) (node (lf 67626072694859) (lf 9150548926545760272430) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 860278799299035172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1080953530431176720) (lf 9002812838871671652388) (lf 1140957193)) (node (lf 66524279136297) (lf 6863008529720864587792) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 927853685638807606) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 1004418177033715754) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 927837191689322542) (lf 7453331373773036159014) (lf 1319063)) (node (lf 12953526433) (lf 138546787024924) (lf 12953526433) (lf 12953526433)) (node (lf 9150666052579048063176) (lf 1117005970708299854) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227907) (lf 1004423676470984774) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999399) (lf 1116999922454822970) (lf 8560136028093227171896) (lf 57728185999399)) (node (lf 129756131049612) (lf 864793387331960872) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040714415) (lf 1004379691844468744) (lf 16040714415) (lf 16040714415)) (node (lf 3359035) (lf 7305649318299359805448) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3178869) (lf 6936777489418304241676) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 1117015863829921888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 963875879145439284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 945860936114782244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838659591) (lf 105564055535644) (lf 8707709969688055742500) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 9298023783451228373008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1135017069743407162) (lf 7047258149) (lf 7047258149)) (node (lf 1007735) (lf 1004418177570586674) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 13691805748) (lf 6936777505910978658346) (lf 4362346525)) (node (lf 1468229559387742214) (lf 117661166649372) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906726091) (lf 1135043458961997944) (lf 15906726091) (lf 15906726091)) (node (lf 3293453) (lf 115461539430482) (lf 3293453) (lf 3293453))) (node (node (lf 90068884532267569981440010) (lf 1080971125838446656) (lf 1044936275599753272) (lf 90068884532267569981440010)) (node (lf 1071978770998050958) (lf 117661166649384) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 1004411577682149384) (lf 1990771) (lf 1990771)) (node (lf 3227973) (lf 6789167505832317108232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7453250302387237781643) (lf 3359103) (lf 9002956940865608237068) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1008885487810871312) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353229) (lf 123158993305652) (lf 16980353229) (lf 16980353229)) (node (lf 8255332411) (lf 1098968476817285156) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 136352529055772) (lf 1098968476817227812) (lf 1269787)) (node (lf 35738222026781) (lf 7896134284241535614992) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 1117002671636545600) (lf 7047274567) (lf 7047274567)) (node (lf 2056383) (lf 1004418177973239864) (lf 2056383) (lf 2056383))) (node (node (lf 1368227) (lf 878307492667850806) (lf 9002857878166480322602) (lf 1368227)) (node (lf 127556839325832) (lf 981902372551442460) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057873101) (lf 1117024662674407536) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490079) (lf 129755190755416) (lf 3490079) (lf 3490079))) (node (node (lf 12684976269) (lf 131954818441328) (lf 8117477222917199183932) (lf 12684976269)) (node (lf 14698602707) (lf 1080981565829988392) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 860277698176778252) (lf 2007157) (lf 2007157)) (node (lf 3490127) (lf 8117396129536604045320) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p40676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7618d929ca5db00841a752eb868a01040598376836305fc023823103614ba614d8cb0a5cf01cc1d552e587d60f9457852e38f9a1e7e440879ea5c3050c0aa80cca5bf20943b8c8790ee14b7607380fca5b71a1c34284d4a5b3158c2e052d782fe06c296ac073075932c60bf8cb0a5a7159c1d683a9002e1a3426a52d18646082c1a152cf89de19942a052cd820e1122965c5a70332089a1efc49301660f7a964c073075d4b16346840308b54af63ea8829905620a2955c31f05764a760b38334a53303940b582c901f94a3e341810d05b9475e19286931e0b16bc3854f01891e0c9434a870a909b17ec1344809896e4af42bc475189be06423a4c505006a0d7a3a0c1b92496014439ec785031f21cc3a840bb89ae02ec8ef84f109da13bc86491e123c6009c94e906d109a02ec8ef878b0e921f8c27892aa8177063c7fe802109ae4a840c78ffd017643240e3802109ae492a05dc73d031e3ff401080bb23a213d48f0855109ae4ad2339c68b0e1519be33986f10cdd1cf627a91e110124a3c8f1473b8e4a1b3a06dd2ad0f0d02ee05d91dd0e824a643ee873d0ea2036c0c78ffd098212fc00d802900a5036e0c78ffd1012478c26b81c7219213d48f086a103e64ad42a9916c817720248f1818f1ffa4a643ee873d10021d443ed873b100a14747808f05258a10ec22691d70bc20ff41fc800901b60344239838508c211d42368b5b1a6a34bc38992830176013a962c741031e3ff425f84bb075e0ec41d983b5078e478483680bf0b960fc23a0c18f1ffa135c039906d003a1d041a852bb838e492a3a0c7df0e821d740c78ffd00e641b402f928ca5271a842bc528d803a49a605f8088909b4abc93447998fbe172c3a0884d0ae91e3e3f387da842b0834836418fa526478427a90c90f1e20248f184d706961f8c3a4878b031e41b495782152375063e26b818f06961f8c3a4878b09ea43243c78011258a47443cc916d251a492a3ccc7e30e921e2c3ed873b0f3213d4864817500be004426084b9251615640dd81db257644ca962cf031e0e4b0603d807725114a4e0c784d72582432496291d100fa01cc8b6906d004a4a4a963c6a30af14b162a884d70b9615d426b92c3909a1d043ef834aa58315bc404851d030a13e295fc4b7257b2124438882ea57708640d8418d82ea063295cc1750046064a95bc5510ae94abe0ba92a38502064a0c7c18f255d4a462a9857484db1a8c2bb418f831e1e3c8f0826d23764a44012820f20d94a460c790c9004641b43c791e104da49a610491ba8f1f13d4951426da52245b40c7803d238e13fc01d9133005209b48648025040a41b2136c553000205dc40491e309ae130425e81bb050206343c1873b0f1e1e643d481a503ba49a414482d304da4642948c18f25224a8e01390c8a523063c01281fd20d9063e948916d2546063c86484d709ea47841a787df0e82213440491e303f646ec35185cb0aed4a46951818f219213d48f0880923c6135c2a99290a56b0d3c959c57925631f7c956c8671099063e01d913302ee135c0dd818e90134ab440484f72192009c26b924b0376071c8998ffd00764aba94ad2950f314abe26084bf00354a3626084b903764a32404c4f72192009c26b834f09ee432427991e100be0044013817509ae130425c87db0fc61cec3a487990f16492c0dd9133036208a410c880922d94ab63c587490fc613dc955d0c9004e4a6294ed0c90ade008c8f1817509ae130425e84f925464a740c99191050209ac8dd82d305c245b4031855325530774953c7990e764a963ed8352a547135c950c78b253f1d243f18352a53b05ec26b84f109de43248f1827903254a6e32080ed05594a6626b8352a52f00941a947f18fe24a5643887daa52713d48f0855309ee478c948c34f0fbe1d044268579251f1a8c10191baa51b44cc11481b0a51700940bc84eb031d4a2607a80ef02b14a1e2fc869504d54a1632080ed08554a0e0b0813b093a1de44408822a50304ec40b88790ef549fe1f48574a4fb196c330870aa4eb1234253457b868e49d2150c50f0542010c0d945778af612ac2bb527b81ee49e60788158a4ef15442bc52758ad601f41d646d9800a000c93a43df8b7e0f7a36bc6d70dde1b62929c18324a549d62f1825e8f27124c1ef474d8e9a1e4a3f6c8210fd949ce43887f08fcf1cec3f35269800a000c13b9268a14b154c2a890a4a4e321c43cc526f8d4e15e2936c7e90fe520262a981da8e8b1d14404526b89fe0d7241fc73d107d49a616a85e304c11eb63a287ac8fd31cf43f452678aa20e42932c39124c71fdc3ce52618fe221c442447f78e921fda92fc8710f1d1eae3d5879b90ce1e6a92ec00307f5496e30584350cb11d9e42d8766a4b303ac00d525781d2006a92ac0e3003532c602381b2977b123c1ca83de826f04dc098867d05be1abc3df888110e90cce18d833297632ec416182b505822ef25d8cbb119620adc5eb4bb185720b145d852538be209a2928c17f002a131c0da524fa3d20a04865524b82ea063a922d2472496491282fd05f206a09e483d524ba496438413891a2a49b1bdc37781e705ed491e923827d04de09ec85f524b84e609fc8595249887a2852922d245248f491c13b82812161491e868827523314916860918b04f2470a921cd2f07d62b82920c03f0086056291fc1670661) (q (ReplayFast.packedGroup 6 0x11a424e52658bf609aa91fc48525053c160bf939291170c9c99f45e582ee1792444c17f26a11d0600f8740910f05fc9c3488582fe4d6a441c4e12525128e24684a29103123c9b8487f80424cb243cc6871e0921de034926490e70c8499d487186524d2a435c17f2621219e18d930890c3156497d485b890e4b32415c4e9255d1d460ba875090431c84955481b868e4b4a12dc17b04b5062e0ba818a866b0c6c19a4225864208920ecc17903b107760bc81dc83bf05e40ef41db82f2076a14cc31f053106960bb81a4834705dc0d142278642089a110c32104410a5618f829484470c84111419182ea06420c9c175032509860bd826084bb05ec12e47d9863648fa198c31b06610cbe18d832e865b0c6c1964445890e1112224c4870891110e24384428ed71f643b547d78fb21f5a3e4c7d90f911ef63ec87bc8f4f1f643d3413b905604ea06ac82b01a91dd641587748fff20ac3ff47cb9056206a3b4c82b0ed1003e3e5800e8f1b1f2c3c647618f961d823aac7cb0ea91d1e41087468ebf20843af480b9042202a42cc85b10b11e8e42d87a28a0f21ac28347b390d61eca407c86b101d1d2e43c874a90a721e443b481790f2205a3e0c8790f811ec643c87b090632204418475791021d5a40ac88110291fee44087fa8f7f22043df47b591021ed241dc85310c1207e429881e9027214c409480390ce200a3fac8670fe91d76433875c902321cc408480190e620023bfc8710efd1ce64388738900b21c440246ed910e1bb241cc88b0dd920de44186ec906b22243764833910a1bb2418c87f0dd9141e41c8506905f20ec28344b7906612da3c0c831096d1dfe41784b68efb20dc25b4779906a12da09dc77f02751db63be813a8ed71e0409d47578ef204ea06ac76d01a91d2e3b580d480d71d5c035400f8e96003a3a3c747001d1d0e3a1800e8e7f1cfc00747398e72003a9cec3c5075d4a8e0ba84e125450b7618e82dc85bf0c7416f444b890e112a223c487088d108e244842287a3122c1e8449d890a12729bbc16726ed4db6192936c894f1234253534586464d129a7c17f269d4c8e2489322a6af06049ab5349864a4d22974c51925d14e6e390929ca63b156498e52e7868e4b9a202c5fb08094b261a392c8a733139495c528783064a1a947c31d251d4b561a392d4a58b123c9624235865208d21f1c49307c5115e247845687630d1c1d843ab868e0eaa1d4c34707510f7624983dc87b7124c1ed43e189260f82155c32705550abe19382ae85630c9c15842f9864a0be2179c32505e50bc619282f0836705fc0d941af82fe06ba0dac17f036909960c1826484d3060c134537f869210120d6c17f03590dd61a28374885f1244217442d892210b2215c49108550aa619382a8855b0c9c15642678306099a135c18304d507c60c081f086ef0d141bb4373868a0dca1b7c34506dd0dc61a28370875b0d1c1d643af868e0eba213c491084d10a6248842886870c8c1a14bbd8b662ef222fc48f08bd116e247845a88b3123c22c445d891e1172250c48d0941127e246849e894b12342525379868a4dfa9aac2cd26f1134e2699354a72f13dc97c528589224a12426c18310994a6e193929a854305fc150539589de187a9c9ccb10366143c1c041b18a3206c23bdc77b02754e462778541271f131430f479790d61e5a3dcc86b0f714e3634a8c98832b06bc25c8194a71718341a893898fc6218a9c3c03f26fa4b5a9c2c5170a1e19aa9c1c16d01f916262be858909a94e0601d804707014dfe023851906ed4df605780ab00354dee263801525ad4de6193863701ca0ab29bbc4850e421272251c47b09454936087924ca6bb039c9ae537582be0bfc9b9c105023d4dc608880a302b14dbe27685448eef1f643bb535982ce4d629b6c68b05e54dae2878544a6d316c42d784d4a6cf0c9c07282a8a6cb209c434c86b10d14d8e2878540a6c31bc437c86cea6bf1c942c886d0a6bb124431e836708594d6e2488cb1269e18f42165359890a1c8424e92bd06654d5e1a3856b09a94d56263801503654d4e246816d0e4e128a17ac32505e94d469a6934f807606ca9a6c5170a261c2a9a5c1e105e5097e0bd825ea6931a2c17a53478aa605e44044f058e4a3c129a2c72906854d0e422875390421d4a9a0c16901f94cfe07282aea67b05fc28781aea677026c11345e58a06179414784b7034a1d3441b42f7864a0bda99cc3250d160bda99bc70f0c0e1ab299ac4dd0a59075e0bc806303ad4cce2de85b909a94cc62098436a65f05e403181dc894f1cc4253532d89ba0d42995c55302f2018c98281dd265349c43ac53278df21bbc33853258e221ab2991c0e7085549962ac926526394c860129306a63f0c942f685f105e54c760bc806903b94aa6271855302f2018c01292a88fc720843f1531b827a051c07e531989ee187a98bc5db0baa1c2a98ac4f30d92187a989c4c3098a1a5a658c51919614c46276850f25b54c3e191873502e20d0a986c7290da94c2e2d383210136089242bc87710f2215a984c71506614c1e271834ea60b018c94652c789c24b1a981d2710f054c0696d87230e154bfe1a2849309220dda97bc73525ed4bf632f86670e154bee03481da8f5321c43d452f982fa065297bc48d02e2129a97ac16925e702a40664297863e0a5a978c021069e013c977c18f0fb9) (ReplayFast.packedGroup 6 0x524e2df80b307c14e269c4860aa7b702b49ed540b81c2502aa48c3eb1aad523e132924485bf0b7c3e087cea91b4b8c11253c582ce4f12a45c683282150266ab8aed07ce34fa2c1cafb1af60fac6bf454988fe1a241ca8c930b2a115c1dd81490806160ca0483dc8a8f151c25c8548a913078417b548781c218bc09d87bb052d1d0e128824f0e861d141fe548587fe10aaa41c4f30c3d520633d86ae9e4b3c9408f547f832e0924158547d8c7609aaa3dc24b251d51e612582dca8db0384a36547781da10b2a37c0e708594e4e24e93930d5951b6244831d0c5e092c14b87bd10710e761ce944587fe1be422d542586920d1c22c540b8c5e0a5a1cec3ff08b210ac1ce9258a7870e549e153e581c218bc99d53d58eea047a9e1c6ef0de64ede22e93ad82921e4a677c67d0cf633ba9c6d3cd02414c2e23993d49e4b1dd43e34ca581ce4aba650c14908b932761ff92849907022463ac7610fc9319641f87dc967b1bfc36a4abb864a51124b9c039003525c69c9849c811f2aec63a808f27e23272047cc83011e329463a93b71575023e6418b3d28de31940af93c318ea0c342348f251e521c8455d897312e2328404080cb018a023ca3080ff24aa0562650cabb194232341f293ac99432cf4a378c6502be50043ea87cb08d231d4a0583bc98eb320c23f8c74993305bc2534c7599062cf4a378c6502be3294a0087d50eea0c3423084731932307e083811e9577307c63a8abb26163284392946d093e3272985c3eb26a63272649c68927c931d660f8abb190611f464e83eb19421c94a364c1f994a320c55d8c9318ea327460f8ca118ab1cc424f4c1f992631d464e8b3d28de31940af94010faa1dd43e583e9191a307c0408c5508ce3264955c3950942127c09e86ef08b93156186815f28160484a1b8107284a4e3462a4c1f87d232346498b3d183e119c64c83950779307e1f48c8d19262cf4a378c6502be50043e6879f0faa1f2c38a830d2786502c1ef91ff0782307c2b7930b285a19f443b4c9398ea327423c8c8298eb2cf4a378c6502be50043ea87cb10520c6c4b98971090a0fac1f3846926ee328463a8c8d19064aac2d9940b012e0f6c1b08c9328ea50a464c54758f96041c33d813b082e111aa39d1470372437aa37c23f28de2aeaa38c771024151b69e1897312e20f9c63a8c8d190616cc2c785dd0a6614e496d946ca8df51bc1208ca0a8df0fac64e8c8327af05c439a93d6a7631c9c9d8546d88fe1b52a35c1e7003551a61b283e0a8cf0d841bd546588fe4c32a31c81710495186199945f824251763ba87d4a8b711fc1e254598b86091aa2bc72727fd51560d3801aa8a713c42a25431820a0c1ca18542581fe041ca12545182b20a9411a47fd902e1ff2a27c7350949513637886f90da9512e2bc94498ec22142a23c6390e15511634782f5288717d43855441907e1e12a1fc7f70ef150f634982f6a8770ffc22d86f9085550e60b884a38e4e128aa1bc10505fe0482a00c30d280150161839404a86b1c0411a5433820a50c633e82dea85f1c54a16c3330d5e50ae42987cea8532ef4a13c0b1015a006aa12c45d1931508e1ff9322a8431c9c23e93b2a83f1e343f2541d83ca15b2a0dd257055d506634a845ea82f040408f540f8b1a1352a06c3ff08bd5016082846902c220943b8811ea7f3039415653cd8eee21f29e1cb3d281a4f34641858f0e4a4fe464e897312e2503c55d83e718ea32342d985dd0a7214cc96d940508c21194a0b93c3193150169fc8c9d281a058417d940518ca4f143ea8775062a4dd462a541788c2505630a86cea82711849df5411821a1122a07c243279950369fc8c9d280a31940b38ca5279a0bec59e8469278a1f543e582430416082455d83e7190632341df940b870e0e549498c98a8130d8c26a540780764b5aa02c2412799500e28792d6a8031c5419953ff88fa127a9fec16d09454fee39893d0a7f34f349f7c731270d4f369f78c9d19064f3465093f90e6e1b141f593b715754fe619e93cca7ef14641ba53f5829203329f7cca1279a1cd43938ca519061bcc17d8b3d18ca4f2c3ea87cb08f24fcc55d83e9191a12840a093ef0f254fce23c93f182de12829f7c387072a32649f6c10708ce4fae33d8448a7d3118425053e788fe4eda9f2c39508b94f8e02d92f4a7c313949efd39927bb036c2bc53db873201fa9ecc39507bd04de33e86af026e21d43cf8224a79b4f3463a53d788f212929eac39502261a5422e53d386c20f729e6cca119064f3455d83eb193a4f4623c849ea79b4f1c64e83e5191a05a49e653cf86c20f84380842ca79b024c02d92f2a797057c9e4c71f06654f1e0b79274a78b1c8419953c3a6d20eec2ee839b0a6613522cac5950c3a1b3a9e0d2df02414efe10593bd84120f129ddc4ef0a894ee69c4834aa76f166c04983c490bb1f5c42e53b588c2127a9d9c16f09494ec60b784a2a75f00e402e53ad848632829d5c5ad044d4ea6287934ea74f1d143f053a5862209aa9d1c67b088d4e860a780fca73f1274357939390a620929c3c16d24e94aae2d98bbd25561e4a9b8c7e30ef14d6e27892f8807300dc01c8158a6a31d1c3bc534b8a1a4cfe2768540a67704ec41a53118b660f82984c4e727154bee2049284a5a713b49b152cd8b661772957c36108594aae64c8387252719ec42d52838e26))) (q (ReplayFast.packedGroup 6 0x1e04724827328b239323c0d4d7064e0ca413c8eea84af0934a7595090bc6507c12b8e550fda53ac7a2950b0f0237742a994fd1d71095ea0f82571cee49ac3f6c027038e53fc1a84257a83e13fc2f1817b064a0c9c1949507299a37040188021035a06bc00884c303e239142a982570ef239643f692a50759541e2f18325064e0ca412c81c7035a06bca6687810022130c2a981f11b95507e7388f95299a37bca838e2f2732507c9765509aa12543c7735509aa12543e19283270652543a12cc02703234a840c8424d864a0c9c194824d04b25424a87c267098a06baa86c03100a5542619383291c923bae77581ad004e00ec6e781c72a0b54149254259864a0c9c7cd8e991dcd09361928327065205ec12c8e711f2a53346f795071c5e4bb43ed87e50f1a4e6412681ad035e004426184fb03e21dfc2a98ec6aa0f53ac7a08031004e0c9c19495071eaa06bc1928329098613ec12b8ec700e301c40f85507a9d63d04018802729d63d041938329035e541c3f7878d032609d41048f2caa0f130c27d92d5254b0f1c1ae47e980c6022212cc2592a0e1fa4935d4cd1be91fa6a8587e89bbb53346f047e9804e37743f392a48f03542ca84817b0f021fa46eed4eb064e0ca40d681af299a00a400884c31bba37841d683c724d5542e013950902f61544653824d253f4a7c3bc5509a9d60c9c19484fb09fe06d401d8ddc994f009ca6e424d864a0c9c128824d194d541e12c94cd1b810966a758325064e0ca4a8381c7035a06bc72a8e770052004426184fb004207c472282571cb20eb41e3926b0fce1f6c97642578aa605ec192832700d20d3c3ed877f0e72096412b8ca6aa0f53aca8394bf1ca9541e010803129f20d3aa82c0212a071e2c3f19306aa03007c3c254ff803e52eaa7ec325065253ee2b5807d03e153e63f2875500a553dea20852aa9eb154c3bf54f3a9ce0152a78c559072153be3a287eaa9db122c050813a8f0b014c0c78785249553ae193832929d3146402381b49e273c4ca748f850c9a3de2a74c6510c9e3e6a789cf031e16192c78954e7864e0ca499e54e58a7a19a2964c55f2591363e0328d8f0115538e0088094a9c3517408f54df8386014aa6ed2a10325113622692c8a9b702fc02854d3807a0dd2a67c0690ab20e4a754c64b0c193a962af859c8ae74ab42b94ea1965e02223d5c001000607743d582608f4f1e9c41c476d8f461db274cc5f104cd315e17f8c569d1f018c0454e8b85aa3a1e2a9932e965f1d743c34b2d965e2cb41808b3e9d071bdc38286709c7f13fc99a4e05804e52526e3c50d06e9305e2f480d307f514be60b819080ab0c9419394cf1d0e38fc29786f7064e1c1419180551d5209e46238b9b1b8e3a2c163866d011d371e19383231d0e38fc02a8ea904f2178c74c82d101f219146e3801f10c9305e306883b0f1101567438e3f1d320c9c1918c1704e23a2c16880f90c8a19946e38ea1003e534c92583290646015260bc3270a5e0ca460b8325188a3a1c71f8e9916563a3c104820b03ea38147528e83273207543c394d9a55a0c94191857929a31a6418c4b2b864e0c8c6238325188a0bfc5954e87a72e3aa4192832706460994a6c8e8725f209cc2788e8b28b353541684e999d32138c1038ea49d3313ac71f452f9d3203e41938e9929ba38fca6d864529a20c946e3801f04ca3a1c2978ea10cca3aa474ec4e90bc6219630688650f1a064a297d4dd1c7e007c19194db0c8a534419484df038e1d4402ac78b0f0a1d4c41f80550a5e02dca2c4e99a9b61bdc382866d1d16534437b81430646537c15d8e9924ea318424b840d1d39537ea6886f70286537c5d5840d0949537ea6d94d10c32103458a8baf08d23a72a6ed39729a25362a6dd4d1064e0c8c04782d11d160af415f8b9ea9b33aa4193832325f213c475094d5011e0b443268e8aa9ab1bdc3828668a9a35344a6b8e87064a0c9c19194d51c7e09c413c82751d163aa474782d10c320c62a6ad4d71d0e1bdc193870506464e5c75482731d164be4168853b0cd15346a6b8e8729a20c941938323199e2f0415a8e8b05a203e4a6a54d7864a0c9c13254d59b8e534c71f86f70e0a4e5c97c84f10cd1534e0e382791d42199475454d1864a0c9c12594cf84ca3a1aa66c3270652532e01d81aca9930c2c43354c7863a19f441854c5a98a31641808c4ea98b0c141858ccea9870c04070862f04960ad414b88670f6a1f3269ec7d710712b8e69e8ae31a760fa45744ae387d60f945714d3d95d634f41f38d54a9832cc463b8307189d52fe01394bd869652eea0f924aa88717e4a2154b98cfa1abaa5bc6150c3a4ccaa5ac14708bd52ce03b806d077d52c600f81c309d209fc39ec0530e7a0642a57c02f0042014ca56d2ef069952ae089869508b552a639186190cd94e4e3899392a94f1cb433640a38146029400d54a580ae006aa51c105294319f416e549f862a4ce2a27c171289d527631f82b0a9371cb493a54998c5e038414c549788d204823bec78d0ef9525627583509a7f356c1f28d3ea8d30f945b253c182c2041c23293c10939339633e867b19c950ce076842e9b5b189432b4d95978e304ca198b209b230ffc2134ced8cfa19ec6764d8f88ce0e4a588c0b10b6651a2585cd8f07ce2c2a580cb011b5a2c441f38d9496032c041f583e91b212c0658683e51601) (q (ReplayFast.packedGroup 6 0x19ec231830b2992550ea1586ac9c7f38c426e8e3f2a8e55341a887e50f1a550c27992f8aa9b009c9cb8e02908b21143f1834aaa8f38c4aa393972a9a384a71fce271c621bd43818e3d0cd2192c71f55458922123c2ef85e126fe388271fc4dd011e553c71f88450fc60d440139544aa9f553c70b82812a89553eaa38e130422553670181c701f236faaa5c3490809552627a92f8aa8f0714aa2c2071c05550e9258e02aa8338649bc8e06aa7f123c249953d8abe0ea2a9dc03d06e138fe26e8491092638fc70c93791c0e140429646b18e261ac2431c69502260bda36cc4e710be218c3d487e30db20d42a16c7150cf650b2a9cc55129ff138ca7f53f7808e4fdaa34d46916b954de39586708ce71c94339553598ca14aaa99c4dd0ca206fc29653f5827a4fd29d9c72d276554c62878e5eaa5f08a496b419180ca0642a96c50d06e554ae14d8264aa531cac33495278e021772004c3fb00120d7a95fd2bf2a2d54963448456aa4715ac1d75521a882492aa8fc0650111018606880610e7154762a895178b9615d2933c06524cd50ce27f803106b93d0627f8f409cbf0a6c0d94e298d161b4270fc29b04d11eb632094328f5700441d6478986de0ddc01e838484c3079c08782f084b7034c13a82611cbe064a0c5c18b095a06343c192710f52096a0c5c25d0f561eb43c4818a99a701541938323037606e416880f90cca37ba3bcce0d183209d470a8cd31c521de42058e1e8ef313ac01392a10ef232cca8ad3a706a51de613a8e1504e238441058e330bd213ac013805502ee10f470d83530fbe1f8c95685530aea492c3bc85c3037613ec9678e2ea8c303e46de4cd3864a0c8c669425b84ba096c259800b03b939f62758e6b804e064a72fc7a90f0533cea0087570f9933c60af94609967034c6594cd38d960c62659c5e907f930662758ca6968f1f5c4374071a9ae37fca8a8e511c921bfc37b83270646306413b8e7d168e0c1416a824b05fa39146598071081a1b525a3ce5104ee39f437f83250dee050c0a583230816103472f845b1cd612946788c450daa545c6698309168d33c6192832306160c3c5a04c4599e233cc2328b4c98330c94a8a8e5129ae39246ff81f71c8a0b541938c4500aa0ca460c8199173911361da844caa3721bc3eb8334aa331c6c19a551788761b1c4418e6b087a3962a8ac2091bfd544e2068e6aaa17131425e8544a9ff0d4c9588574a9e74e9c1fd54d9864a0c9c74c52c98486150a75cc32504c93956326860c91070edc9644071864a0ca42b0807080ab015475c47818aa6220a0c8c43d072501563c081911caa01540e394cd2a1e373a75cceb90322395426f94bc81b7036c2ba4f4180623d029a1c4ff0b9614aa935d2ad1b1f49dc2a88d8e9b970ca4191824680a301449a1852a8f033ae472a819109be53cc75c8e550322137c02a8325064e0ca493581930f0209d40d681af299a376400884c303e20d3c6e587df0aa65362935ceb924d553ce0e394bb29fd49ae72a819109be4a823c0ce550322137c0c294f300aa064c3c0926aa54b0f241c84eb9804e39520c8c055299a53cc02a8e55030a37bc00f92a50322542c7ca4191a9e637bc75c92a529fe1f7c9568f5503220ca419185750b86544604982469d734a9475c550b8f02542c0c952a5a9e639540c28f669d7353cc9528f951caa37bc00f80552a16492c0c9950f1dce09e413a8eb91f35542e3c587e329fd541e1e48065072153fe72a801f069d4a96a79856f29fd3d562a985511d8e53f47aa4e5580aa533472a92a52a0e370400e8dfeaa0f3954a83550985aa1eaa72ac2051caa507c9524e1b9c1253f470d526da4da0e42a83c20700aa53cca6694ff8e121bdc194832325c253ae2ee8246a9ab0ca419192e1048d4a96a79805529aa4a9473854d5a9aa0ca402a8327032b05fc0ca54d5864a0ca402a8327035e130c0d6801103e213ec01484dd032253341a787dd107e1f943b083231b823914a6a8e4d29d6170c294864505a153ae1948323048e02dc04987e91bfd53563f287550392014aa2cc6a124ed064602a94e70321507e01380211b814bbe010835125de01420c8c055254a064296ac1c9004253e2952c17f064e0ca40ca419183223d9e26e84eb1ce13d16261859c8323064402a4f4187920d7272ad4cd00a9377606987388fdb0c941938266849b157c96a4191849a1e040c88e551ce239f4a6a808f0c9639920c8c24d0f021fb41938329064606447cd94d5035a533416880291bde52c478541918dee1c140c88669064e0c8c1684191804e1bdc382866b011e53340c88dfb0c9a374a3f6c24d0f0253ac6ee804b1e821fb40a88705085a0e047bc8c6d0826102c7b34f41804e1e04a758f410323071c0c84ddd8bfe3774a758325064e0ca412c8f45035a06bca668011098607c41c08dcb05aa313a775c4cb0c3d1e06a6b87811c923bac72682570f02395673294eb1caa53346e08031004239c427f83510fb6102c3f38e5f08260d7a775c325064609cc1378e7d1dd639423c0c7811bba09d47a2820b004e0d44a7f94cd1bb13d16a668eb91f36071c6fd4eb9864a0c8c75c8f2d1dd71b2418c4eb9838e082c6ec4ddda9ae3b9ca5f81c7299a373a3c0d4d70bfe09e413f8ed304af0c9c1919458849b093412b94d70f0239c413c8ee68f03535c2ff83270646) (ReplayFast.packedGroup 6 0x137c95c4d8f887a32ca3d8c0810006055c0a6840b1cea01fc6c787b11cd637ccab08e8585a64aa26f9c4d900c605e42058ec91be63d3476e85e9004a0d4c3ed87e5100a3d0a6f9c02506a61f6c3f287df24e61d8493547b18006102c73a8d8f00c605e43d88f771eca3d4c2ac84dd004a0d4c3ed87e524e2201474295611dca034c2f483fb001e1dfc209802909f64bfc79f47b18006102c73a8d8f00c605e4040814d02ae01fc37e86f50e061ec47a68f5109ba00941a987db0fca20143c68f3109663d0c76e85f12ac20bdc10893151cba19c494582b3037637ca7a1c40b1e9a3d4406983fb001e104c0148f3b25fe0d14264801a9e632014938806302f23a14ab08edd01a617a41fd800f0efe104c01484fb25fe3cea3d8c55909ba00941a987db0fca49c4939878d03223a14ab08edf1e62398c3d8928b0d92071418c83371dfd3cc61088f1d05aa4c72742c2d3265d363e37e8491029a124c75e8ebf1d863b1426e8025087a0d4c3ed87e50fba1f7c93988050ec220fc95681911966363c25784b31d5e3b341fc85f104d6104c17b8ebb04224c549bc8e470c8a3a14774c1bb266939d620581f91cd6000c73a8ec99ea64c843ed92730aa2499c3ef92ad0fca1d8401284d924fe547a73ad3210fbe4ab43f287610fb649cc012800309b2363c0f98e5d03ea1ec2735c0810786000c37a848d09221c0c2478f5b1f223e0c7b6843d09ba00946b58d7106a610c43ed8d75100a19c41668cb324a63bb26dbc11901151ec601184df0fb61f9493988050ec21e34735924b038a06ec0e38e7500ca022c6db8f291e3a10f43d84e759e3609d46f947b18bfe32cc3d88df39d2a3bec76e829b24a51ec66598065071e022c1c980890966057404e83fd019e03443d88db7823236866f680f91e111ec62418db7050a1ec43bd4c758fca1d840454b85876654fa59fce8f106731d498348078ca621a4419473f891a123c1dc86c709010e26259839286bb0ed4973400d806a14141ae40058e7e1fd49334003967e3d5c5c28551000a3e340068f69087a0fd41c48f9f0bc20ff4005800307261fc49834389a72e0e2473a43f58aa2201c3a287f50fc20e4c0009306871300147c6800d1ed22cfc7ab843d170a138c2a88027260e1f6c3ef9273100a4ab41c98cb300d23ba476485f104d60b849378f30801b00147c68b8509c62cfc7ab855108163e7c35092b30695001600284091ed1001659f8f57000a0034aac87db170a138c2a88da1081a3e7c2f0877f09f6553a002cb3f1eae2e142a895590fb649cc1c984e31b421bd43818409081a3da47be86691f3e0fdc1fa841307123d0c00280210efe37cc27d9563807a4bfaaaccb851c63138c1a54b85970a55647184f9998fe2ccc2328c7c9e1b555c2074b859f323c345c2840b1ed12e162068025167e3d5c7c68da102a612443818493087a3df42098f4326f20d343ed880519663ba492985f1055e0b3498a8b8502323cc2a6ec7e106993c36a6e8f8d1f3e2cfc7ab80651b421bd42468703091e124c2048f691efa19a401284e706a61f6c1c483f7191a3c346d38d51070a016c5854f0d891a123c30384311ae211fc6d44c8d891a123c047843119290e2624984911b42104c7a193791d4605dc40285e1167e3d5c1fe8739005200bc97f8df3097213ec07c877f25f23c341c48e750c9e09fc64654dd9f32009459f8f5708c23e7c03284e706a61f943b0808b02323cc4a6e840e970b12342478b8508622e1aa6ec491091e0d242028ee9042239d401284e704f2537259fc48d0922123c24995671d922cfc7b495630812102c9bf8f8d1f3e131426584e70762004403992ff1c6200941a987e50fbe1d8495687811f320dec3f480b70b262b8aab1c491091e124c1d4955f89964dfa59fcda1091e124c59f8e3100e60ec4261954f8922124c7be87892a9d2cfeab3955f1f32558cab58f8d2ade3b2437e86f5091a05140a6848f04063cc417b86a70232311459f82d505fa3ba45ac826505920d0aab9d2a92ae30b4c18c556faabe55acab186fd0dea55b610186d4aad7557c7cc8da12ace3b242a981790922124c2068f7d1f3e138c99084130bc21f6c7a1877f09f61e22ab4c40d0da1558eab3955f010239d410b95672ac63b22ab3c48f0926559603e856b0761558eaaf8f990aa6139499092a90fca1f7c169878d255a4e642bc869906320cdc786827f04e23e7c77495618be209aaaafc48f092654fc2af83b307623e3402f8025069a1f943b0808b0232082c7984d3f9a7e355aaaec83b0c1555661068f98aaaf1244247954aaaa306e4a57554f88263d0a6c4c153028a016c07e4b078922124caa8954f1b12555c583481190221f726d0cda12ab21c1c37a955b8b26177269bcd4507ce34daaaccda10486555294ec721253a02842d6948caaab12445798491092655541f38d60aaab12342488d6c9b43368424684911ada3684aaa849109260f946b05555892235ba6d0d5550922124c6c4848d1b425564583c3e7160d556604995578922055c0a280cd00b6351aaaac491092655541f283eb15fe024caa75555891a12442498d8707d22c140499550a8cb166ca32555381121d7439f554f82ae12440a2849307ca0fac69b954f15fd55460ab848d092205142498d871b420fa46a28b052a9f016c066554d8e3e0cbaaa3c1670e42)))) (q (q (ReplayFast.packedGroup 6 0x3714734849701f210e43288e4e8883000c22087610fca4cb2220c0bf0fd1101622087b10132000c202851e8b8b102c731451faace391c2a98f1a880b000c04c8441080a3d7473a851f09b200941a787dd107e1f8441d9567081a3b44325860b1e3612bc2b885288a3f000c22084d9004a0264202834f0fbe4ab43f287610fb649c47ae84610dea120c381848f02f2018c2a9840d0a3e3a1c04492b51d1e15d43bf8669063a0b4c6778105060e05742e285c909fa047c3bb88389ebb12cc78dc4d9004a1e6273ac4091cea3d8c2f0840d1f1139d6ab38ec309b205e42a993210fb61dfc28084ff1dd9101600195671e3610140128ec509b20d3c3f0883b1cea3d5c9cb8ed09eaf1a843054e758bbe3abc75f93970bc239d2202c0032ace10142ef8eaf1eae4e5c73a4ecd83224cd273acecd1f25101678d800309b24e5c7ae84051ce93d762a981791e693d5e2a9817909b21e0473a8f650bc23cd69b893209e37559c0018f1b0c963b0c7bb87818f024ac49904f1b9e364e5c7c94f1b8006559c9cb8ecc8a3f154c0bc84d9069e1f6c3ef877f255a147c2ba4ecd89b23b440128553256a1a9c1018f388883000c26e8025000602643d8834f1cf611046dad3971f4511063ed8db51eda559c76681790882123c24985e10efe152c1d880110fb620143f392f909724bfc7a4800908263e0a6daceaf1a9312f497c47b180061ec46a48db488831244249850109fe11026dac0231e3637e46da81c725661e2c3a994da9e37137c01194bd038a03e47884741805e1d0275ec7e50ec21fa26a4cd490006154c01184df0f331e641a84d499a9202626f1c0810789352600184df2ace52fc0e281c71d6603e46e647b18046000c26f87b10fca0d423d8c48f0132124c2af83b10022017c5c280230006137c3b0878d0116022492592b3016e07140dd87b1041603e46f681191bb51ec624884931d1a37549bc837b00b914be1408df28a470f24006419198ca0d4204cc1910812000c04c8f3509b200943d8852f0aa2378c2918e811f1a4ad435181f51ca5148e38186f50cd23cd4012800309b2102424884932542492c95985230376379c6fe8dc91bd24de43258ddf0702104c6a4452380063cd426c8025249606ec0e281750aa2020438386f50bba3af41df8f1b0bc23d5c29185211afd3d5e26c92be9e37102407c8efe9d7b1364100951d0792212493992669bc710340c8452f804a3cd472e840d000614bc6f192b30f161f8c7ab452f88123d3400184d901f23d742f080031df60714326827f0a5d1ec60c8809900063cd426c84091e363d343d88ebc9e37064404c8f350aa2009400184d90102123424783530fbe4ab42bc8699077e12020d1c501005e07040d14ebda72e080c0f98f5d1e363af42f086a3268d3d6ea24928c9e6b00947ad806508123db40018f9f1bf2103493f8fa31f061f943f084dd0bc2192c3b0878d1076022c306860b25660c3c73d82031e694ace26f92baa517137c925527fa65a000a7cfc00301f23c4437a87030ce23e0c3288f9ea4d71f8440993309f3f1c1c37a848d09261774580805b1a7d36d62488493006200bc220cf4926f23a9a04cc003004a13740c8926b06a61f947cf87db0fc220ec4028003040e1d84206840908c2120c7258e811cc636d472e817b01a617a465980650882003c1fd808b0112026406f815d0eae39a43b7864b023e09dc306526b881a008c00184df24d60d4c3f2878d249607140e38f1501f237f2935c0230006137c7cf83530fca1e346f9828104f2082c76c4f9f80061bf40a69557081a081c0fc820b05ee3e3426f80232542008c26f924b1f3e07140dd8f152a563aaa7cfc02309be492c6f981c503760a041328ef305363a427c6c49109263a047318e5d1c8e137401285e106a605e42ac87db0efe3df628084ff1ed3390c9bc8e569eaf21fc6f14f4382ce1c8419a92bd26ed3d065ba84651af53cc6798864d0c963c1a798cf890ca23c52764c48d091e35446ab846516cd1ec624884930a0213fc74a93791e75002625984af00111d461fb83570e7112c626e81c70a5906463d88ec90006137401283530fb61f943ef87e70f1a4ab425881910c9a192c7a88f071e623d0473481bb0ea209e47868ee29e835524a2c8f829e63000c7768f5101f23d046f44191880a0642776c49109263a6c9bc8f3c8963000c258850109fe0802258c0031f12009426e83530fca1d540c886511e2a103c75784c5097a12c497c8e8101f237f476ec1c72a1912c624884930f123d2a202c4dd0962140427f8201081e0094248848f09260d2420283530fc220ec305860d0d421a9476e93791e323d2476d821104f2395a76ecea71d223a2410882791c85080624884931d564de47a54191804a1374248848f04023d741a987db24e606442078349080a3bbc0bd877f0aa215647d181f91da13abe248848f26fd0646248848f0966177c0c8937f1ee1080601284dd06a61f6c3f0883b081e1374248848f069210149bf85df097a182c30686a10d4a4be4798817504f21dfc7768edd1db215641008eae9e63137472e8e7b1c96394c0bd877f0ab208047234ec98f62000c248848f1f26136c0128ec91eca0d242028ee51eee4dfc2f1864b097a4e2c13c92f91cdd3b263d883f3081d39d624884930a0213fc74f93791e7d39ae9cb8e629be7) (q (ReplayFast.packedGroup 6 0x19ec08386ad2b8f4f3408f55bb90d2214c30395ba852f1ee414b55c58c4e531a61bcc3907ce30daac1c0ed056125c624a95828d6325c435855c381f20e12ae0c6f30e0219a2adfd2df093956f638c8c10ab771aac36f8656ab73214c35855b7862609aaadac469061a4af2ad9c14705610a663dc8298ab63009c1a955af81da0abaad6d2712b0115ce2b98786ab5704fc21655a982be569e1868866824f205c3e74125820e4e34a4041238246049c0924c8b99162ae41f38c9a95232a6454895a587ca2a5aad1c043036556861678546ab3f4994158559d88ee1b3a6bfcd7f086235baacdc11305f1566602392d6ab2f34541f38d1eab2b0cc4ac9cb470cb15646171826aab1f1c3c3038656ab1b4ac4983558b8fb61f9c1af5589ab024a5499052bda6ee4af43ec552d86f200f4a9655418c0e0b0c8e15535aa6a0d3a766c4dd1d99096e2f4825aa90f1224a4354558306515295ac4e32569395626d8e54aa2f058caa04779a9ae1de27abc4e11ead533626c9516a92f0584a4b4889a99a2222ab5c5092ad553d60b094f4a78311949e04673864a19caa99c5012a65561e2719276a9db0c84a76459588fe1652965c3212595528e18394a2a80311e42504ea382be5002649c477192521860bc88608fb31c843ec400980123a8aac2d5852b0e270417f8900ab0f0c0418688daab0b268c4f2830711bd560e5f583e717dd5606031957f8aa6076aabec4e706a155ee1cc80ad07b951de3209476aaf31424285870aaa5f143ca9755778c4e0a5a913c1e110c5488e6a68ae707ce34e290fd227244610f490f55758e021bec2fe9368aadf01141b8556d8ac60ec2ab5c55b09da1352aacc04102b1553e1f58d30aa8b02842d683d0aa830cb49718872831754fc02a8f0b1d8e3b9c16a828b031554fe02a81bb036e3c2aa8fc14d02965476a21826aa9eb119424e52bf88624afa620cfc31fda09d48054b0d9882026c58654f384960a12a6dc5b709a94aae23792aaa9771bec3c9545980f611441d754498de61bec36754378e4619a29e0c10726e14e2e0b0811ea6e30584090534382be50da95fc7191b594aee246848f1a9a2d842348d52a53f124424784651ad53b762488b6c9a9312a428e84dd01321104622840b257635247138e691f063d8c7718175004e17a494f854b0aa220f47a84d49a5761474205884b188a0d541bd851d0882212c6a480f91dba392c73192bf266b104c2f480d329e53b7626e802706a21f6c3f288050eaa3b746f38dd1265b104c60b52bf90fe371295dc84b06aa14742208c4508160024929829b1cea3526381851d0dea19c426e92bb1cd23e0c7838027038a352498352bb8e0e1bd424684930a3a177495d86511a7d4aee38386f50a3a17742488eff1e22104c2e58d468dcb111c3728756a573124424785ef26fd4ace1f3804ea4ff17c430f4f8d84163c427bec77f0a9620f27b4c71927813b2619b8e5e9a931f7441f934280133a6c7be884b09521bd4381851d09ba3e342208e4302ea002474b840908163a7c3348f691d91002620983510fb61f9c402800906be1dfc01885e10bd237247558d491d113e7e20386689f1b009c2208e429efb212c1aa8e749ed33aac3258e9a9e930cdc1684f3b83c2527a78dc22905ed3616209843d07923612425c51d10961104753c49109263da2425c84b1c6e381e00f887f1c0e1f9274ac01f2565397e14d82d09c0f1e34959484b8a3a212c04c8e1890973a9c74a8e5f098612a4102883d1cae3cec26f820d1e925474425883f1c0e14aa753ce950a3a172c6228f489d2b124c24893791cbe130c28e80990882311470c8e431d4e20f401385cb2a723a52703c1c51c0d397e28e95631cbe110472b4e5f9e3638fc72f8e1d0952137c0e280271dda19447664f5d838a137c12c4f1baac63a4c01d81530e06092407c8ed1855a06ca75bc0c900b939d628e837a8953140427f8eb71c6e12a471f8e751c0f03e470e44a98a3a13ec28084ff1d6e38dc2208e070952397c70e81c5297d397eab18e5e9d6f147476881c71d6d39d673a851d04e23ada768c51d0882381c00f887f095252ea71fc491092638fa75bc4411c0d397e749803b1cbd39d673a84ff0a0212a428e84411c0e09640e380f91c6d39d628084ff1c3a14742208e07038a12a412c4e3f9db64de47444e378922124c6ef93791b91387624884931dee4de47464e198922124caa04785805e1e1270bc3b90d9a12023a7d25f0e9d382e0dd81c71b91381e24884931ef935260a9870324a603e4157473d805e1cf2622c099041a38fa41ec48f092601cc1d84441840a110404c80030dea1c0c71f8e3709b2311470c93971c7a55143348e270c96172c41e4c459c7e38dc001849309224de470384d9081a38f4aa28c4519df1f6c1a54c458a0205dc26c877f0f62154470595671c392e162a8877e948b1f9c3a4483d89fe102471084911c4e104c2948a45107a1f9c40280090efd1ec60bc84d929e9110637e86f5040e55b41038099088208147168e370d4e080c70b45c9840a38b2220c0990881147e21e8efa88831bf4246814d091e08140f982031c5a0bdc7058e17188a0b5470784059a9209aa04cc003091e124c04c95670f6210145c2855f0762017c01284411c8e3b14108932d1d6e1f943b08db6888311045c28003265a1f8440982071cde) (ReplayFast.packedGroup 6 0xad4a3657118e5a127ab87c55f07615c3628a870aae1755e429f56ffa98a5bfab84c72d09495c1e0b194c2ae0b05fc11a570380260172a1ad43505610dc60208370ae03058c19956ff9a020bf466f47a789160c842d687a7044d5bf602e8037007a0f82b7dc37500821e4ab7cc03d00b9564eac98334adef166c36b56f58dde1be433656f38a6614e496d559f81da51dc94294752b3d5bc60b5831726895bbe30c9436addb14dc29892daadd700441d756e981ca0ac2b73cd4900055b960b6949aadc714341bc8542adc313b4261855d25fa1502b6fc301162d5b7658c8bd9060e2efab48c4eb2d2158c638c9630abdf18e4af74d1f8e2e347aae8c6392ba15b66010957caba71cb49e355af8c72574aaccc6412b5d51d628c9598a8a3121ca3a439da84a0e72a14c32928a13316a129428976b2ed466296d91a19331615d82c719895b6615f8cacad5f5abc655d6d9057e0b1c65556dba3be43240dd9132adb332ec15d8cfead071744b4156d79aaa353c2328b64adab5b540e281bf21295b5687d81b722995b4e38c849c9d7b3af41a756d1837e071484b4f419e8235d2b67d13523ca06ec86556cd8046512ab65c1cd2d931e5c3e856c7a28e437c0dd9218ad8b0f944ff56c38a4e2172b60c5090b815afe3cf92caad7b0d84a3b56bba41a45040dd90d8ad7300ecb4756b780f6115408a4a45948a1f6ab54c4eb04b15a66b548bf09faf3f5cb4c81c70372454ab5ac513035d217642e966ead67450480581b921b15ac68968ff503724302b57cbcd17ce0af45d956ad8aa2154c8b44bb597e62f3c15e8bb49fb73f6c86796ad1f913f6eb5796ad036e3f6ab57d003037244e2b56c1c3037a426ab55d0211faa06ec7e15023a046453c0dc90fcad532fbc1f28beaad2b4c149949580a0535a548ab9105037240a2b4ad6951f9206ec7ed5695838e5a52b53d12d038246fa42ec85d2cd15a960b38161163159aeb358d30a9e301a4a784fd79fae3f140dd9026ad4740f40dc9050ad43070c0dc913aad3f06f484e5351806a4d42b4ecfa703763ec2b4dd03d038240bab4cd1010382425ab4bc4e7220d43c687881c121215a5684d81c122095a361b2837c9f8f5a547ec8fc71f6a06fc7dd4fd9ad1a07140db8fd8ad1b5a348005695ad2a07240de81c321315a56b49908d03824332b49c1c7037244dab48c4e309ba4412b47c51325ad5a360dd8fd0ad1711dc08a4feb8bc2178c7f5460f8bc6183a7f1cfe303763f32b44c5e10c1d5a1eb43900f1f7a06ec7e95687ad0e43740e0908ead0f06e40e39144ad0b1fc41c856838a125a062768542acff3ff486481b9226559de17f9676acfb2f9c5f1843117bd59eeb3d81c1038e4222b3dd0ab0372445a96cc3d325b159e692a80fca897154c031944b011159de0828cf0aceb1a0c2245673820e11949c54cf799f633dc67e567188ca27d2b37c71f0669331e3128cc6acdb13aca5f566b87ca34a267bc3e519ed59a638f85ceaccf1c7c2e7885d2791599609f814f0199598e1a28380acc30d141be565f81260efab2ec67d020a571ab2dc67b020e119c22355c7ab8e1abaa42d48509015966279927eabc709a41795577aba6578a03fc147029e01fc92a47bd863a189c15c824b10721ef43e4812faaee04bc16e565788ea1b3ab2ac4312b29594e1f38cf6ab1f2d1cac7565195be0c3c555564f849620dc3e094a2834b00d40d24d1587ce34525acc303060a2d62b18c71b2c6130f604e809b187957d618795f4ac9b041ca2f564b968e36b2b24c55b0b39591e2cb84d4a8cb0c5ca32564588e21b3ab21c8310d36194aad5d5ab24e959061f58d0aac7f58fc185830d14e958fe5418309157958f623c83baac77005c04a563986ca0122b1bc305168558d62a992b4ab9704fc15754158df61bcca0a54418df61c04ae5418da8820632b19c24b1e4958c63878d22abb3008caec4ccf8606333ab17c1e700fd58b638d83309a0f1194683562b8a220ddab14c0a907b9347e38c871b1a3d565638d9594814b029402456278a220dbaaebd5e12bad2d3617e830906162d32b12ca052c4727ec21889f2ac431c7c6ad561f886233e2b0ecd0b1a120f946814cc78c4e331ab0dc61d289155061859540ac33057c18495f928ba046aa2fc15f0612517cafc4b8f86120c2c5c756178ac60eb2b0ac9c72c272394184895aa63317c498c561180de01b40ac497192e22a3ab07c2e304c958366ad84311a8d582e21880e1247d58261a4840eac0f577c20756058692006ab01c18103062754acd89a2a69304f49a455f58cf6119c08395f4a47f1194083923eab7f11a4adf9496ac03147432c55ff8f120deaafec19929315396379870129c957ee2848542abf3057c1848330abef131426585c0abeb047c9e6d3cd266d57ce15682ab01d24b5aaf8c6fb0de6163c23f86ceabdf100421555ed8b1e1b3a32bc70f02c2195aaf5c403072a115aaf4c17f03060aaa32bc30f08d2181c32b849cabcf531c33e830710ea1ab2af2c817106d3c96a518307020a3c92a6dc5bb29b5578e26a95e186920d1421355df83060d242fd84d4abbb03941669340abb71a0c0868446abb3139492555d7a4b210b2aeac2490bf9574e2009322aba3100421355cf88024a12ae6c2c129911b7e0b08a768caf209c412886910a6195c36f9336ab97117c0a3842eab93))) (q (ReplayFast.packedGroup 6 0xd8c51e86910806536c26a83a10f260524677845c9c6b1bcc1ed4e2b86c2329438083da9c0356bc26a4df7891612142448d8700d60ffc2078d6b88e635921d3c3ff2ba2364421486f90c7a051c92c84d5074e117a31cc48b090a34ec035863907fe35aa6f8d4db07b60f841d0814f1bd75cdc26a4d9f8b6657ea6b5c489090a351231cc06b0912121431c8d6b1b370e546b64d6b80d6116424484850c7233ba375c147029e52ec22f463980d634e431c87010df60f4ca5a842a8c73039c69c836b068a01ac026848508561be431c85070f260e844fc84d48a0f05241ea845e80d7122c2438489090a01ac3758d991b1a34e42838d4c9a7310a4213814f0e020f8268cc487090a12246cc870126451bae375806b16fe11e42074b7f8912121c6b546eb80d64c8c37893868803517419840d5ae321352035c487091237c406a806b1a86367a035cdf125ee122424380d51a3201ac71d86eb025a37ac3988d9b16fe0c3420086a12ccd100606a8df1080237ac3968731009a34e40358df70a823e2a6fbc489090e11e46b54deb890e12249e88d6a9a871c9c9fe40d5880201346f88d391a8605b4a0080d49a8705b4253949b0a820dea69cd35d098a4dfa200cdf1009a38046fb8479093e128437886f3027e0d2424584870912350c69c89f5080210b43c9836b1bd538962d996ed0e1538060a084a108f237de2438d2c9be3122c2438489090a36646c68df106da37dc0568485090e2934b024df7890e12146b8848b090e12146c68df70f2612246cc8df106d629341a4804d072e100426a4df7890e12142448d99149a122c6c68349009a37da6f8c485090e29342458d8d091236641a4804d1be20f846fbc40129b537c62428487149a122c6c684891b3201340a79737085a1c0431c83db09aa0e5c6b84deb872e13526f2c3db07ba1c040a7842e99430f6c1ee86fb1941116622b84590df64eb26e1c113283136ee2b783be99df11cc6b64843a8820f6a348c68d0d221352417c5b30f25200e05483e08fe712242428d6c8dd31c041e9842e8dc7142c31c84d48a5f08a4a3a40d58916121c1b083ff1ac501ae06a8e3b09b601aa06ac0d5004e0094103820d1c01035671d84db01aa0d3c3f2878d041a081c1058e251cce14bc79046dd85023062283c48b090e12242428d9906c2363227ac8010fe511ae39585dc889b1cb4b9244338b665bf21f7c46d2e750e3640988428273212493b41358aa64f72026ce3b09ae013409a806b81aa01aa09ac4d701aa04d41068e24826b135c06a84f5004a0d3c3f2878d1cce14bc1058f2082671f841a540d589121214325834b102210ca035c48b090a0d2c3ee880107da172c7c0404d9c7633bc6dd84ed09e2200c235804d1bee370c013974708123792026c4610fba20043ed92730976135c245848500425d4c6f5838d07de0fb405f804d1c0239842268e5a809b135c035804d297d01ae3ed80210fc2204c41d87e50eaa141ca58805303721e3403582791cf901ae3d081390dd6089c3e184890fce122c1ad878d254605d4939838d09ae5d4c93886e3026604d416e86dd01aa003c035855303b11b7637586e910da20bc36e46018c021dfa283c86909121f9c245835b00421e343aa86eb0dd252c402981b90a0e1b760ba84d71cfa37c43bf85710dd21b74244848524b537c62598603256937ae25d848b090e3e5c73f80bf1c6a3dac1c7806903ee3b2a401c4d725da37dc6e18027260d11ae3f0881f08d637dcba68dea88d700843f0881f0fca1e3426b846b2e9a200c73680bf254638ac1048f2688d7121c2428f971f1e39fc23580bf0d4a38d41048f329b7737c426b8021091212146dd835099df33bc71d4dbb8fc2204c21a8f7a99df135c67788052e9e36ec26b834b0fc2207c4098489090a10d4ba68f7508123d826ddcf971c0a1f6c93987e72ea213b47a38dbb098212fc24584870906006c02f838f25823d627a3c48b091200a401e835b1e8d5d467cb8f7b1c0a1f844098489090a10d27cbd7511f2e13d4739575386a24e9cba74f6b9f1e38d47ac844d1ed55d4627684f11cf1200e245848507de200c1a5574f8bc2121c24483f8ae9b121c2429748ae9701cc00d5747890e12242f09747260d5d26350846aae8f4e9c1fc574590261faa7d0c06d00e61e4a1c6c48b090e15441c64f9d8c6a4c8a7c3c731259939fe24584851f3938ee71d8e7f0912121470287e1102610d47c34f9d9c0a200c1f74e3b9c7600942458485040e3e8498387dd10020fb42e5935b1f3938ee1028e3a84bf17a412f534180ae4d02ba1c55107254b5601792d499130fac1f48c88ae8300ec02e573f95c234bc1f38d28ae7b0c9c31b870aa81f1604a07552380fa548a1b9c04706e55cee0b684a0ae7314dc29884d4a48349040da43738a320dcab9bc63d08595cd626184bb0a89219627488648be717dc2f9870aae67143c0d9480390061f7ab98c5ed0bd61c2ab25c1630e36592c19a55eb8d1a57aab97c53d0bb94eae05093aa9e0f0c34b394f039e0e3c0c0ac572d89da14fab95c7710f9e0cb2b94c6330c621352b23c5852c8d5c9e166888aae4b18d4334572386c24abc0a783e0ae4314f4a9b571f8a6a5c7aa8dc7190586546c95f571f8a764b6ab8ec7230d9d5c6e789808eae33005c1d757178c2250dab8ac63508595c4e1868cf0a8db) (q (ReplayFast.packedGroup 6 0x4be182812e9cf30b1c9cd4e7385961a0631b8670888b111c2228681072139be26184cb04d657ca71dc9cb1392006a716c7b3160d097e069825e9be31c04b5c82ae8abf157c1d747798ef237fa6f6c18102fa085a6f5c3bd2e1e0f126f2c4e309ba139c91e4db989ba5a5a6d0c4ed0b3a366e26184bb0a81361e26384bf0a8134e626484c10a81339e26684c10b3932860c0970496ff4a146584b09a8ee51d4acc4b0785860c2c3038284960b18dc156452b8a0214aa57fc0e5064e1c2c15882ef2a3d220eb2386d08b93154c2bc44199106106473785c9004a4c1c3f287611b3615bc0408025260e1f7c95684e3083239bc0f98da11d89220e7c88419040e39ba221c17726a1106658384eb083237b422185c311064bb43ef92ad0bae3e4494881f71d89220e22185c3083237b4275800316fe12a4a7b8e94888710646f684eb160e4bb4a5f87e516fe06e40e1878d1d3e3c2473e850f259e3e4c14082091e511066275802708322dfca5e4419960e0324249952d1e7e13ac0138b071b7212342488483091e32847a99567107a220c762854b098612ec7c892b5069e1f6c3f287df0fce1e349568e7d2522170c2e685c70a823ddc6738aff07ca2c145848413083219ecaf2844295ff124ca968f3f0922003457f8e9f08264ea47b2955726a9339e583848d09260fac1f482091e520c3c5bc4ca1892654b46738f3e960f36e42468483091e124c71680231a7237b46c38b7f2a5a3cfc27583511eee1f943b08d9b016e030405c8b071ea60ef403283c92aaa022c6508d631aca106420d85550aae041c24c933a960f38b40118d8716fe34e46f684eb06a21f943b08d9b0fbe4ab47bb8c19092654b479f95671d8a36846f28f650826175c5834de5a572555c7c982791dc9368605b848d09263e441e2929125ca0fa46b24d9b81121fa40328ec52ace3d4a6c6ceaf081d2fde1f58bf69b0f38b401184eb297935ae64192ec9a7338b469c8f532ace3b1468cc0631a3134e671680651a33008c2758cefa5da1f943b0926899cf0f2470287db0fce49cc0068e9f0a1e00ec96b94f104523b12650d6851c092dfe00181c5038e36823d7c7150586219c3e895bb0f9d1ac638986b0825f0ae4125867d0c0e04bc3d794f2825f1ed43df812e908711a40b093928fe7186c30984d48dd73ea47d982791f4911662c785dc80d714341b7404d809a01ac245848708b21bac23c8d628dd75cec026445987de01321d3c63528450136026806b0916121c2428d8d145628a42448d87074e11641b3869106d20ffc0888d6b08b50446088801a874f1214035848b009a28ac51484891b0e121c1d38d8c809b122c242806b009a135c27b84f30dd635941e287f31cf238143f2878d004e122c2428b790916121c2428d8d041207dc0c9886310863cca3f9c06b0916121c2428d8d009a13cc3758d65078a13bc27b84d70fe6172c73980271c0a1f943c68b79041207dc0c988631e5e210e1818ce68fe7122c24283ed10021f7426b834a8dd701ac2458485090e35ac6c646e9a71a1ab222cc06b0916121469d406b80d61bc4374942308b11ba622c806b0dd6122424286e91ad91bae23993c28dd30fbc22cc06b0dd211642f78b7e8dd31214243806b1a9a121c2428489170236622f7c4792e751166378973b085f102499144258d5a50acb16406b809a4e1c3f9806b0bde17ac212842f0dd610aa217c04d0bde120c68c8ce8884b013403585ef0fe6120c67483d31a7101ae22c842f0fe64e1c026848500d613bca3384731a5d01ae3f98459084a10bc9c38483090a01ac2398a16884b0d241a38345108501aea6d806b1be21a4426a83a10f260554212870a88b310bc3f99387009a121c242840708b234e2217c7f3270e121c242842f08b21fcc02686e90bde34e2374d3870fe610bc243848519421ba45268a4f29b60f840a78d71072e37aa650c04d090e1214277837b1a991ba69c38485090e10bc5268a4f0fe6013465086e91bca0f6c2f794da99430134243848509e60eec6b846e9890a10bc9c384870fe611661b08d4c885f1fcc21783ff08b110be3f99387072a1ba40a483d7288a10ba374c3950fe64e1c37486fb1c760f82374c3950fe64e1c24283ff08b6051c37483e106c234ba3f9ccef270e12142448a3d147e121c6cc804d19421fccaf58395077613cca6d93ad1e8d1fce9c387f29a8b13cc2ce4ca1890e12142448d991b36121c24284891b3232841b18d449e8f1a4426a83a108b93c9e10592cc9e430e54765c593077533be9c38489090a121c6778d989cff0e541dd4e6d82261a5417a4e67859e05ac1a14e6190fa1f5c1994e5b8c6a4aba283cb470ca9109637c84250a0d10be0aa814f09061c2c2178e3b86c21214697442f885e114c1ed4df790924a426d2c3b301a933a6b9885ef0bd605442154b818de61bc4b91406b898a13241b58df0809b01341f7806a8c7311b424f412d859e091a026cdf70c7201ac0268489090a38ec72d834506c20d941b18a3d0d22103c283846108ea36945c0812d074612142448a3d003504b62448485147a04b46e1879319d21c04a6d95d51e49396e71d806b1bee12142448d3919de103a71dcdf70c7201ac0268483091212141a48e3b06fa0ffc51e840329b60f6c1f083a308aa05040aa89729c770d246fb863900d60134244848506c2) (ReplayFast.packedGroup 6 0x6e4269912293cf27ec4f1c47913d5223e4c1895b049626a413a827904e20d1c1a4888f23c648449179233066e10f43139239257a27ec472847b02be282438a95c8911f260c4ad824b135209d413c84cf09d612fc1a28347069210341a8921f0fca1d544478a090c3e19ec47288432e2227ea447c4bf098e1864a8681c70372134c2a2914c871759844ad84cf068e0d2480d90191f860e2c4c182691fda09e412589e320490e2e7e189e71ffa13ac4ef966112b60d1c1c58c411fda09e48128209041627ac1fbc40d07850e2eb30834506921eb44f983472032406c80a888f099e0a6c1358fd505a600d44d483f706a21f6c3f38739071600324f3c34720320d2480d966112b6133c13f8271204a3fb413582d313c726a421e840d203d277e01080271f85276e25f92f893af13ac92549d38b4e16944e7c93d285628324e5c4e30aea4ac497649a5887a533a0d2c505034925fe37c86d08c4f26944ed897f0c4e279c00a8019068e271c4e78e3b2b9e24d24e3c345068e58a24d2c97f0c4e4ec44f3497fa962091c31389e7002a006471d858f068e24d623f83ba91c3105422348a78a7a0dea313c8e11396189c2f789da8c4f269445389e30e1e189ca58893506420d1c1a4848502c211a44bf849d104620a441a94c728812696a588935068a0d1c2cf85ad07b6273a4bfc431297a274a453d1ff296224d4190960b13b61214389816108d252d44e989a513ae041c33d897f28a2271c45389cf0b5a107641a8415083a4a0422348a7868a0d1cb14837b114e14f41f589de92ff52d44e994b1126a0c8491f80e112fe575631b937b2e4d47fea588935068a0d1c04d80a12baa229a4d2d60b13b6272c1a283470692370c2398457284a1bec0a483e3139e269418384690d320d141a3831923ea0f248ff560b9396581639693d0abcb090c04a55e1868a0d1c9ee55d5ac52273aaaad4d12aaa240aae7c58f07ca277a238c47129ed52c611c94b093530d1c1a489a91b8627daaddd69b038e5a8aadcd5b914c21c7453455b98e2e1c6452e55a7a0523f5c3539686a96308dca585555aaaa2992ac1c3e707d628baaaac46514b1549688190bb04e6432aa7bc34706925492a68d4d108ce11a452754d191ee118c4794627868a0d24313862512fe1eb44e954b1847652c2a5ec345069252ee0738428a96b18d4af054b1a856273c4ef83e9114d519e18394b8a88f1864b045445868a361c1bd542b8b7e50aaa20c9a50cf6370c4eb542b868a0d1c05983e2a83303e433753df878628629eec5b307b54eb614090b8a70b18dc15593852be54e4e186878698af1e1c5a68c56a71b4e9c1fe46b98d861ae43855351983243329a1d5b516354b0628a864129a54ae61649366a543043cb175269978204bc5f4525b860252e292cc477076148f603d83b0873b11cc1ce4fb388d2569c18695b90f9d3ea62ad855d0e153e5eada8a729f2709fc13d92109f2316642c384d49f1f18dca544f8b88ca4af27c2c3df16fd3e06232964c9dd712ec7754bf997f20f9c6054f7f80ea01dc2b646178e021bcc33843a5815a0e92308c6110c2e1352739c72f1ce53dee0b294c29ef30ca4055807b02b133561878cd49c531ca471447fd8ffa5512641d321004a320a7bbc637056109361db824c86cf0d141b395cf09a938061a283671c013dd60128f7389ba1404a9a4f6ba19a192c86843a5874a1e4a752c3b31d493d96012806301121d643b092710fca076c255834e9ec316ccb154f5f8c6a10aa7acc1e10469311e15f8c469c4b1c8c71246a98d52215e42b85ce9ea70394ad14f478c82560a78fc1e90d260be25bfcb7f26f13b860f982349d83004402e4e6784325602732c567089e0eba3a5c74b0ef520360188413001e20341fd4e238c6e5c9a6dbc2ff27952d06082830702410496233812486db16cc1b683e0965b1cbc7334787965a2d345ac8b4083ff01946db4135826a3dfc10381351efe082c78f8e6529ae3b840fec2751831068613c8c18826b0c9419381ff1f0a04d474c8ee0826b06847b081fd1d82138c013813503261e1c95681ff1f0a172434c8e231e3e0b547a34e23864a0c8c18c413583fa3b0401381ff1f0a138c0a8832502aa050c0a5832304ea09c478f8f030632334c34c8135249506860fe8ec11c463d4c7328f591e3e018c012855309c601547af92711d0e56040d08251a5424e620d0c17704a2093c3bf81a10e713d7e1928323109253442e44f599d1609d4938878327313d4e71181fd1d82080c78f8f4f85aa4aa20fecf4f004a009c71181fd1cc93d3e0fa8f1f06520c94a7d8f4f03fe3e1427181f71c463d4c0f98e649ea701942a8827527324f7c3c5875f01160c1c7a3c40b04b63d7a0ffc4e3064a0ca47a98ec129f63d3c2a881ff1c464c843ed87e50f1a01540bb8f471cca535c77085e30efe14049ad8f789e8f0c941938f47273107fe0ff81fd1e3e1b747324f539ea63d647af4f539eca3d4c7114f658f0210247b94f539ea63d861028e649eb33d4c73294d71dc2178c0698f59264208147114f598aa6138c02a81770fb649c43bf82051c46018cac081a1004a1ce27a9c325064e30647a3c27904ca3b8279fc56f07813cce125918a9e5f1244a234f29897a1672784c08126853b9638a810708ce33c216fc2ff2796041416f4ec58e32582a74fc68b2619))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb62f382fb08c20d1c1a487ad05660cdc31387bb059a23fc4c887d50eea4dd460f89bf1b8629524c8c7d92b5257e45308a710e1a4ff23ddc3370c4e0acc17d84610f7623bc0af972b12f70d1c1a49375183e26cc6e18a3a8f77189c17d8461068e0d243dd940b11b2057c19687d50eea4dd460f897b1b8626423ddc62705f611843dd87b50eea1f343ec908120d6307c4818715065d420617d84610d8a4ff423a88f7149e307e0af8c1ea0d7189c44e8a3b14b22644a0587b50f9a56a44794dbb8cf61c54356489d868e0d246e183188f5b179c17d84cf068e0d2444e826904d6370c3d68a471f1e18dc51d8a4b0cf623bc0838461068e103433694a70e1a28fc24081611b76571a3d6c40d0f5941a6032855903b91eb6267826b05c20b4c1a383490f5a41a4209922b20fe43dc80c9182a0d30d141a3922120fa43ac80c91808f5b0d141a3906b210213a413f91c520d21eb48b35081868a0d1c87190a3210240da835c3470692104c835827f21da40e4853908189ce1eb694b87ad0fb541ae1a38349239e431c835916b203301942ac81dd125b4a54702489d8bce0d141a49019113a103480f827f1259407e1a283492352104c8d25019a032406e23f8a10a033179c523840d26aa26341a283491496406431382b5233241748c6918f0c1249ac94b5019949623bc2308311047e26cc45b815d1e494056b728a3e92cf0904521492da31a104c8c7489d868a0d2485b84132169179e23085e7297a258a2f3c2fb099e0d1c1a4901511aa09ac6e18967125a041c244895b2cc2016c44e815d0bce047c3b786e50eae105c80c492d86360c84a58892ca0330d141a48c1921c91b9640a84890826106c3725015869240542099018a02b0d1480a5019983242da80acc1921693d9623088e9142a28940af81071bef53847514c99847a017262bc02709d654546c74c418c6e0aaa4efc3e9256d1fc61e492970fe2499a4d4d3b90c1907fe4ed81fe92c349c46fb477d89d64a5a3a8c27b1cf91ac60ba84e50aa21df40c945e7813a26a44b0942b12590fd6120862687174e4c62b41ff83fe0e2c3a882fb0bce257c47489df0bfe310450c8c9907ea03e451283170d921ac43134c99943217fc47482fb068e0d243658a250902210c6e1867d135931064ef84cf097e1034502d3532e22187a4efc95f071603e44ef45e78ea2179c0ff47f7859e189a2f3c3470692179c23f840f0d9208241e146b1acda381416087df0fee478495695868bcf28149df43f582c20d1c1a484690e26210c3589231245a572424e85e707ea0ff44128771282d281617d838b099e12fc2398479140a187c07c89df11aa25dc4b3896b0e2659cc96f94f493bf133c1a389df04fe09c48d6922f04d6381416982e10fb61eb48c349df899e0d1c4f3826b1c0a0b4c17087db24e2277a502c38b099e0d1cb368e0518321f6c938840d01f22814135826905a60b8471189df26f60b04a584a05802a131c9aa81b313ce06dc13f915093cf464413c91e293bf474498e916c8ea307fc26784bf0ea238143ed87e50fbe20143c692ad13ce277c502861f2c0a10341a49203068e47f49058d8f2aaa466c9438456940b0d1c8fe86992b0e166c90749df93be48424f3ce050fca1e343ef92ad099e12fc4ef921113ce187c512840d11d2482c23497111431279e1a49203068e47f434c9587241e1b1c90594f72491277e73e838b04fe03e48dd475183fe1d4460c828104f60e2c20680f923c526a604d80a1111b22744e389608ea307fc60c888d03fe59b40ff827504f60e2c0c487510fee0e2c2678347069203e407a919128020d2c13587df1b864ab4aaa94d12b0e166c8f047f787160d1c3fb488d91d20c3c1818309144a26b4313868b047e4c34a2788af0b2228641f58a1c8fef03e48e8475181f247720ffc7f7215226a44ef90d9068a439c1a490f3068e43bc1c589e72076019462081ff140a43e4864840d01de0d3487f84290fb609f40fc9273111a258c87e92670ea25d0a620c7590ec249cc3f2834f0956541a502c0f90715279e3fb81f72151277e01281f7207526a63fb81f521511fde1a290e7069243cc1a390ef099e05e403485590fee1e7498e82d304d642e416a90d91352034c1a687db24e6201439c839106ae305a4d4c025041240ea3fbc34721de1564034834521ce1fdc95240db803e139406d924a911f1c4cadf4833804a20cc3f447ada4e24c72269d2a72b010e2eb3089db12b6133c1a3834909a643bc879838b130609a485c824b135210f487c87ad2192223c86c833713be189a447d0b904ee103487f47ad856a0a2ca58925121290e2eb3089db09a60e2c4ad87ad111e24461608910911f4a6431347ad8692276c86487ad0bfe103c4f3888f1221279e23089df9e86279a3d6c9db21921eb44889613111f12fc26394b10c4e4dec16590950a8a070487d47ad93b643244ad90d9066e189c14387b30f5a1f4445593c52a9a27ec64c8a0089a759844ed838b13be256c2699015111e09c413c82751222071c0dc8c41241a477c8a68337041207d49bd86272102461410c8f650f5b0d141a487ad13e60b34b258a04a02b59844ed89df0716134cb3681c7038606e462091df05364532620c4bf098e150c2a2823b2ba9223e25f84c72cda071c0dc91ab2246150c11d937a89a7133c134888f1222) (q (ReplayFast.packedGroup 6 0x1184b12935508fe11cc4ca8a6511ee293c3178711020e19ec41a88370eea214c2559325023e17fc0af87f70cdd12ae17d830d0f75107618d83212962252220dc035002a09241a2834707ca0fac1bd89ef2c52107208bc0d1006a00541248461068a0d1c52e843114d2280423f847326aa29b447d8a5313321c4c0b081070cf60c7c070837d00b6230420d9582814f034408b80a71292105400a8249068e0efc255834520d627ea255c56f087e14741a28347117a0fa451583dd07b6053c38084ab10aa173cb3487112b72189c53286cd165912ae04d843f0f3e089c0cb82b1132a4b2c48e40a781a2045ca158a2b014e0fa445e40a7814e12fc2638169019a016c2a1443f8b4a169c515942b1291045e20a8035002a092408b83eb083b1c742188461068a0d1c462935508fe11cc45088c9112622e418f80e102c219ec08383e51166106e1ee83db012e167c40b4117945e045a20ac0d1006a005450c8431144227ac20a8619083614f450e83eb115e271c3be8a0c88370d14a0c8380882b09249aa898709020d1c1a48dc3135a092c4af40d193c6034420a847b006a278c06893ef144a28bc4578a1d13a61c442368a150cf6106c244846111d2057408394510839106e04e809b139d105618d8321296224f201ad4bd00690e4e1a2834707130dec1abc5d7077d03469f784c7068a0d1c1df96e5267e0dea043c899144e598402d83e7116d00d680d8035148e0d5cb12808708e62842043c389090100d680a8015006a406c043862702ce292c17d824912c6227451d80d104e653243ea88ef0eea59ca068ca3b1496551c9aa82b51319021e4b1824926aa26341258311136500d601a8a47142211e41c49624806b23bc00a8461165a189c01a901b149500d61248963006a4d544c64035861a0d1c1a4824b056a26ccad48dc30faa28ec3ba8c1e802b52f406888ef01a20054474847f120500560688015006a021c47b838f086223fa043d075004a1eb4032846111ee23a4218847311fe0d344798b2d0fb61f9433d862724e61d840b38087285e0f9c933438f965a189c18588d481a31054068838f002a0e4c267847908f611b4512840d1eca257c3138607261e407c1648268882b0e4c20a847912bd105618483cfa5ee189a1c9c0d1071e005421883450692286423f8a65072610344b586072412104c8fc439388620c3c4b5438f81a252f41ab962314220e263228345068e0dec1df85931b0d0d5e23c8a10822f12fc26392c881a3045c068801508f211ec5838627165a288208bc0d1002a11e4510846d08f611e47b287ba81a352f42308347069210fc0688a3f147605846e1847513663c9452540d1887e00541a283490dca034483a811706ae104c81b8281081a41f21abd0390502103483f41178692045c2098c192071045e1a28c19206d0346068811706ae30641a283470692438c20990ec86af0d1c1a48357082643b4140840d24550d5e1a2834721c60a042069220822f045c206841300ca133c1a28025069a1f6c3f287e124e61e3441d8393095612cc1ab901f21d6329c3a88309239a09a4164862686af4c24187860a822f0d141a4840d022e489436e90e4822f019408b81610692106c1ab830f004a30641a690f70fb64c24939838886af01942448349004a0d343ed87e124e620ec1c9838f095612cc25a8357079e182c39c8f6f0e9503461a283490f5a0194012834d0fb61f84939880510760e4c1c784ab096615542ab80d1079247ca068c16109121184209841507fa3c5c068811f0ede103441891f90e26182a372ca4f08e6286221fd4bd002a11841a28347020e10fc4468a61147e28aca15894906422cb4313815f1282578452e871f06661b9404b83dc92830c34532847f1431223621f94bd111a289c44cc345068e2264b1488b691330facaf08a42911b0054a5e8107087e25ec4468899128227bc4a688b3145f016cb30494d87d608ec5174899a856271c44c83eb2bc22532446cdf71c6a0c244464e3588c20d141a38e35012e0f744f7906b116541d61a2834920ea104c83b4e358e420c6c0b0810706661b96243834506921f543e6813b0dca105c8f94df782c2118404d89bf1bee28dc1f595e114d937de23f83eb143a57845064a71a9c25c024dfc31b28a229624bdc161068a0d1ca58862712f62cb44a88a33138e05ac19089bf013629c471a834294e30acc1649487133925ee3138b2d148d10fea5e801508c225ec23f8a71087e37dc313506b80b60df26fbc3e507ce26fc1228b2d14d126fe59688c4887f0d1421f8a4707ca290c45389f2887f1c8418d8161020e121c1a28349160e1eb41e491f3082e10fc4df4b07861a0c244bb4a71820e298453287bb02be0c346fb4a598faa3a8a40bc48702761dec41a881711c126fe3d6834506920f241e583cd23e604ec20a883492f71df450c47bb965a189a3d6c345068e0d248f8841323f51df61a289eb07ce0df402d88ae802b52f400a45e78c6e19b200ac7ad002a23bc21888f7006b11e447440158bce10343d68015098e1eec19594b112f606d419b84cf04d20d141a489bf0c9e447482e918d231e42c401a85050efa104cac549bf899e09a48cc901f057226324bdc4cf274a0b2419594b126f64d9a3ddc2fb08c2189c161871b02be0cc43e887d50f661dd45838c1f12f610c4840889d14b1) (ReplayFast.packedGroup 6 0x109600a83a70b661cac05681490bba16342c0820b03f20ebc24e86f92e520bdc212449d8b661cac2ee858103f2082c16681550292124c385849d0d1e09a4178449d8e161a5cb98866888e30c1c63343a7802a0e9ca13441582c2057c0ae8ad8874f10540a483a708ae1094344847508b9115e0c181810d2a0be2212c2cf059a02a4212889111be236c469890111ae5c1c476442581520b3c21f84c9016202b420e8424887f057c0ae88a4884b0b3c1668424883b16cc39580b107b60dd42c9972e882b00542d9872b059a02c416780a9015a05540a78493072a0e841ea96e52e2a105497e870b0bba18cc318858d0b22082c0fc84d510c6107450b8161084b257471d8a0f1356288ca618984883711a43574415802a053c1ea97152dca0e841ca85b30e5602cc16680b1035a0b3c15980a90df21a343448695063210542ee851b0ade1634348841d083617fc334441d912223d446f88db11a6240446b8f7b11d9106e50b89c902c23ecc5114415802a175cb9c963b1bd90fd600a9426872713b42ce438f8df61b4a1a4c31b020e33ca1a3c637055d0d16389849c848b1a2c18a935e83ff11fc20741178e3253d2068c3372d0d021e234935880330c1c9b9401583fe52f400a834901a20064b8888f7081e045c2ff896b14ca0c3c0438a5d068a555452782450eea21ec6dd83f4848b041c60f811f0c4e057412288bc868b034400a80192e22045c53288f712d60c3c1a4840f0bfe133c1a38dc3137209ac9aa89950496528c3e187b329e60adc48e408781a2005400c9711022e29944b5841d11ee021c24484cf068e0d2421f8711068a370c22b89b904d619d49aa89950c5e593a1a2c0d1002a0064b88811714ca1c4421f88f712d60c3c1a4840f0bfe107404384892aaa293c083867b264a21ec43a87cb11c220c200cc0d1068a00644b54345810e0e3c31280d1002a0d2420780190bfe23dcb12891d0726189c26784bf0c3e05ac06880152c4a0d141a3837d01f24d1498a820927bd0e4e16283450e36057c184962d0fa221a473a8654871f034400c8a6081a3021c00a84cf097e131c1a4849508620344b1288ff081e023c30f94f714aa0e3c17d83090c4e05ac3948343048203e49679662871f59cc3b887cf071e26441608924871f1dcc3dc862702d652c44a884cf124a4dec1c7899d01ca0b2415495b726890e3e15b95fc81a3005426784bf068e0d24068840f022e4be446685ff11aa240c1c783932962189c468937b059e388c46c8269056e066489a911d225e44c462b908c87270d1c1a481672b9a0b043e895470f6623cc1428dc3049223749aa824b11b10e3e17d838e81a3034417d84ab165a189c184811712ed034600a834901a2045c20785ff052e282406880150692103c2ff8297022e0d141c988a714d90e4e1f583e51192271c51b429788ca058438995c8822f0054a2340d1822e034439087130e3a189c30c824114d9045e00a960881a318640438015068e0d2408b8dc3284a115c068956101fe19d4234935512ee270c4d0824b01c218bc49482dd056e0a5c3e1411793ee0d141bd837d0a7a016c52983eb117103462ff83470692370ca1284572ac203fc33a935527161dbc3ba87bf10f61ab44bb89c328f22682043c015068e0d24477840f0bfe258c00c8a3f02c2021c30c8a4b08d21c4c18795c91476370c4d995611e4a4d54125898c810f006451f9625068a0df4a22805b2bc2034200cc349002a103c26784bf1409005600a8117297a021cb128393079e189c20a896b11ee0c2447b80810032579423f847314ca3b945274415822e52f40439625002a1054040832b02ce1c8420d83350faa1dd44f5847311ca58549e089f6883724444ad4393810e0e4c50083eb11560d141a383e52c5227ba20ac3cf0c4d0e4e08b808713f50e26206866c810f045c00a8389010e2974a228081068a0d1c48e8a2f117a23dc0ae837d00960fa4515942b07ba25249bd80971c46030c4ca96bf0ec5021e1c494bd010e0054218839314d225bc4908a1d0102118423f847314da23ec5298713079e041c31382c128bd0e4e1c4834507260dec1be805b1b0e10541f58892882b00541e78627010211fc2398b0707d6232477288b8879f08245964393802a0064517809487130d144538a2f297a021c1c483cf29620e4c08b94bd010e12242308a19083a29844a4862501365784515847f08e616b453288f7149e1c3c33d815d28a220d21e7c117297a021c2308163079e2864af08a2b08fe11cc04e8a6511ee26fc52743cfa97a021c1c9c4312bc20f9c5194389822e52f404388bd0862231208bc01508f2045a11ec30d1dc9045e00c8095145e27aa043c015010e024c5084087810e189c08b8a3f116e0fac4b34117879e021e08b8a3f010e27ca08bc9632dca00540408461148e1c6c161811708e223bcb268a3a822f291c00a808108c2292c477830b0c0e0b0c38d83470692057ca2f842501fe041c33a845f1475034645b83e7144d029e21c803590220d3200ac9db068a0d1c20a80a7071200d408b841508fe282423989f70cf6239408380d10822589425581610e2600541249355130603840538461068e0efcaf0856f13de0f9c35788ab10f608f4a768938822f03444fd80a707261052053c41501a200d400a8345022e029c20d837b083a10fc24484110492))) (q (ReplayFast.packedGroup 6 0x6042ce88ddac76085a46cca6311b225a418788f491b3246c0bf824114b623445968a5f1a72149c8a248d5965a1502468c91b0db2060c0bf81992572264a467c16b2689233615d9367132523264be8f4713a12316b6a96da918306f484a48bfa6ce2422068c17d02fe03447e348bd830605fc9b348b981ce5c523d6c6190cdd0a3e1059686851b0b64146828f26751b6636c823b0f5922de395972e91671c54a5c942d136e115c52644598e4a1162457c8f505fe26da454c8a511460bfc44847ad91521eb436c877d115e22ae4558a2907d222ea457c7ad0db21df445f8a2d07ce296a455c3eb07ca22c2454c2390db1229e89c91eb0376433a450d1330376477a44ec1632cdd1eb644e818102fe1b643798235028250043d6489da7a21eb244cc17d02fe225eadd969d1f49224e0be817f111b411c81981b91f551fde0a782348f5b1b6411c88ad0db205fc0c087ad143616d411a8141094d1eb636c877d07d2282a3bec0b30b7e3282375c1bb20f11b66375894727de1b623a5c46f093d1bae3a588cf0db21fdc499817d03021c84375895310ca1c942c88931042e0204b3b846108ca1b5434489448dd71fdc49987210e96233c0af818303020c3423486eb1262115c17989450cea3b94a1780810ade37b2375c74b0fee24cc467815f0dd60204b3b474b8fee24cc467815f0db20bec49d85930efa254c4328725126224ac3a5832d0fa21f543d988690eea22344a3847f0e96060c0bf9673128a1a243d686ce911b1df44a9945712751df634c8953119e1fdc4958319111a115c4a246eb8db21fdc4998ded0ade16444a983010cfa50ba36cc6d9119d1b9690b90db04f2467236cc6e510ca24c408287f71266057c4a5871f12560c243a583310faa1dd46a189470db204841f580810dd6225a36cc6e51a86251c23084651276251436c86e50d12166c367877d129521960c18181062a4db23ddc20b0d9d1b964a587f71266254c467815f125621943ea8775111a251422b89310f761b944a3488d8fee24cc0af88650faa1dd4186810708ce047a40bc467183d1b963fb893326ea119c49d8945255624fc1f486e5112d1d2e3fb881712651b664a586d90e9521f643e87d71d451d2e4a985ff0fee24cc2688183098205fc495861f06161d2c4a3872d119e057c43287cd0f9e1efc4298867128a115c2368931094a528c125813f1eee24ba433c4671b751d2e2ff874b119d21963fb89330616060c0bf886705660ad49b3892e8e971fdc499816712a624ac38f846907d6225c49d874b1262115c4a29547102f0b04482474b8fee24cc4a9892b06160b4c082867d0e961ba236cc5ff0fee24cc4a5871f102e233c0af86d9062a1b2c3608931125612944a38937120a0b046db87d110d218644a7852707ca546c32a893f1286188465246d982fa060444686d910c922363fb824690cb085c2cd893a902f252c40b894702d20fac44b48178fee05bc123480d81f25a1a3fbc23f0482225c4a583eb25ee251a3e1d14921c206e480944578226115a3ddc30d08d2058400c8f07271624c44a280ff08ad1eb62ff861929e6253c49792bf1e8e250a3bec6890de60f9449f8763872a4eda3a5c931119e1d2c4a98ea30faa1dd49ba474b810250844a3824312961bae1f2893f27c624da372c16f27d11b66049823912751a362dc82348c4f102c7ce45f78e5a3e7cb88455795362a4c2188a968aab178c36c860c8a0b005430c86f92e3e50da267c1c1038e4252263c073012912fe6ac8b6308ce353225ad2c1111512ae2808ee8893b18cc28d43d58e2a550c19740d3829e034c7ce971507aa12742048eca893b053c069971506d6124c2d9872b02aa3e742f98e5b0c6a02a4056809513d20054395849302aa16cc38582cf093a14dc97c83a72e72389418c855d0ad2085a24ec015281e1772221c30b16ed10960fa82f8874f005434786932e71034e00a96e5074e16cc39580b1059e0acc05480ad02aa124c069841d0cbe4bf4332853d0a62389433988790cea0dd41ed8387075e163c23f86d705f6238c4d384252ce227e2212c43f020a047c3b78771102a1f3ca08832d13a910762c885dc81a716cc39584252ab6005421296e5074e16cc2e180b3059a02c40d682cf015205540a480970c8a124c97e86650a7a14c429b841d06ea0e5c97c849d05a61a3cb9c935703065c0c9bf82f105f6164c10484ab098e034c2218feb1fe617a480e44438966281c3018505210e410425a905481a75c0c0c18173097e110c50384cf01a61a84282905b20aa154c25a40d3830605cc06990630a0b02fc45440d3803e09e49149235210e034c8c444cf8a0a133c85e45058d42410499590ae899f40fc85690e921ea0074069c06301a62032221c18302e61bac26784431f6e3efc7e48fcb1f6a14142a986a109c22022267c1831fe23fcc350849714c5110e01182791fba40b47f29017203a154c27280630a0a034c22144c791a625a42328964897f060c25f8faf1f8640947f6802304f2219225fc4cf097e453c84184c721f9133e88990a920b2131e0dc80bf112912fe2a9932b2076413425ac1b901b512ae25588a9138a238c50389f113ea05744df44ab93f24d644e2449d872e1a5c2fb85d7063202cca7d8217076a103a212c3a70b6602c405681550926109497e853d0a620dd41ed8567075d) (q (ReplayFast.packedGroup 6 0x1b6405087110b4e0c841e8815b2801108636c85a70b9e0fa429388a5276627821e8c48b0ff6531c3ab842107a10b7e23381050cfa15bc36c871502be3a8c3ea87cd0f9e1f4c3df885310b2528ca1886ab11c2066410e821b0bca0b7c9558a5091c305f40bf81a1211d17963ff87150db2060c0bf8199043a086c16f8997145a3d1c24594ed07a2290421094c685bf1b6438a83210432060c0bf85cf009a149ca638757048e188406b93b30562266a019c6d9121a242c48f871502be3a8c33e81050b4e0b7c09c87d50f9a1f3c0ea84670ffe1e7c3df885312262464a5192ab11b224542b7848b014253b41e893ab2cce1aaca63803309b61792406d3ef01a25614230880d0cfa238409c890c91c3118406886d902fa13040bf8181105611bc46c856f1d4a241489f90d522ee27744ea821d0376215e388885691b31b6410c817d0302544410b482b82fa13040bf84c903022384673821701925a1c40cd5d30a81203623080d12b0a268c4dd93cb0faa1f2c94989b508de26aa2cec731276a04e675187cf10a61c54082817d0302496c47f8cf081ab034404495851382035408280d113ca1b6410c817d030204e42ce8a630e4233c40408217101a091c9f18a06901b164c511459d820a035409c86a90486041406889e502fa1304266818114d61c7c9e58cf10faa02043e582170b3a4aacb3a8a568d531b64068821905e34fbc1234139924e28d42538a630272231c1f48a6b27f6288a09cc6d901a2279451a84a714c616b40af817d0302090c535871f19e20204ae9821714de15bc16396c281ab118406a899f0272298c2328a5714460bc451a84a787ce0f94463824314d50bc61ca849723f904e60c1817f094204fc15886f1093d035606889e502be249c36c817f03320aec89f832d0f9a1e7c9d58a3501aa04e452b846502da298a06ac0d514ae04e61ca8a2281ab118423284a114c5022606881830302115c17982f111b219d437780ff027a1aa44f28927133e295c48082bb02be022406a882b0891035640e87d7273659bc53184a714d5022636c86a9124e23644cf819901a227940c1818105e2240422b8a57027a0bcc37782d302fa0e1c0448217101a0c2441580d50272206493888492b0d04e606a82d302722492415c46108ca1294531480d82fa05fc0c0910f211e451c09cd31d09ca49c409c408985a61aa449388d9133e06041c386d9033203440be817f041a2034887908f20924c749948088901b1aa406889e512020c244ba40898046022451146a981a2203435488df0616234a40cc17d02fe0604844931d21211aa636c80d10306060440688e911b223ec0cc82f30cea115c169817d02fe0c3418789d508ce248448e8217103224a43549089212240bc98e89c90f3a1d7c01280888d530c3c354891112551aa6186830f0db2008c4e48593011227743af85a70e221e2c6f9882b0d5124ae0bf818120864c7482540898db208640bf81810b26091c05b87e9011201948884929802a134426084cd0992369240cc181061a05f422b89d508ce0c3c36c88e911b223ec0cc82d302fe445484b904f00c6008c49487830f1649c43af9069265e4a4c2d488190f4621cc044492982fa05fc73e9096923b083406ac45705a605f40bf8181213644648aa80d5123a452a490c45701a20c344ea8467061e06040be856f042e2494490843f01262722492c17d02fe060460c9088924305f406881810ade085c22b82d302fe248484b84e301aa424498e89c910ee49c4b2f884913be229206ac01509a2130426684c901a9248600a855302fa06042b782170102115c16984d103061304266817f0992139449091251cfa1e0c938931d224203561da80d49243115c06889d50306060417880ff05e619d4169825b088e047640e87770239096e2f4950904b523ee4be830d11ad23a6486830d1195203606886d911d220340cc892091d3060c0c082f30cea236422b817d12fa263c47d88d6901b05fc0be908f0306447c46c80d1124223a415b8279225a45241688665101924860c1818105e619d422b817d121a246446588fb82be119c77288ff285d23a606882d308ae060c0c082f305e205fc887813d01fe1bbc36c88e911be23c438a82bb065e1f543e687cb0f3e4eac47d887727d523ee2308463094a23d2474c17f02fa423c0c0910f03060bcc33a82d301a223a48a388fb228624144e483b3227e247698e8911a60639f2482c15f285d23ee0c1818105e204f417986ef08ae23ea474c18303020bc409e82f30dde115c47488fb88c211a423384a5149923a60be80d108ae060c0c082f10ade085c04080ff11d2275438a971291d305f4068818303020bcc178856f042e02040a486fb0db23b94472876f0f3e20549d59293139a0e1c3c948e58102048a068c23f01a123660c1817f03020bcc17886f92b65235609f834281a323a446c824101a2231c1f58a6a81a3241447d824111ca130426488d501a225b418788f891cb241447d88e911b20fac48888e501a1244612084c10992235242bc8572901241612088e911b2240e44a83eb123d23fe2b78081042d23ee12088e911b22cb426084d10c3e060c0be88fb11ef23dc44d48fb81f2491247bc3eb12d923ce0c1817f257123be0be817f0302443c0dc90a091d31cd412093d111c1239644d830f112123860be84c1099a) (ReplayFast.packedGroup 6 0x45fc01182df84f23a72143c139006505be0c080330d32170c2c8917d0aee213c3f1818102fa381485040c383060604019936d136e060c0c0803326da05bc4d186d90432091c0c1818100664db448586d91146026c46d816102fa1c942c8821701020f9c4d785b3050e08840cc897905be1f543b480c311de106e184895685bf060c0bf939b1cf20acc62089bc850f242c3cf87cd1cf2269cb9789bc82df060c0c0803326da090c4d581398b36236209bc6750cf619f4b01408985fa022206ad3c52e0222ea068c99f01a221f446b40d191ae25e44338457131d022615a8f32806700cc04480d10db205cc06a8287026e2434493890b0b9e1c5412188d90cfa247c2b785a711963a8c0af81390f9a1f3cb33804d0f7e531c42984fd0d56136c2f2413988ce04e209bc28701aa00cc04480d105be561425382430db205cc46c856f0836268c4ee867d020a169c388816f0876119c2109481026e1494290852710f621d42ac89e10f961efcae98447294627642f483e5096e1fd4a78416f93aa05bc4ec846902c259720b7c16f08de128220dc8d90ade106c2ce816f0c0a26ec9f481388c0b3a8c3e788530f9a1efc0af87150db205cc2d396670a4a148429386050272119c2f24605aba626f22f2c67d294650c435585e30ab250fca67459d9d461f3c42987cd0f7e057c38a86d902e626dc52d88b30cfa528ca1885a72cce119c35585e30ab2533c2928521287d106e75187cf10a61c540c0841b08d219ec33e89bb136a0f9443b847322f1129e068808905be561414380d50db205f40bf89e502be090c46c8a6b0ade169cb33851d2d0e016c50342df92020224068958501aa0a1c04482de88431b644ee89d50b4e215a16fc0d1048623642b786d902fa05fc46f88db11f21abc33e85a711ea059c16f942e850f035401983870112034436c821902fa05fc0c082470b26561410b8081050e108446f890111221c5404d816306661f5441487690186012c47196870a7a4fbc47e88f50bca5b4c1f3843111d638ac476442181121b6410c80d1048e0354143817d0302164c10b80812b0a170c019843f0842270446381050136129c2ce80c311de191ca6792610aed16763b287710235129e36c8421118e026c04480d113ca10fc10c824701aa05f40c08593042e0204ac284a701861d943b387710fa64f041998a630e1a4f42253c08908421b6410c80d1048e035414395850b26170c01988ef0c8e15dc42493ef24e6298c25394f08843034421f80890db2086412380d5050e05f40c08593042e0204ac28033070e05fc2ce89a3114a19f4082842100961814b4389c50a7a4fbc4f089d91ed20f9c21889cd1c562742210c6d9114a026c4d18105087e05f410c8181048e164c10b808101861d943b88853168210842308c548c0b170c0be817f009623bc3239687299e27142ed853d24e64e1c4f0884913b21c3c94884690c0a1ba22cec0d1087e022436c8219048e0354143817d0302164c10b80812b0a00cc7518ee50faa1da42ce88a30136030c477855900d2533c93181dc8b3b3a8c3ea877501a210fc082811a850f0344ac2890d124e242c46581390b3a11a448d40d581aa03444e440d58112035448980d12b0a20ac0689585144626ac50b88e708d204e206aca23048605f40c088dd0112090c489856f0bae0352080c6eb206903560be817f135619dc456867d02c64fbca178287142d00ce044803301aa040435486af8486232c9f9882a8cf3090c26084c910310356044810101a919de51183011355173e493830112150406068958481ab00cc06888df00662404019871502021f3c42980d50bca173a323c17d02fe51ca2f2c46111ea118c47888e7012622441f383eb11d63c8447c45cf80661c5408087cf10a6035446586d902fa05fc0c082170ade23d40b388e70b2623e42d382dfacce1474143c4972d7504060c1817f065e4f1415988cd1235035638a80330112034406a86af0d5a23d40be81810ade085c38a848502ce4d649e287d50f9a1da4080809311cd040646580810db208640be817f1122091cb1d809b018604041da913f03724352080c6d90642004c0be817f0302450c86d9179043a086c0dc81bb1062403406192130c8e017429e88c281ab19f446d40338112034436c81732b0a035401982df0262041408181011346242c4db8ea308d21f443ea87cd0f661dd43cf85cf0dc219e433b8227044a06640ce819b03ba25e43ce879b117a1d1c25b82b312ae061c30482868b9f05f40c089050ade239410b42df81a20224ac280d5006605fc16f87d510f63a8c4d189d90cfa1c4c0b084690d5a2564b19860712fa388c4f042df81a20224ac280d500661dd416f87bf0f9a21d4751842182fa06044d189d90cfa1c4ca4b88ff08350b7e3ba80d10112561406a803305be10844ec42df8eea0b7c4db842188d24e2a16fcea30f9e214ca51867d02be1c543ba817d03020b7c355856f07a3085c040811a85bf04e4234817f12d2092c30389931c46297a019c0d501a20224ac286d927de2034019882b11b215bc1e8846705be26d44d189bb2556057c2d39667135e0fa429388a3276626f21e8c6d9043205f4260817f0992450c86d81bb2426091c9d9854085bf04142b786d9030605fc23382df13ba275438892ab139a028421088550f3e0f4496588c887a3)))) (q (q (ReplayFast.packedGroup 6 0x275a148c0b106d90a362758db881c7038c9a042878c625c5a12ac4732bd5087e2db83a4843b005410c86d926f9086e0bd874283ab119cae441d388e633120cfc31f290d04e60e1969282530bf45ac40c3816258e2054c0a90f25027e31a96ee80671b6410c8033013e030c123409f825200ce01993b1013d04a6019809f0e4e05f40c08591042e4ffcb1d40c3806650e404fc183030200cc9b6809f043604a411f809f03060604019936d01860fac45188910606226a061c0c3013e060c0c0803326da26ec10e88f88253030c143809f03060604019936d02fa04a410b859b11ce0bfc4d5412983060604019936d013e22bc061812905fe26ec09c83eb115104e60c1818100664db404989aa8253060c0c0803326da027c45780c3027223e2061c129013e030c0c1818100664db436c817d048216441218217115258ec0e988af033e236c46582d503320aec41087d10f9a1ee43cf82950dce21ca0cfc6d905fe242c0cc82bb10421f443ea87cd0f721f2c3cf949907ce21cc4d889a7135e21dc3708e2b02de067a0e9c17d030200cc2c882410b8604a404f80c303064db434c86d902fe237c4d1890d05aa0c0c0cc91292116074c2bb4129813e060c0c0803326da04a410f81d50482237c4d1830312b1087e04f8183030200cc9b6821b936e129c47a41d58252027c0c1818100664db40ea821b13760876181896c843704a4143823f11e60fac44f41d591be23cc46b413987d6239c04988a882530604019809f03064db409488db05fa234a094c1810066027c0c1936d05fe106a04fc183030200cc9b6817d0252111c04f897911ae07544be872102721c942c88217010259dc23084650daa1a244c74139806604e44c241d5847e090444f80d587d6265a04fc44709fa060c0c0803326da027c46d80d503aa268c11f8241084107560c1818100664db436c81d50332242a0eac183030200cc9b686d9278a086c3ea89ab02621dd41e840d583060604019936d11b6111c06186d902fa05fc36d85a70b5a08744dd89af0482164412189a3042e0354040963b0faa1dd443b93c1227e067e1ca89b4813f030c36c818302fe07540cf911f04aa092c04f85a70b5625b40bf817d211e00cc34c81730b2216748a3409f830605fc0cf911f0496030c16c82d70db2075422384fd090a0c8404f821f044e094c25b824112b1094e3d287a302760a44376421f80661b6404d821f0b36272411f88ac843f05fc0be908f00661a648a384e50af2074e428878d1cf9027e0c1817f033e447c129825501860b6436c81d303aa111c24283210e424f1410d87cd0136027c418862d043e451c0bf817d211e1394019869902e6202210fc17f02fa423c0b9820d2092008caa9421ba78a4b8c113419f81861b640ea844709fa121401986990642060c0be8173043a067c10d90b30a4a0a3439093c50f9a173c10f82db0b3620c48d086290b39173e9e287cd0f7e1b640cf819900660b7433f85cf0b36244a2e7c18302fa42cc019869902e646842cec4e51011149636c8199047e0904481428d8db20664486421b8db2066410d821d090a0c8416b824b051a1c8425b8241121913f60b3816502c2237c11f8890896f1c744b644478252264c36c8183030200cc9b689b702fe246c0cc911f049625a2094c12911e6276447a8a17030605fc7a38a3d0912057c0c0803326da26dc08286d902fa166c10b8081012622ec04d84470faa5c04196871b0566310452f444780661b64190818302fe1dd409d812101ae12da094c183030200cc9b6817d025203fc10f859b042e024c22388db112204341f388f1192623aa223c0ff03060604019936d020a041c45189b507ce324c4d7421f83060604019936d13560414473412991e61b6427e809b02522294121828682531b6427e809b11e604a44488243088d04a627e93c50faa1dd43e68721025212141e8817f01861b6410d8183223e087c0c0803326da0c844d582d910621884b7443d182fa00cc0c0859b07a113f64798183030200cc9b6817d09fa236c4d187211356166c10b80810b9e33c227ec48511e6060c0bf80330db20c8410c817d030213f42ce82470b22085c040963b0b9e14942f281610eae035c158847f289917960c1817f1e8e237c47693590862388c47e45258ede1f349b885248b9f00cc0c1817f08c25134b74459d890a23cc0c1817f00661b64190817d048616742cd89c902ce4f143ea813b01ae0ac431b8d392d0e016c4f4459d848605f4260817f0992060410b80c92d0e388c2a04525a78a237a27ec03309fa090c09c891289fb243439096a51196121401986d9064208640c1817d02fe060412393c50b221f5410b813b0102035cb3b84b785621184a26446f9206246a0b7c46510b5030e0618241018605bc48d891f047e0fac44a416f8186060c0c0803326da05bc4db88f508de129e181896888df05fc0c088d1221d05be0618183030200cc9b6823f02de10864dd83eb114505be36c818302fe060459688f31a7223dc0b781990496442a0b7c181133605bc4cb852722f505be46b830312a9030e061842102de0a1e14389c882df237c4ac830302dd1086061842105fa0bfc4694447850e239a210c18102fa42840c1915f02fe443c36c8219098213240b78247050e244c47781b703763f848b2917b0192150496790570c8a) (q (ReplayFast.packedGroup 6 0xacc0c98033066e278415f899b030605fc07282b10de21c040e542bf80660becaa6832d14ce058c12188c2839700cc06083370566082410580d50db208643e887cd0f2e1e7c0e593ab0a3a28c450193e329d5064e01980c1066e0b440c9803301820cdc36c8219048e05fc0c1820b01ca0ac437887010bba05fc0c180c100660cdc07282b10c421b6410c82471e8e0acc17d851d27de094445288b51176059cb2a4251818200cc19b86d90432091c9f7817f030603941588f470566082425b87010de218844e8859d13b1064e0bf80330412082c06a817d016e090c69c81930336149444c902904371394011855309a2060c260817f28961fa434c87610ebe187c428878b299a4e64893827922b1066e07c80c08327090c69c803301820cdc159820901aa0bec36c817d02fe426429389ff13ba1c6c19787cd0f3e4eac9f18a2c818303040be80d502fe064c846821b033622f44aa419b818205f406a817f0326423410d82c5117a266a0c9c0c10066082410580d5030605fc0c0819305ae066c10dc2b7057e023a0c9c0c10066082410580d5030605fc0c080b7048634e410d81c520a2449c88b9157004609c42728193165e1fa210dc0b702fe411c89c821b04a10b5e45e80c101aa00cc2688183098205fc4cd82d704820c5c4cb8d3912aa187c293912704f20b148f642d78db2227c060899b0066035417d821909a2060c260817f12fa091c1638163065a1c6c88e95170fa22554373859f10d209e489d86550c3e1474129c725083903060c1817f1882030412985cf05ae0bc22e7c23f0b9d0bc644f82f10b9f25f4160895485e31b6404d817d02fe060c06a908b1c820c8401982410622265c4aa897911ae169c139810502ba21cc84e87a5081604ec7ce9093212a105c4c542d781aa00cc0c1817f12aa09fc138912b130a10349df4253818205fc0c18c4112aa03540bf81831882030488e817d211a09e489d8619081a235c4cf91352e2211a44c9421b8ec21f9499040c18066082410580d5030605f40bf81810182086c846911d221a411c89c80230fd205ce3ac875f24e21e2c0b9425182fa05fc846802303021fa4886421b818200cc10482b70576226c121823f13ba5b944ec83e5138a4f8c4e640c184360adc0198209041603540be817f018240bc82980272a0639f2060c04d056e1b6404d803304160354190818302fa05fc0c080c1004a0bc427182512112422c2a99297256a1f6c3ef9271255a3a1c948867d05ae169c388825325950946271802504a10bc60be817f213613ac73e878b0fc64a5a10dc0330412082c06a818302fa05fc0c0908d0337447488690472272008c272834f0fb61f94938878d02e73a1c125939881ab00cc36c821901aa0cdc0cd82f1033605cc0bf818301ca0ac437893c6833700cc06a833704361794121817f030605cc7a385cf1c4634e40cd89c48bcb00cc06a8337043627640bf818302e63d1c4e882b30db2086412388a501ca388c15886210de21c042cec9e108621c640b280330416177428e865910da272441494132da5086e0b9803301aa0cdc159820b0b9e0bec36c82190436091c25b88bb278a1c843e8886902fe060c7a388b501ca388c15888c30c421bc438084312c02177225bc033066e1b6410c824702fe060c7a382b304160bec0b1832d0fa21f5443488290eea12dc0728e230562188437886f90e0217742ce84970bca287c2188a0e8bcb060c01982fb030217941e2847f06320be407f811e8b3b147439080330cb24ddca098a1e8af316cc45b44b780660bec1598163065a1f543ba87d110d225a40bf818301ca388c1588a5f0c421bc437c87010e36177428e86550bfe181c53188650d9e23d44db846126e9086e0b9817f0306039415887010486388c69c8f470b9e004c264819b06ea200c4f696c513f1066e00984c900b64f8c1bb838282e700cc06a83370b9e1b640cc82d102e6090cb7284b727c626020b9c03301aa0cdc36c819905a2082c10c8247130a1cac9e8859d0b6622dc4c040d58db2066445e89550c0a227c06a82c112fa09044cb898527ae0fac4c940d5917a1b640cc8605113e2554019820b0b9e066c0c1817d02e6060406a88d70436433c84f90b12066018c042930725521f6c12787388437057436c819b00660bec0c1817d02fe06040c3841b0376020c8b8919523d609e42a991ed0816103495a92a923b25b3c34f81d50435035606a93ef0db208640198247067a4e1a06ac6d90332227c4c9857912fa090406a45798db206644c086d90332086419582470a7a266c4c9803305f64f143ea87750fa221a43cb85c30e42147444f820b0b9e05f40c0859d130a18a44498623017e15e484f46298baa00cc17d837907b60e544c7967311ad188e2e786d9033a060c0be817302fe3f6c4498553017e3f9c0e7818904f215d432a88490c461dfa302c6d9033222f42e784c10992090c302867925924f8c25b460582fa05fc7e3805b1301173e10480328b57138c978459d9326227c1f389888af305fc0c08fdf036e3f32292c17f030205f427ed67b1fc63eda25bc99313120f944cb44a7837e42aa242c0250699111e02a8e71037e3932210d10d037645c220dd047037641ba1e8c161111d0e9618688668717138c3f8436d86560e2a16dc49119d10b663449656827304e47ec4295804e) (ReplayFast.packedGroup 6 0x4d6c220468383ea08d2308c1971c1607046e245ada5aa21fa2d2c16708621894308457f9dbe104c76d44839c7a09e4707441d891e120c3fd86fd083a1bd423086d50b221f4c3b4441d883a118437e86f50f761fea20ec2fb0906123424787fb062e20647a0848302ce1fc42bf87fb0ed21c1c37a848f0862189416195950a3a10743e9448388c212342418ce10ff61bf437a814d062a527c0fc86d48907123463f84931aca169457b8851092212346b68c7f0b4a2bdc42c8d7b0c4a123c6b88683063a124c6b284830b5a215c1208d0905fa058c161871b1a7a0cc22d2c48d091e35c434184931aca12446b681530e06090c11c823f1af230e46848bef0b4a028417e871f058251b4aa68cc10f9a1e7c3df822728fe4a3a42cc48d0926359442c8851987208ec4284859891a124c6b28c7f0b5a215c1208d0917de0bf41609517032e06647118cc090af123424988559aca21461f48d788f7718643dd482b9ee209e476f48199a0e2d42406cf231cd20a047c4480b88163d4421e8f62901339a47718f6318ae3d423fdc48d091e1fd63f98d7d1ae2119c5b847f38fe62ddc2318b6e8fe711942348d768fe312342478f988fa70f945b984651ae51da6246848f0926358c6b2846516d51d9e60786071819162e26d84df1d0115fe94f8edc89a311fc30c9360888f54fc223446f8e5e235458244578afe162c06a43a5a8ea51da16ec4ef0cca49fa06bc017120e11bc06b82b3002e09043b482b50ecd0a4e819907304f2417206bc01708de170c2688293078e00cc17d82410ed2082c44a88cb02c60cb43ea87cd0f9e1f2c3df885301ae242c22b88651232249c11e83a527da119ca16860924ce498495b40d782c61b6404d8017119600cc190818302fe0b4c08283190e4a0b744848f47122e122409d80d705624d8423f891285bb041401982fb049651ec16e86750d9e11fc16c8a128f6f1a24ace47a58c6a19b23cec163020e29c23b3c18302fe22fa376c4670dd91346268846f802e1b6410c824725ee11ba268c4d1002e0a4c019872b1e4e14f448744d1802e00cc26884c10c3e1b2c48993bf0065122e0a0927485271e74149848b145a0f9c52d85ef1435122e3ce848b07ce1d9a245d3ef0f490a4e455848b116222b41499457118d0a4e36c85a70e224f5c0c1818127a2500444886ef027a0a4c17c88a289171b642d3804d07d2282ca2b8a350e22122c9eb89cc891700cc17d97010f9a515c51a848b2c0a28c2245c18302fe06049e894010de21bbc09e813f05620be44c495c5135d10fe1ff84288527041436c80a1091600cc17d818302fe10fc45283330faa1f34a76879f298e035c113862105260ac444f47a5802e246a3cec01711291dc600b89128ed3005c4864767802e24523b2c0452ab11d7e29d853501a9100e201840e8eb309ac9224747834e50d23a1c47f0dad0b5e9e182d68ddb041c9d181272b511bae1f495a48dcf08eca7d46e38992143c286804900351b6e29b83a70c5a0452174c2e906311abe405884e8d5719ec231883110460d12354c7010de619aa34fc5112e191846161958f2991005600a86108d2300547c8467f802a591a33cc0150fe519de00a974a8c8f0054441462d802a1a42314c0150dc5044600a81108c4f0054b8f4623802a5bb2302c0152e5117de00a941a8bcb0054b7945cf802a5ce22cec015281d162600a967880ff005403f4549802a51aa292c01529b5135600a9574899b0054ab544b7802a52da178c0152949028e00a80a285bf005499942d7802a152215fc01528a90a5e00a8972851300544434251802a162210dc01526d1072e00a886a83370054980417d802a4b6a0b9c01524ad04de00a92548037005400d40d5802a1352068c48f1d4e39a472e8d851cc503061d9953c802f00cc06a820b04120304159833701a20a240b985ff05a21974332861902fa17fc01982fb0632115c00b89e513aa119c14b813713b252642fb8f9d13a104de09b803305f61edc42986ad0e265b944ec40178bfe00cc17d8017099a057c19687d10f9e1ee4429949903360e945248f9d080e4e741e18a228337189c51c417d80660bec18c88df11a6240422b88f12a8e19ec47a83d508c25c420b9c0d105120304019833705a2191406880c10066082410580d5030605f40bf818102e6066c82291292116442c01184e101f2448c7e780630aa6272c05383eb1ad5066e322817d02fe06042f1819b211240bc84d80f91f6a0074954824b2611066e0bf82df0046007c07c8fa682e7034406080330412082c06a818302fa05fc0c0909d225641548ad911b02e603e49828fdc83271f8c99040d18066030419b82b30416064c166819b039625f401982fb11ae057c19687d50eea03443918d4305b2264cb39898e81a3235c4be803305f6267c06883190d42115c60f898e8397064c30c8193018217fc0198337059a03464be803305f60c6416980d08337064c06082cd12aa00cc10580d5030605f40bf909b225209e48ad80f90cca40a20c9c1930436066c06a817f030600cc104904502fa40bc26884c1011e09e482a861f081a41346a181cb209d086e0c980d5006605fc0c1820b09a205f4260909b2252023c13c915b0c3e10348a78d4322aa072e24b8a5e8337064c4cd81cb01aa094405b8243033634e410d852484a3094446141cb8182))) (q (ReplayFast.packedGroup 6 0x1c0c24781832a96103c9cb92532ac217c472b82af05a6381413d850f0fb63c6406a927105c2152c75d850f25ae006c10c805f03bd15560d28895001211840a984910e06123c2aa8edb0306552c207939724a655842f88e57055e0b4c702850f0fb6035493892d72a5e152c10c8ebb1122077a2aac1a51e7a147c00481530e06092415687451cae4e5cb998f4b1d26193c273828b0aa91d16b5481b703863a4c9d48dde883b12442498892834b1d140d28eaf098a1c0c00486f5081619b420e846106be0eea3a2c1a51d5e132c41e841d08c20f140d28eaf098a1c0c00486f5081619b41af41ef84e609c474041a58a3e2254004846102a61c0c2478493081e06949cb81ef1cd23a6c0bf850f1c0a1f6c3f292730f1a1d143a680d5076217c40088ed08e9b05fc20e839f2cda070c6f487498076006a3a2ce6908c2103c4048f5110165584a678ec305c21d4479141ef8012147c230840f272e069444a81530e061d240bf850f0e8a0ab4ab085f105a603543c887eb004e38143ed87e524e61d543f78f4d03de1d346f341ef8a1e05fc01d9407003607bc1e494f11d7d1fbe70287db24e2152c28795671d7e59b40ec81c30432501c6f347eb8f22225442c8461081e147c0d28009272e1d240bf850f02a61c0c3a282ad0be20354ab0835508260df4287817f083a118437e814d0076006c96b839f03da0eec17b93150c8a10dc40987e11c091e4644a8461083a103c28f81a500124e5c3a4817f0a1e054c3818745055a17c406a84910926219401d801b073e03423a2c461081e147c0d293970e92494c9d487911cc6392c6e2932d00421d14a6e47918f223b7c6f3827103865aa23c8c0271c0a1f6c3f288050eaa4cb46e8874d8062537a3a4c00902a61c0c1578e971c86494c70293351d1112b6402932c834b118420783550012054c3818197055e494c25687490e9a21f42bf828b113e06943c887e30696381424284e31cc638841098f6c8e9b118420780090e06054c0cb82af24a63b8c145874d06961f6c92f81a5036e4e5c734474d89d6138c73482071f0512b6230840f0fce1f6c256834b1c0a12142718e691c4e084c7c144ad8fce1f6c3f5874500121c0c0a98197055e494c1aa874d0afe3b7c1a5834d095a49723a6c7eb0e8a1fbc3a6828b265a069444fc1b71cd5147e004815702a605140a68f03113e147c76a88af1d1a22c44558efe916300244578e8d113e107423086f50e06102c757866d1e2a131426584e706961f6c3f385231df620f41af83c4915f002428f81530e060ab444f835510b24ea41be451f913e0d540048859029a055c0a981451e06225423084910e06123c0c1954b081e3bfc92985f108260abc28780d5001205340ab8153028a3c0c20e848d0922123c1be803b092e006c6cc839f0a3d2296aa59253081d227e0048e1d1dee216c249952d1baa002410295511c9d224e286837690b3002444988a51dee05340ab8153028a3c0c44f8e8d0e060abc37a88590cda102c9298eff1daa22ae209887d29de305a42cc009114a225442c92f90a8e393c2e185d71155229644f88a500121c0c0a982af10b252a445796f1195522be24684912cf92296452889525f1229644f8e9b00121c0c0a982af1cd206dc4528f8904b309fc2748258915b175c2a348ab80123c4434c85771153213c3f18e04914b494c451cee309d609c412c489f8a1e22542a1886500763264a03489589de2252432c0090c23054c0a280fc80130024248849326f22194308489b859e0c623dfc7bf1e7209d4777488f8dfa053419b8425884a0c62308c00908c21bf437a8611111e216462286ce911f0024308850f112a150c4478858913337f413c8dd0912b118425e8d8c8c23065c30896e6911f107423086fd0dea57b2308c4ef0cca4daa2e2c50f0a85096e16a825a8b17557c1d8435f8bae4cfa004c0f90ed20d7c7348dc51c8600242c58021069a1f6c3f386110006224c72b887d0b89184630894ae86bf162c44780030cca13bc00484eb06961f6c3f38895113203e420588830062554474b8545082613ec1af489981f22254275834b0fb61f9c2c58e9b0816554444148958012223c00188931d2603e4aa88dde91271244249806a9123017c00d488f8b16219c6a446a581321eea004c6a50012000c3b480f90c2213741a5966d0fca37143aa8021005e014a443c235048d219e0dd966c8d4b1a941068866910737a46e48de710fb104c3a446a590ce162c33284610dfa1bd4352883d1dd6082436a486b9c8639ec72b8e031cc639a499084131489219e42d886581f20df242dc41d08c2123c249850d25fe00446f54859891a123c25f92bb08ca118c5b4485788c23c32428d54b081d1efe13c82811db1162e3df858b09da215c07c885106aa11846c6837d098a150a42bc7bf0bae162a428c76910a2395c7a58461081e555c0d08eda90a31efc2c5841d08c2123c249850d25fe00441068dea903306846e887fbaaa238fa3f8ceab1d0255446fe460f89d209e430747d38862352a3dfc6a508c210741e28d8d099620f23ddc2091c051a9620e84610775162e3b480030b16002435281bb297d1a963b4800300121eec2c584a91d021a942ef81f7041a391c9a38e7a8bbf177c2f08eaf1cc51a9635282091ca51eee00187bb03761eec001858b297d1eee04c8e028ed3) (q (ReplayFast.packedGroup 6 0x8060fd82e1049a07bc1c6820107721fec44c42019bfa5544100441d803e06e43c243b989d2054c01383510fba20fc1dc84832aa2212c001841d2a623a4a241ce371bbe1074001864b09550ee601383510fbe4ab43f2875502ae05141dc84831b7e38dc04c80cd032e05340a9870702ae0cdc0fa82351b9a091c2e185d7252237e2241c029004e554402780bf1c310ee6104814c871b07ec126814d1d02371475380212db21f943aa851f0f750b860fd8e691bd20b84aa88eec85c337a400f81ef1dc605340a9848f092652543ed87e524e21d54a8684a9038e3a6c001829b2a620994134933d00220b8426582191d860ec44308f5083f703e40a9414d849a0ee43b48e81095a3e240f78eef03f6054c24980272cda05346fe952d1e9652543ed87e710fa120c755414d87721da474084ad03de3bbc0a986fd029a06e41c68eaa895b054c00180f91c0e37f21dcc15301f20ee2241c03b2a610ee61dc84831bb65b643f287550ed2394c0f78ed902a61bf40a684a9071a3a42254c01f005e06e402944838ed2394c0a98003095203e47918ddb0c965b6463284b0877307ec2f0876902a60a0427383b9000639a407c864b1b8a3114b6c8e7b0fc21a8caae43b98ed20a040f78e4b02a612b43ed87e70906390c287829b269e0ee2256c1532db203e46e244838ed20a0473481fb09260ee4a96887d1cad0ee6140876903f6069412f880c871b0a6c99e8f1b04c9097e6e296d90fc2204c3f287550fb61f9c004841900420844017887d0a3e013c72b8e03016e1074a7183b5077207dc73d90a50d464ad2108cea70aaa00c4107c35b256610d20fdc769034a398c7b882811e39069600484090831054e0d2824d1e2a054c77982810ed2393a0a9c1a51f1a069438181ef1daa054c0fd82af04ca0b4c0fa8eb32552082470941fb834a07d475981fb0a1e083c10c82090416384cac48f10841f054c0a2940701f907ee0d2800304be393c1078e1303f63acc1c682111e210e360d2824d1e2a12a4247849103de3b54aa58eff0bc21ec43ed932084bf097c0d2824d1e2a000c26d84a9091e12440f78ed52a963bfc2f08009083212340ba80991c2612041c683b51e2256c42418efa84bf06941268f150006136c254848f092207bc76a954b1dfe1784004841909261a643668f1104be393c0ba80991c2611fc79892e70c163bec5c2885e84bf0694247849103de3b54aa58eff049a3c5400484190d9a3c4400184a90bc2083c709825f2641120e5c287da84bf1f6c3d881fb1d6507be0f7827704ea093474084ad088107be12481ef034a120c12f82031c9d097e0048419081a097c24184ad26b639a4104935b1c06002420c84091cc603e46e2801d2db21f6c3f288050eaa4cb4753851f805e02fc02744ada6b63a02241c2790012106420681a51e2a3e241248409105603e444c82091c7a223c0048419081a1b347d193212aa21f6c256820084bf02640048419081a092412f820909050e360048419091a123c70b425f88821a920f7c24d0f7e1da472941a5834a4d6c22081a5849a0e3416282b70566054c37a848d09221c0c24784930cda17a417d860d034a362c6ce8da319922e0c1579673032e1dbc3cf93ab046e30fa0d2c2b3071a0b140048419034a10240f787451cc6155428f825e8e8b09fc0db8f7108260802306c2b3071a0b0416287030dea19b424684931a2e348467f8d8907ce2b722f4c70305661bd400484190cda0694204838d058a0b040a98491028a0d0c5d88d1b055e065c2aa827f04f63ce22aace6308263a9a1c6c24d00121064b368e81071a3a9c2048e6305661bd42488703034a19b4209864f18010e361598703049a1bd433682b30e06054c0cb82af049a07bcb368e811c9609f4132838d1ca5147e0a98145092603f4a968e5710fa5d14998438d86222ec212fc0030ca2002420c840905661c0c0a98197055e05147318e4b04d203f426295632a66395c1c69330849b00242068418834b3e2413f8e6881a34e040d9400984be00243818153034a0934b738197055e000c06884df02ea12a404c840b24a6384c77f8ed52b62315c2f487db1efa3bea12fc0090e06054c0d2824d2dce065c157800301a206ec2549253114619440138ecc849b093406884610922123c12f827f04e22144777425f834a000c0688f5d049b069400180d109be002478a95b10fc220ec42b8ed504f2178c798860c81a30694220800309ba0d2c0048e4f0fba20fc0d280030132380c06895331cd103460048e4f0fc220ec0d280030922123c24996e71d0219342ef8e551eae07bc73d8e4b049a552c06841df84fe30620d2c00902a6124438184930a3e06940ef93792a5a107415780290aaa1d1420593970e9a1d440138e050fb61ea4a6f8de71ba2097c71b47518eaa1f94702425f851609c412f474583be216c249952d034a147c3a282050e9b3a9c6e281bd295d1d160ef80090e06054c248849326f20abc2aa952d034a061440c87f08aab1184248848f1149077e0d2851f001211840a984910e06123c0ef80290aaa552c207939724a6395c15780271c0a00ec3f28ddf0eaa537a2aac1a51e7a147c00481530e060ab476d874d0e8a395c9cb8f4b0c9e139c2f189a883bf069428f855503be3b6c3a6c27304e23d2c9cb8e5683bf15540d2851f112a002423081530922) (ReplayFast.packedGroup 6 0xf2493384f507e12496638935918b124865d0891d979a0ad45d94373a28e40440e0921886df0dcc1b7956f2939246e7a3837328ed246687d81c91f851a96352808f058e311a48bc50b0c85245639286d092271e4c1b94911917e4fe2486ccc1197e0f9c561455582d60c8c94c931b0aa9242e2b680d48d1f1a4c347875e92134daca4e49078e2e1962482c4e709d6138c88448c985f21a3c46445558a1e1552481c7010de619b2480c50d2e6d2356192814502b2235247fc56d0c5123ee37c88fa91fb181433448fb8ada22fa47cc6952b3523de39786b891eb15fca4148f38b5e19e4a7248f180060dda477c3990f2523b66808c590c0e33fa465ccdb196e232c63848eb80060dd2474c7070359239e37c82e50561231e35d88c691cb22fc0a248e38df20b9415648e1acfa2f345f4934317c5237e39184b091bb054c54548db842606ca46cc16102ba2a5a46bc55d11ab1a3c06a48d39e5e18f406a48d187ce340a3a7c74f00a5233666d8cb71ab2232e0978d5691931a4c06a48c78d8a0512461c47f078522fe31f863b01a922f610c86d90b7a16e445dc6792b81198e2b381448cbb19743318144916b345456d464d916a193490d864f241919363268651242122de302866a916b470c8df864b237522ce01987250bca1b42458c19700aa1104153864901a922be39186d0914b1be4377866a9147140489e489f89fe224244cc6050335225635e857e91231374a9a488f81f603cc2f4488981f603cc0604051805e14040284883aa6e19bc27986048197032c06280c08dd3041c33d86e890f318b441f42bd857a023a435c07b01812196088845a8a7f07a42b64347868e0abc285853e90bf19e4004485b80f601dc2564859a58a0ec242bc2e305d6085a428c44104d1212e37b87050cd91b6e00980110a621b6a421c5d52bf520fe2b383b0907b19947a4482b8d4e15da40cc24105a120365668cd907ce336a405c4d103352026b6583348ff72a341f38bdc8e9b0aec0cc874c8fe3594c568445d8c5a11723f7c68902290e9e19283a702890d76032835c8fd70b3c397866c8f7f31cc63583e518e11eee234846316c11e46087801a8f0b19b431882688ed303bc07a873c8ecb0c9c07280c08ea302fc809474d839a5b249cd474590065bf22b0d3570ac20efa39fc3ff08e652aa39ec5e901291c2e10e82348e0f010c01f80c08e07008467746fd8d160c4c36946f580f20302366c67d060e210a0e5c1cb07251ae631a86708d4b2ec45cd808f057a2e7a001c0030ec91a7e001869e8ce7000c7bc464980063ea2308c0030d7118360018afe8c17000ca8e45f380065c2a2f4c0032c21177e00185f28aff000cb9845558006490228fc003275d13a600196e08963000cb9e44ad80064a22254c0032af1124e0019316891f000c33944418006510a14bc003052d106600194288803000c55d4039800600e21acc00310f1084e001934c8423000c44441ef80064bf20cdc00303350696001927c82b3000c8eb4157800649ea0a6c00324f10516001870a8183000c0ac409982be0bfc20093748013181433640038926002420c81450006020401280992a5a07bc060856f0ed2395c204838b260e397443587db2ace12349388e671c8d03060f78003013203049ad8e7a818307bc249814500060264a9680250012106424780c1040e395c73482111cba0d34209806507921f6c3f3927306b212bc1c84003895207bc00184e309ce05341098db4829b002420c8e7b0e7e3a02001c157000611041a587e1107608440a68009083239a42068e810bc23aa20abc493028a54b40d282051cae39741a583c902ad12a60f787691c0512462e59290891b00eca0144839ad22bec1f38d7a8773090cb9f435da732008c750425f84862ab2107c4c5097a150a100c0bf25e106960048419091e124c1ae41578fb649cca7881f71c8d05160a287691cd2055c3c5814d1cf9055e3b48e691bd2007c3f19494828b05143b481ef1b8905160a28769029a002420c840d18323a020a2c6110402097c248814d0ed206940f782110bbe0084b6c84e7066e1f6c3f287e1100a1d5441d81451c86317c28f83f92d1208f459b4145891a0534107808f0012051419b82fb0c92055c64684311672041c1048c61019a057c5388ab684bf1844107814d011e192c00181ef0012106420487690422097c729438d8a1a0df21adc37d0a1a1502170c229042d093625e85408423002420c84091cc5083e32282110cca083a108c6f50e06093433442018012106437a87030422080420686688423184410086650c8a083e3b4814d004207bc74085df261108060a6848d092207ee6368c710862023a0f7c14d1831075e00f81b90e790696248849326f20df20a9c3e717a105360a6820305c207ec0d2824d040207bc0a98e811cc63714273802106a21f6c3f287e10fce1d54409887d0421054e275802706a21f8440987db0fce05340a981d71bce220c998829b0c8a3d220ebc4eb004e0d443f088130fca1d543ed9271029a054c01895512a1a013c0e38003041e4cc474b829b04ca4cf40fa82d30432082475f81d71c41083e0a681530c8a083c7648e96841f1f8440987db0fce104c1c6835a83df07ec100835505c2069412681ef1dde392c44c857f003e00c4b6c87db0fca1f843f387551026083a1c6c3e70869)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465a460c96511812c1eb5090d0960b1c1ca014b03a7ee109e9428cb1084e10a428b95a295ff3ffc0dc913481d72c240d69475035e03acb9b4af98a1a150a460c8c11f852b767c990d904fa43fa55dd0c923760a048f14ab1a95621347364a918f265cfa538c52507b529be60683eb153529b634782f294cb2994680830f169d29ae50789c494d30f141df844f107d299e6978f4319e92996185830916d1291e523837494c723e40fa8e6c940333dc1848a0094c35314b7f8c7694bf1774966961694bb2b4c52dc3e91a0528d661b8aa492b328d44ac8b0f07d2364a4acc3e507d62c0a17cc95905f1295e950801a8cd319a42ef875e94ab130c9a7868c94a706ec9094a519ec21772221c44318b62ccc1868c84949f0a7417180c08887110c687830f16a1110e1848442949b11e41e24a4b8de608d2524c4772ac9291e989869e948b08d42df962a9487548c1ef4a4186c628fe1cb80d4947b0f7c9bc4a3b9f0a51d251cc70111f528de25c938e946b2c4c6d783e71b2d28ce5d9926917cd1a06396868094631c1437b866a893b06a424e4a2f8cc60ea2516c08f1742149c63944f7a6b64be427b866e8f1f1e3c70249858e522612515d5f70afd198e2b186629177158c2dd88ba944f2a1c5d683eb17552156513885494533bac6a24a27a5ca2be41f38d66944b2fac5f883e9151d288e63c8c8107ca31fa510cc8b19122ac41f28ab6895712ac50fc4df2a41287635b8a0a943712c446d4a19936a0fac1f2963f15a9285e6408aaf07d631fa50ac4b91e89284e2cb88b68da71c8c36948e5864e2392508cc191ed5283e26184bb0996158231fc63f280d283626184bb0a85215642a8af694171be43778668940f281ca7d4a098e021bec2fe85248f1f1e3c0064a079cda5592502d4fb077d280eb358d2e849b13141264a01a8d22d8a201c47308061a424fdcb7b15020f9c5c446eb95222fe454886eb17ed27e629283e093ef2fc454783eb17dd27d65ed8d330a4e34c24f9c0251d7927c65b583e516e127be5b9852716e927b62658f2893d7149c5a549e58aa225a22aac48d0aa90e9e39583a689231364248434982be0d220e9c9db03a5072e2ae81ca93c713942e449e1804a2cfa4efc16125051bf639486fc88df0b2c237445793b6115a4eec3b5098d099e2fc826693b7090c06b4213832e084a244c48927c927660ae8a70937f119c4df49d7804235aa1a4c4870691272e2a989ca93ab05847d949d3863e3b122adc6412b3d13a62ad84e88a93060c2a449d195a62344684497192e22fba4e7cc2b179e066465649cda53606a4aef49c9a2ca47044e3c55312d1242e12180d7121501e603a8079095924e649c83be938b0efc1d889b788e60f124dac9b5136e0c2c1868b3893870a0413b90ba933f267c184830f2c3e349a4e0c2ad2bd205ca484c9090a8926f64de89c10586261c5f949c1979e0b1468649bd9746261c62d49bb87520eac26189b980224b5a4dbcc61061e2d524dacb8d1a460c2464f45f7abd217da0f3c1e705f126ce8e3906d23c20e2c8e849ada91a0cc24d5c9ad135526c663489af9a66335c69a812f196926b6b6e830d05fe2f2a4d5cb252dbe2c624d4cbb9181e2eac606812f1789026638d8098934f1c3c30386549197232c6ac49a39756303c1878b1e9343187410d447188e23132094c12919a9267e5af843116cd242e10d890a933b18b4a06499b9866066465d4999966231641868c76932f22e4073952d01f905bea31816e932b086c0a248d391a605124c9c62303dd1ebe18587ae93231c9436a498f8b6a5ad24c6c07b0755216642c80d49317306486c498985ca182a0acc1590b9d261e16082c7011d0a1ea3a8fc684a30a1c30c96ef0df218cc1288914930b1a240a249838df61b52267d6ab099e45340dc90fa930330647de497d92fa070c0de908e92fb3ef40db8fd292f725ec4be90dd0386403a4bec1c503923ef24bdd1bf2182071c7fa497992f2403c0de914492f307240df8fd292a7254c860908f037e43724a9c953038a06dc8a2432f8e360cba47fc6f911fd25de02a8dd9037239424bac5dd12e716bc2d8867892df57c422c496d8eca56449b3496b8eca01ec178496989c64b0c2ba484f909e1f8c9768e051f75259e86491df038e3ff24b2c1c3036e3f524afd61b12bd258e0cb81af04270154109495fa82a086a4aec6070cf60f524adc72b0baa197c1d343a5874a3d1a4acc07b0035255e37786fb0bb923ce2d888f28f770bd40f682be897f12fc3dd8b6908ca354a4aacbe917c611a458d4953a25a06ec8df4951a1b640340e3921285df34bc67a8d352b6a2d6a133c2ef04cd1e9e240840e814302843d3494f9ffe47940e390ca929b1c4c9cf452989ba064429448f1a7ea4b8497988f0929700441bb492f97b624bc61649479a56251c6994949804e40ca422c4dd1089106e20d9032928f10c469746a597621a9200ac033002a1b424a2c6192e39250e02280e706ed25063789526927f0704887493d804e14040dd889080a30704028493ba1e23f02080c10120912116422852892730ec422883c4926f13ac3a0493386d2006a498d13923964754034c55900d20f249368522925f066465a42bb99ea0aec7118cb492570084a56804e92530c9c06a88bf088257ca493cc7f1e86316a27acbcf17de2fac94e8b9487e3) (q (ReplayFast.packedGroup 6 0x21e448c9505219121e60f98c8c8577036c1ce823b109e03ac200819700aa4c6c62082bb02da1d9447442bb8482170c4a3967d10f207cc101939713921d0c15d4879ad222cbc4b4834b0aa61f7c95685770d320aec4bd81f5213e45c40e38fde909f1cac30b93270962258a3cec23b28e91d0630a861d01a90e761ce80db0acf1cac30b85dc873b09041ce8567263631040b687650d49159e1ce93fb01b60e142e18bdb1f8e07cc2b3439d84820e74200819e873b090406d82430b8610041ce81f30406159c5f38bcd272e2e8458d83090c99159e5a58b8306961f7c9569291200644e40e091ea873b3f1c5ed80d7191259f498d839d17c62f9c5d08bcd151a2c6c5f087190f39100606d8384873f01dc05a40dba7de036a15dc1fb133e26d20acc15904fe09cc7dc41599fe609c47e54143812a01cc0f5856c81b70aec298823b02b206bc06d8143073e09049ad88c112410aee06d839f0482067e5fc8bcd17420b0c5f340db8286176c11d91e1033e14c40ac81af0a623ff405d824301ae170c42f935b0a96432458780da833f050c8f080bb18820e7c12180d72a1615149b5850d13f24be48998ffd21922c3c2728c4d0e81050e1cf82410476067c20085310a6e05640a1931b0baa176c12180d710be4d6c4288f1f0a6208ec0d785370baa090412180d71242159c40582ba8acf0c64530897c88031a945848bf92cf9067e2008531047605640d7853718ae050c98d839f0baa176c120824301ae170c42f935b10a2152c78f8b9517822f8c5468b9317be2ecc58d8ba1020a092cb52809b033d155e2a689ac88030e7c120823b0b864d6c2008bdb1a6634bc63484310aae03ac6954401a6b60e7cb9a8c410baa090411d85c3080207ecb3e855726d6143ca3a92d709de0f8400889c5041207dc3a18a651391155e5ca8fdb109e154c34c8c7714ca07d4b584401a6b60e7ca85931b048208ec12180d70b86039c0758b09073a2404134854509ae13bc2008be717c62f345468b1b17422f8438c8497020e491c4ec4401972a3f6c427855306961a6463b87e503ea1e349228e7d13324302035d6fb00d50e7e20082410a7a26f41cf440184760df4a3a8401048214f41cf931b0a6614e42ea85db0486035c2e192f90d4a2c2449493670a96132c2b58567072e0e6c135949f05ee08249df8461172a155c46e8575981a2f4c1618baa8aaf2bfc2ab4401873e14f412089bd073e14f429c85d5048208ec12180d706fa0efc1dd947511f61a921cfc53d04821474200839f04860df45f78bf3179e2a3c38d939b0fa221a41f38beb06c22fb431284310cb10e7e4ce85750802050c299853d0a72176c120823b0486035c2e1837d078a4efc0fb8091040a32241cf855700362724588887913561b544da439f8a6614f429c839e933b15d420085330a7a14e4120823b0486035c1da837d25f232244ce855728b626dc57f836518bd2bfe4a189ab01fa056c5e98bfd163e303c61e89bf180926ae1f38bfb08622fd24cec5750a720df40a185330a7a176c11d839f8486035c584839f1c0115d62008c410baa090c3c989710802050c29c83bb25f214cc29c85d50bb6090c06b83bf041207dc4d585e5122a15fc48544018a6614e42ea85db0476170c2ba840119324be41be947519251006200823b0b860df41e2947503ee081464945758b8608ec2ea85390a7a14cc200931b0486035c22e83bb18821e4c1be9475128603f40ad92f9109e2c3c57f8d7b16e231fcafa8d708803090c4ce89dd263614cc29c85d50bb608ec06b85c306fa51d497c888d1fb6009427193070fbe4ab42ba92910a9631dc06a81f508021b9a4cecc41263614cc29c85d50476170c3c98c6d06fa250ca3a8ca1133a224c01492f9111a3f6c012953909c608047fc499d8486035c2e192f9109e1a644ce848099430df429c85d50486035c2e181f7040a538c42788930d3223fca424c6d8476170c1be83bf28ea31b264cd3570dce548ca7e844114c515ce2b9924a99273f6c4e38c7691bb085c17d88dc91f707dc04883b511f617da646cffd23c2272c8b64c89acda43224d5c241041207dc1da8c891356322eb3690c09913090c06b832511aa1be4485844105e5213e7ed857709c6213a48bc4e30e050e7e265839f1266245a63bd09f221a06e47ef4c6d83ee08141da8fdb2d5a25a2633ca8d17ba0fa45f246978ad21a5a56ec8bf0352222a55dcadd157531960b5873306851fee3fd8be298bf0e6400d41598486035c39593550c6e19b4ab085f102b1050e0a1815101f9315e39580e71ebe102c3d24c4d97ba0f9c5f14c478df218c44854c4597ce2ecc15c8ba0988305049d0491781aa245c33148dda6b223725d3cba7011e10c45d54c3f8a1a23aa61bd49315c52fe64c38cff058a31623cec46506121e725e8cbd11f552fde20483c497a341bc0e39032976350144ef4ba3983243225cdc3e10162500a1e1c40907852e564b48fda971312a406a4b0f918259fa059c5bf0165259e05f8a8c9233259c48c81c5161d02ce0598234886f004408a8706806b00d421b4b85abe64cf25c1c4dd09c647aa5bdc4ef0a812d7e3af8b598aca15a40d24b4ba2e23f7c0e0910c968304540014b3fa8ea0df257fc49715fe432a59bc1b922592cbe8f59003038e433a589c4730ec52c3e0e1902092cb47bc867827904d2) (ReplayFast.packedGroup 6 0x28ae5158ada85d30c6419282e8984f1af4613433986721cda174c0c105d2051266ad37f081d32ee176860a8c5318a4a374ad9acda43fa515ca2b15b132de2188c908be71acc35e85f2995335fc6bc4ba99752006a650cb3914ea0fac59d48c1918236c264ccc15181a11a4591493b99c624ea633c6c726a5315e0d382d0947b28f41bf4c4f90c629824bbcc4f18b20bfc598478785fa2c5a274c8bf19ad0e361ee83db01625a3a099d31f2905026607c8ca902660e3404c439389d21e1a1c6cc99071a11e43968393278e372a45ed4c1117a58dc5b448bd861e0c0c66f4099813204cc65480f925ee0e144cc48b586460c94094485d99fa35741868b648f0f0a04304d02b037245622cfcd5f061e2d9a274c28106db071c0dd8fdc813304cc65480f9040e082c146836d013111c6a4185ef13d906c60d890dc813304cc07c820b03f2081c106838525ee00cc15996e5270e5cec67985ef0dde11841238c571cbe0bcc04c436d993211e41c9428d92ee32da0d8d0d90c964382099c20b02662cb41464133841a03e4105803319e604ca094c4710f0e0db40944133848e04cc105803301f20a3410694d5117a06c465481f901662862099c20b006603e41068cf30416081c07c8033051a0834a6a88bd036213a465483930cbe13b4332851d03f215bc12380b315c614d4201813287a71f0c6504133a9aa091c059895901661bac3e18a210c1202cc375837d01665acc3228033056655dc9758377046a00440ab859f07a603fc230885d0872204c099485d8936217445a8a2b87ca0fac56a485d865a21743ea89fb03971dd49c541b189d2199c27686650b8a0df43af947503620d9c1b085df0396103a45ec20d0416081c0fc80f919520a3401982cd19e60e1412388bd1332091c62b8cb1045e0f84571447186da11c43c3493b96ee0c145a248eb835a4cf49c0436799620d9c9bc428d99ee340c65480f90416081c1068cef051a28dca4182d1047e0d0411b8a2b035e1034633428d8416340c67b854719de161c2cc8ca901f207e4103820d1a920c8c19f823f068208dc6a08bf51a4e00cc44b968715c60f1c1fa80f118ce0ecc239840907ba1e4c66a851111d60dd41698029051a24ec43b8cd8851b0a3414082011975319e1de839518cd349e0198cb1035e06b4262803f1a4d35261688cef81f2082c019820d19e633ba6a0ca8d17c60fac5f24cef8592340c2c3859919ee082c01981f919de091a681ccf71a05319e2a38bf5097e3f5c6338be9061e2c6a689c3e91a2534f62d388349a0f25643038b0099c70c3c1818ce29953350c6548d069a4f27e45714d15807e0f82654c20b006616142cb8d150e46166c07c81f9041a14141be8ca91a4d334662d8b5106063342693c033165a33cc1238d1b8166215268acd4319ee341e2cd8d0381f208346814b4385fa2d0a681ca0325ea336a67bc0f9197d157e1f080ad0abd33ce0b480a3019933be57188bf0166524c0d4957727ed0e3e379838e99d333d41848b5a99c31bcc28d4cdba48634c266cd67b1f6d29f61f28a7c99af5ba41684a2b864608dc5154cd597da10aa664d57d09ce4e22662c4ed15f1315e0598c568397143497584ed04624de465487930766072a65dccbb037640aa65fc38526960df265dcfdd0dba3ed265bd66d1ca132ae0e08dc0995332c40d888e4994f12a499f417382e60ac2650d66d21c13266b88838da67e0e342a34c938166091a646c70b048d31b605f903498cf254462fd66d21b5315eb438c66989b3e7494282d09387039c21586f11385099ea87826693871be438088d287a70ef41e98dea8dcb270c3724267835e23a41338212988f3f2c88381c1213909de7e582771f7130f619f834124e9309e30a86b30d3e19fa1c9c4e907252f2e6138bcb033232a25facc7318e20fac55649c39386440c13a91ae97df2fbc5fa827727592fd68d6827521fd2fbe908919b04f243625bcc9fb14fe0fa45bc4bed8df21c0438288d297d7524c65880b2943325645108a19061e27ea5cecfa5039240f25a0c1af04261a2c5a04b5d8972130c262826b12212d060cb8055035e06b4474821300221fba46ec1c303924402137c26f04f63922200cb9d162a0bfc5cf40db8802036a448cb6307ce2d7206dcb4101b62cbc46e824301ae09042c0858d040e2e5444883852d5d2d062c980da948f291c0088b4097c3154c2a891768ca71c643294bdf82fa1b425d4c13700912e5645f888a813333d46998b5b0132335a4b0c9611d0d2e4eac6857696972e7c5d78b15047a2ea237acb0f1de101d603a86f491d70dd4475801102291eae26187aa9297087c4a54b2f841a036a4bac24301ae25d2587ce4d04ea3b4a451c4ff11452c266a08aef07ce356234bc2ed0d2d2bfe3198c46951f1cac12180d7074e182a4e4ca8b152e3e5c54e49adac7e594453b499994ca26624d5ca8b14e60c3454e499f804a53fa4cec0251243154ca7f491980ee0eba3f8c7f119f52406958834e91f723741c248919f8e090c2e18a8f11f6224405f8f751fa122467d580211122411a47dd001017e41ba448c501112241ba427c84f077d23762eb80da9183119c6d348798042009c7dd484f936e5592200c0db0486035c1cec5d70b02220a15dcd7d0c0e35ea06dc401073a036c11d8241109e067c06d85c305763ff48f0802109c6))) (q (ReplayFast.packedGroup 6 0xdf49f78a772b864d6c29c853301ae102426a839f090223bc5bf8cd709d2050c2b08216873f035c20484d505a20c9c9ad862d09260a8c11d8e6d025203dc168832708e61024626846101f20acc06b839f19de117c4b883d3124e03fcb5989d10906181cb1888c113b22dda10fc21f00350e7e06b845102ae000c1fa839e93172fbc4c54a778a7a54a23fecadf14ee2b5c5508ad50ffa4fb259fc48d167d249e42c892682871be406b81f702860ed457f4b138bca255a57fcaff14720b42449cf01053e39b242ccc7f011d0e6e589845507362162074ca390562053c074882f11252ce64b49214966b09a45f74a2b9456565c1f58d1290a33ae44284af7950e2e941f38baa82a73d0c0a94add9f5a07048244a8396fa2e341f38a8294eb2d5c5aa843116a5294e59a8b3907ce29d23fbc7f7011d29168128fed04f23f0a08cc20b0231284639792d091bb501c5ae94ca91832bdc2188af2916f194476648b58de23382458c261003522ae19388b50d4a3bc23fbcab708622aca3f9c4152be91bd6905919d240a47d445591428cff22c4488407980f2006a308c89306f914b62c980988807450c52990da823304641b3c0990bae570a1afc611252d06ae1f384311ac104ce46e9027038a3f1208cc20701ae04642cd85930b0e16640998237261e0d7c0b583430de623bc0d58555049a4e445ca8c75144106ae06b81190b3616641af813302d60d0c3798587035628dc5878a3701ae23bcaff41ab826605ac1a186f3046e0c8c08c85990b0e081c06b88ef06ce4914201884d2bbe49945ca81ab19ed100e4e1837b2bfe51d42628b9504d10d9e06b8119026605ac1a186f311de4c3c2c98a2086bf04cc08c85990b0e035c39782db8c0a19c429a885e8267046410381f901ae0b6c1af85990b0e164c2cd93912cb228dc099891101a204a4352839c86bf07e410381190b260b6c12385990b0e035c10e836706be4b4c284823486cf0d9c20784032bbe2b744264403a48a244404786a514222e421b3c21d06520d6c204837b170e01644e1836714890e764a98c8a85b70b6c08c8593048e16642c381f901ae184c33c875f05be0e7438543e5a1b6467413891bc85b707e410381190b36164c2c38599048e035c30296e512065bd433785350ebe19b438682db161e100c207954b11de491451042db865215bc06b846107660f7c23982db08120df4385821d0bfa4d3c256824904c603fc094895913f61054ae38f250cf6339467683e519d50e7628c837a85b735ac1b387f72bdd046608c82db04822cb4b788a2885b70464279820701ae14b42ec823b0b2216042e985d727de0e74b2c8a37290623d449482db026a111c35286f5174d14b608c81f901ae091c2968a290d661af463387f30cfe084c68d47f38d7a091c19487f28a5b046430c811909e607e46a289ed2c92157429648838bae220a3f9cd490afd046608c81f9040e17642c685910b0209042e985d727de035c45b8d71011e35dc24088c104fb35cc3f9827d04f6440a6bbd24510c64a1c472948e9ae3110c3264a55a91e31d492283250881284e03b89f88b2f0dfca3a80da8233035c08c8a130e5e29542c285970011295608c8a130e5e4c3c10389ed12065bd42588a549427046406b8a130b0a165c391800894ab31d450b4a1393da04640fc80d70cde240cb7a875f0a5b091c06b821d0e1614b452a8cb106f914b631b93f90962069c67b826a831b137c0c6852c8d8716143618a128ac3132c2b04b0f8fda55da137c26f161d12762de849c8b471bbc2d14985864626124ffc3131c5127360c1801a923f035c12189fe8fdf035c121891e8e1f1c3cb2146ab8d161fba243c4870d5523fe38088fe8f771eec17b496b82d225aa2b0c4c30ac11ba623386e89163060c4584489863e122212dc27504b526fe0af89be8c8f00cc3234989939a56622d1c6fb13110056391801484a300cc12845a18b42168c3bf4b9195762e8a5c3c5bf11df29f447748c191822e2c5c88463170d31d6134924496f30fa45be4a7d86ca2b6a4fdc9fb16f20fac4fd8a7d16f12306460846908ca36aa5f6c6f30685290e52180b29277590456947f3a1b609fc90b47ed8de22fb2308c02518e904663f68611046e07e410682070b06285c6b88da1013228544fb82c5050e501c20d89531276218c24096cf0fe604645b84d718c220264b784287850e0e02308c207048e35c43f68099041a18444f68da11aee489c240840f043a4dfcb5e929b2b3254f495082be9aef09ac6bb46119ae2026406b83270b0a165c6bc88bf172a244411885fb0c22103a6c2c1e104d50d6e1ad83849ae31fb404c81f901ae35c49228a169ae309946b88d7fa63635ee0878059003535e62c2859715ba19fa36fc1650dbd35ce92791bc91af235c17b4d7184d2099499c89ec8fdb4bdc6a18da113da02641c280592a92035c00d8d7304d61fb40878d709ae749141308d729aef49146b9c1290c9a023a6b8c4ad043a091a6b5d2eb26f208d252eca5d1a1535a60aa87090f25359e0d3870a86c70d8c2dd83da8ea31d4483d4d498b7e215263fcc7f086231ea1bac79307ba16ec1ba438d87be51d41c64d2787ea340e292879299ef493400d4cef87ea1e4a487c017121d13a627482d099c70b8c18c4cdf9a0e288266cc29f05ca051256dc3f507c123be00d83f511dd) (q (ReplayFast.packedGroup 6 0x586410fc9f11951038e121969881970e1402b808d01ca05a419385e9041200cc00d80e3011a039402b8327019603fc11f820903ee08140b485e90102087c6a193c72e7611b44cc870d0dde118408a82f305365a1c5e68cf11635087e02b82b3011a039419380cb01fe08fc04995dd0102090c67a8b5b043e5864634421f9a3e588209bc2c926ce222c37885f512da0d0a063d68711c1023602b80c9011903166678b4e814b1bdc59e408d80ae023410f8033026e024c0b48243016e08140fb820d047208fc052838506fa2cfc2c4850d00364b3c16880290186574c333853b17be1e9c063812905e2288a052c23f0472015c10680c5011a087c0198137012605a4146858900360b444cc87f30c3222bc1cf86d70dc64cf437d8e6500d60292146c23f0472015c102808d043e00cc09b8093010205a412180b70b120acc00d82d10052574c14680cb01fe0aec1de820f0cca09a41788c68877b00ccb438cb12d6a2b6c501427784ee09d41408ff285e30af4178892b04f2404a178c92b1fd10af64958fbc85772f345d08be316361c84b0c42618c321d0a10fc20900ad054615a82c31999033665b808e80b70af4625405780ae00cc0518057006603340b4845100b603943b2821f047237c446e936711161bc4a8f405b847e114402d80cd01c6015c0198243057656bc073801b093209840a8840b264652ec7af8705184e520a0a8c4510486033402b80e300b60aec0738033003656bc24c82612a920bc40a89715198a19ba0a8c6a502a10986019801b04c20f8c1de84f7109601e410b43bd81ce22142a386a507790f8e01993970816085c991870500f10ef6019839f115604a48e0912d20ce462c8df91c3264201e48b285010bc61ec43ed439f8e7a10bc36b42bb88a2016c06680e300ae00cc0b482bb01de006c1de83e324a6103420586190c260984b88839f025213ccaa48033048608e4a6583e508be33144fc87be88bf254c5d043e5897e0f921f1c3bd00ae00cc06680e30036114407782bb2a92016c0b482430cde5bd4481884b05e213b4662854309520304396807b07c61efa1dec05700660334071801b08a203bc15d954900b605a4352845f081a13cc121854700664fc41de89f51452280c7858c270c2a27e21dec59b077a22ac435445f8d4a090c02d803301c6006c0a882f1a91e117c92242bb80ae00cc06680e308a2016c17884f7272e1a9497c84bd01764d6c25c94d30036126413082430576350c9f989b085770aec4a3957b1402193469f42f188a2016c06680e300ae00cc0b48243042e006c03c807d0dee597c6b482f08577151c35282ba82a3151c5169350818f09a4afb885080af082c22880c7047e114402d80cd02d2080c0fa877100ae1c1437b870902a20ba4a5482430a8e5a4434c88808ee305a4a2d80570e0a1bdc384815105d1015e228805709591146066816908a113061388c1885f32f8c17c8d5680af033402b8d4326364fcc97b877080af080c11f93f500b6015c0a480cd048621942a388c90a86130427784ed043e006c481831900f6134442c48c9899218cc10f94a90631134626894a890cb4fd406688650cde103430c93bf0ee30c643b8821e90cb4fd4105969103ea016c06688650d32516c440c243016e26f44fa906f23d64334b66917090cb016c18c890f043d21663c98a02819b03e411f80cc8d771e0490d40cd819a313420486bb006633ca35dccf3277e1dc2066c0cd02d21aec1be850d11e11e9e5368863109a1e9a3fec505115d1aeeae180cd82d21aec06647f3adde1cf637886f92ad2513235dc90f01451a7e9fb82350166589a31dc93f1fc1158625e884289b7437c8089551228d126e03d84550b151266135845fa542015c4e6818312d601ec132832509590b9e17396ce88a3599407e43d3a0163f0c1409024874b0e9488284e1220d0e9626f84db09b244221cfc8810dfe21921cdd23b04f246aa17cc5271aa90bc693a8a0285cf44040db9152857728b40fd91de843f043c178415388ca301a0a1c46708d23012074c11901ae03a412080f9070a03e439282d90a7a14cc29c85e50baa0b445ef837d0d9e0c9c472847f02862c4410f414381ee1c9420486bb118e313434f83770022000c1d5811505ce2bfa074c119028603a4a6b85a302a629dcae182d1053e124a0a9c337028503a60a182fb0b86046415980d7066e4fbc07880f9063207d4101823b14c629dcae1837d167e0b4466b851d0a6614e41aa8f4711ce03a4310863b117e23241c382f919aa152c07f8b1108c20e6c15d8af713922b640a9876687370e6c1cf83a507a6368c5c58db11b4e2c344df43d3865e1f443ea88690eea269c6d48c1f17190e9653a8d1d1a421fcc691439f811e1fdc6308a532c6227621cdc49909360e6c1cf83350fa21f5443487750f964e2c54189a727d62c2a1cfc7fd07ce34442188d168737023c3fb843107ce321a15dc9692045050e08c80d714ee570c29985390286535c1cd82d1053e176c15d439b8e660b242ea88508577175446a860a82870464ae1935b0a7214cc53b824105a24fbc07880f701f20c9c0a1840f0bb617542ef82bb19aa08ec1d242bb81ae103c2ed82d1064e17542ef80d50a960ffc736862d0252124c15182bb0e7a17a41cd83ba8577170c1e2898b16720f4c42c84970575050e08c824101f2) (ReplayFast.packedGroup 6 0x68436e8ed684b7015c123418da91e5c6a052c205014a1c14193925300aa0204104825b0bea19140388f6719a610746f78dcf1bb2140413a818c84b7096c052c05701f2029212dc05704b51c1602b832906461c1433288ab048e01540cb80da91571c1433280a48e0b1c142fa80a584120292382c25b0beb0c9c929845b80aa065c382832319ad096e02a81970e12055419180db1095052e2a9926e814b08341918329048e1c140a58ec12e42103405288aa8297015c04a832724a608340fb8081272e102c20686ff0296116c019801b007a01543848adb00e20eec27583b10a96096c0db85f484b73ac47788ed304b63bf24f8c057023117ce279857d0be5275e271926e825b015c09649c981ae27dc47786ea9363015c06b82970b111e169298784931708b4b604983a00a09e47f3497f80461fa24bbd4fd1df125b683785cb20e112ae01181bb095521ae0bf886b14ae09aa435c17f054a21ac00d496b8f224ce2014c0070052076c10c92d688831be437882130881253e378829f10a1179e39782cb0bcd24fe2c880570232350c66d49378e360b1cac9493380ae29ea495c05707d629ea493ccd1124e2d1417e8b32924f0bfc1848c50921f4c9c30b8a1a836b4fdca4981b48abf157ca9e48f189062744163897091cb2bb4572843115d107b60f6870a91af090c04c479b8a8e4dac06d43f1817e24da0c7c18f22561e6c1f88ff28f37063c895879b217e235c0db80f92331235e3cd966d217d1d6e02b83792df10fc63cd9551217d0c0601d8eb6831f063c1149163060246cc287823b04720f6c8da855304321e6c85f80271c0a306495a87db24e21d6c0ec9065060a08248d143db82325a02180c3010f3642fc1f88ff3038e063c11c83db236a082c08c924517410f6e1f88ff3031e08a48b182190f3642fc74a878324e2071c26f855303b6001ca8043018f3642fc1f88ff3038e007c0c7822922c6086411d82371d2a02643c191b524e2154c3ad81d920ca08248d185cb17aa0c041ed43f18a3a063c3cd823b04720fc48da80f904160464922866f14590fc60c78237007608a48b1821902fe1e6c85f80f9233207141f890650412468c92288b108011d4e94a958087e3560493888490921063e3cd90bf031e46cc7038ff3280e532c28b80f927f1063e3cd90bf031e419428781af07e2082460c924500ae23221f8c48d1fe6170c0c790650f3642fc10691b5003e07dc4909162831f12347f9879b217e007c0c791b511ae51d41f891a52332070caec878b0ea6543246bc18f236a0864114969522c50fc602b879b217e063c8da84e511ae0fc419b81f5048e458c2e18f5b25210fc63cd818f0102085ca3a91a500ae063c8da817f11ca091c2e18887140e02fc1f891a691cb143c16481ae91af51d428781af02fe019403191a722c607d4503888711930b2412348878baa2b6a3adc2190452221a0c7c50f0bae13b42a1879b217e0464464801f03f208e48b194030fd200a43ad818f009d232605b811880bb015c02e4895a5de001c4eb4887ab02458a028c0bf00a11e6e10391b526b646cc26c8203234607cc102916320ca1d76012830781161f7c990408b80c61e6c3ae92ad1d0e022c18385c8910b2214187830d173d221658a830b163122062a9879890cb1a1ca0e48599266575a425c1f7110d1fce378897e8d8700cc36146bf83e6323235ac6bf0d6a15fc5c447b18e3619522b9c7250bb90f6e2728572826316cc1b0837b07b6574429c8533147d048609880b902411e9e2e78a0a8ee345248478279223d0b9eb6796d105cd1b8e7b586510c9e441a2e8c4bd1c3d15f639284ef0d6615f42e8889517110d4e02b96f8800317840058001271a0d4a245c6e3091503a612180e88e1b05ac50846fd870e0efa22bc66b0bba18c4319845689170d845c0848b07c11b8e1b086f30e0256aa363c6c70e3a56f2363cc0b0e2e3032308c61107091b0e31388ae8d2f19e432d86610cc518fe2a981dc8c1b1f5c9e445f5acda01c22e0d66d21951446379898289ef11fc37e41b5a9d234540da44999a622b841f48d28816b00dc05a445f86d610b2228c36b161d110615181ae87ff0ffc3fa442f94720ac21f2cc71166231647c58c6e87c7144496c43d396ce33fc6a8823d1abd0ef667e8b651a9e08f46ae40518b9601421d2c4410d2e05121cfc6f30df61b42154c2a90c7e4fe21b4c977018b03141848b4285e300bc97842bd89ca0e9215dc6c70d850a3634588ae843f33a4634416996362d9c2938b64826705fc071c0470035032e36b936d2d15032601988d6814701ec1d6408d8266253a02bc0570192090c065808d2bba03940b48057064e17a469c80a30dc6151c07e82b30eca03fc967933f2532006c014935b1b36024c04080b703ee082411c837d167e0d941d680e3092a350c9e3973b0e1a11b410f844309b65acc3e18be1057a24ac4c08187256a181c053421f96962c74b0c8bce81c7015c0498243011a577406580e502d20c9c2f48d390036151c1be836506d2082405186e30a82135c07e92cf253200a49ad80b72c3a288c0718309043e4bc41e940e3811a03940b48057064e17a412180cb2bba34e400d854706fa0d9404980b726b600a405186e301fa4b3c1048239167e366c0718a23253258742e0836905661d9407f80812d660bc414f860d0e1a)))) (q (q (ReplayFast.packedGroup 6 0xbb41758145052e030419296c0871701542ea8cbb09250d7602b85db068209346c2824686470c8c1a082d0865301542ea8a8e864f01540f0822d0c150c961ec837c864709a442885d504990b560ae815f052b015c569428b80aa01d400d425d8e6218e212bc2430b1a160439585d701ae23f20ebc9450c321a243428cd483232904681418d80aa1bc437c870105ee182a0c5c9f10a8d05562d99493173504d627192a710c1043e2e5893c80d716cc03593dc814b0c8469e4093812604a417d80a510c61bec17b810f2ada110c28483bf00ae0f6a049c44301260bec09480a50df60bdc09e86f324ea2862052c1e103d25b02038c03311610016032800480ab05540c5807100aa37bc1018e7129ae03e477384c11e1501560c5818d014a009402b81f50416372c2e18ad910ce0152052c13500e20294a304135831a04d47268155088e59b209ac18d02aa111c02b818d09ba062c6e581f50416170c09a884710821e3495682951cee4a44722413580aa54cc09a418d8406062a038c18b0406055402a8f67031a535c27a8071014a38e4706827903ad06360aa805507e202fc1c58e708317055412b832303f2062c0c68099048604642968055064e0ca4497418d888e59b4726418b8646055415984471ece06347968e71004e492c3c187a929ae09ec76382b300aa3b9c0c5828b05aa12cc12e418d864605541598f6706ba0644192832709ea06320c8c055004a04d40c8953286bb0acc0aa8e828647081c12b426f89ba4a5a12bc15504ae1ac41378f2d1f2a37bc191820503e653647178ec71e9e3b9a191cf9500aa13d45748e7084df1ac412b8055032e0c941948323272e13d4040821729f6116c06d85ad048e558405b838b1b8237646f0826f06b9116e12b86b1272e536422d84f5283e015428086451d9a12ac65545ad80aa37d42d68f0e8d63095c9cb825702aa0c9419484f50102085ca7d802500aa03e422386b11e1e3e5428088b702691ac607c83252ac21ac47788e5109823b5a358c3252ac203e41378025183239642a892b50d4e544a27ac0a50ef1095e0aa805504ae535c3588071004e13d2358c6f70dfe1b4402a8325064e0ca410281f31c2a38347198e391c121a8c16a8bca89eb029470a8e2f1c1a38cc71c8217050214042f181d10d62386a12bc4f503e605543848257064a0554193948f107a3d547388f9b1e5a1a8c9f0483d82aa009422380550a023c4c766470980aa3e544338e7689eb05546f28327064613d412b8a310d4a3c3a27ac4f51d8e3d547cd8f2d258e21249388e8b29ae3b9a27ac02506520c8c27a8eb51d9e1a8c02b82470b8624042bb44f5804a22021c5c1c1112905569ad883d014a0c94384815506520c8c1c58057048e175c29e96e5042e53ec1df8a9087170e2c27a8e4d107a0294192832706520c8c02b82470bae085c5028bb489eb0e2c41e935b1ca220f437f8325064e0ca419182d100ae1994123935f0a7a29821c5c83d014a01540c2838b0ef238e470a94d71c1a09e427a8e1105162caa27ac38b014a015427a95511b790e2e193832312620e2c33282d087172bdc41e838b1bb2374c4b5c27b18310e2e0c2883d014a0154192870902aa0ca456f85d7042e53ec3c9952d071606dcb36438b9e1e25dc1c58ef4926320f44988185064e0c94a478c1892632bdc41e8aff09eb0acc0c2883d014a0154192870902aa1bdc19383290646015c3d08931042e0744a7d83bf0f2613d44b58a3495ff376436e8dfa95ef554402a4ae98372064e27580272496064c3c5483d907a2b7e02b8dca907b2b7c05280550bae20f471983f11bea59b40db80f91e1d20f60fa8adf29ae01541938ae90aa63ab4b368c19036e09e4758883d1d9d2ba62e18adf15cb009ca7f4adf840602946ff802506520c8c02b824703ea082c2e18ad99c8a248473b4ad7a9ce2c1256ac50f17092a862548670894b1ca419f822916810f0625283c0950710c4b694a77873e15ca53ac05719b527ae0e08f7293b73b84123498b82be54624b5c19912191ff602b849927de5cfa3d0c0fb24e9013e58b89eb1691001e05f801d0eaa1d84027800725191db6190876d25951b5630c87fc85330a643d042278b4e089a0bec0d502fa192436a491780c6245a3dfc03312d5139e2b2898a8003139c000413193b604c209bc16b026d004e0098a7c8ed302943b447278e4e1efa49fc59b127d253e380894e8e1b0b3c386463d86263a7a22fc63d08bd079e08781e68b471bfc2d149958486035c0cb80550e4a265236fc16700ae1b7a536ce6f2679121e3898486899313245ae406b8a1a01aa52bc03314d911f623e96f68f7f1a24b22425f98e231ac3df83e704bd26a64d48431176e300c0978bc2946728cc5d04a538b66090c08c973e94270ebc50983a8947f25f4b584885910a2f645d78309164928e630d853b0cdd0f0623083c10fe928b651687190e3633ea516cd570e4233fa511ccfb07d633f2508ca110e3e1c546c04a119a161c4468740a98b761e4c0a0814901520d8c6b4851e94171bbc212489589ba2252127c24f001d280601d805c93eb4a441f4897e9263175c04c469f84e2063a1b8d3f701660dc434f48ab82f63772155d3790555219649891728e0b16e443245f58e5619b2052c209010202941028070814b535c05285f5031e07f479b45f5a9ae) (q (ReplayFast.packedGroup 6 0x3600f8ffd01765b8c8e3830723c2138c02b80d721922e8c70287db0fca1f7c3f38761255a079411b92f7091a44cc291800d23a20f1c5718855029641b41e2890703ea27d48b64907842e2aec50384e70ad61ad49c885f10711052e27181f704120ed48b691bb029647720f2c307219238143ef92ad0fb649c45d191e100ae091c10c81e503ee08248b691bb0aa6278c18281d883cb007c7fe80bb2dc6015c123949304320c1c8f0906d136656248b681e5120d0c1e02b85d7040e082c08c91bb0a8e2cb449f8a6517450856b728ae2803f0c1c102821523c207dc104916d0aa646ec864801f15232e8c95a8abb0d4e10348ee4307952227c45488aa123be175c05d85c5060e44ca548d1e120da007498383f1800e1f92183d06d060e0fc48644307952241b400e81f3040645b418391ba954308548f08aa12192007ca818e94954308548f084d9004221fc3ef820503e6080c836916d011646ea10ac215040e07e48648d1922d9014600e84d900a12a4610391e09307260c7dd4a8f8a1e3d4a1edd0330452427c10c850f047208ec1ed9589219d29ee073943a949f1c8c16c4a478e361c546d94a31907a09aa172c14505ca14024f7d4751fad24de05f8ae09267082436b469f84fe1a7a21bc437036507960f2824692570efc16344cd899a18544f6490780fa27142bd48e98cc2169244ec5f109de1a64187927f0712173c5b2488f84625ae2183c4e3060d21be10188e88ef7270451b45a58cb6198c4bb4515804a00840138fa486ef08fc08c42aba5360ddc28a82aa8af351c43bd42c7858e15e44378b1d111e2db4312824314f6241c5a88b5b113a2dc41f38b6b0b66059449b851d023215cc5bb85a51665241e12082c6913b4fbc163486f858e223c5b68579086228c2163c88f16da15e45b9886f08622dc46a18b7725ee2d44b9d846108da0b1c33d8b6e90df15e43228b1d13de2dcc523888f16da1894483886f0fae22745a8892b14f60fac97b8b7092572dcc5238579111e2db43128645163a27bc483886f0fae24ac44eca47113a24ca523c579163a0b14599488f911e2d6a495c23f16a115e6523857912562dca2bcca4f16d62dd42bc8b5a949f090c53d83e7148d15e612181190af1291e5ba96e516e10b1e02b8a7b02c60cac34c82c72cde1f3c4298443266e2cca163c2c71639223e02b8a7b01ae223c5b58997994a0d843808ada91ef05ac07382cf1cb6265c47b488f878e02dc44783e714634fbc5b84a2f8bae04642664a1b80ae035c587850d0c5128660fa80b2942b015c06b92dd007a3b0400d48f38486035c4794a0597422fa41858bcc914b103c2608cd48cd719ac45288918c6e258a443c47f08f65cfa41fc16d0ec917ae2f685eb09251e1e443883e880310043c38b1906062efa3c3c3090f0d1ea695889e28db30c54ab046bd94422c041618a2a8d67224453c457d89de12a42a14183830633da10dc24301ae086a16fc2190db20b7a052c6b30d7a15f43d4404d809a02923b6c04d0ed91c3e026870e900f013440347bd809a1ef2501c04d2bcd270e02694c68ef701343bd413b809a04ea3abc04d0ead1dae026876a9073013441c4837809a20da41ac04d106920c6026883093831b0435b8144936327344e04993805e53e22bfc57f03651b4e45286d2931747a48658279232525de27784b301a9157606b801a899b157436485f3006613322aecce7142a15722f9c5f30d6606922aec4cd09de5cb42ae80d4927b12a42a2455d8aba0692498c09501e203dc27a492f8fda3642487c23703290a6614c88729203397c11881ee91fb1a8430748f5acda3eea474d30f048d17d610786310be9236e423801a91a715fc32448c78c0e47b2283c71b0a0e262a2f9c6c9006617ca45bd44d0a3605f2458d0c5218e10f4865489589ca138486847638b661d8a054c0a929a64f7220dc8950835226644c81b7038a455a44ac895036e07148284899a20a06fc84d4895a07a06fc817488f94f62dac1f48b7280ab0154550417d80aa05f2444c055111121ae02a89b090cf015443545f380aa17ca42dc055111d211e02a885a80eb015403a469780aa1a5a35ac0550d6915f602a857c90830154487483d80aa293a1d2c0550749202e02a8cd880f3015403c47a980aa329a3c1c05513851de602a8a468e97015461f443780aa10da384c05516b1198e02a86628e0f015451746ff80aa286a334c0550cd11bde02a89928da3015446946b180aa231a32ec05511e9192602a88da8c17015432e45e980aa23a22efc055101516b602a88988aff0154383400380aa000a28fc0550c91140602a860a89eb01542f444c180aa177a259c0550afd12b602a851e8957015425644a980aa12a2249c05509250a5e02a82968073015401c435980aa0d620f7c05503dd066e02a819a834b01540d2415780aa055a0a6c0550299051602a814481830154060445b8232085a223c7310e950f6602a87250d1212a21dcc0550486035c39d83590e810e2e01e8eb6871301540c08b5e86bb015c6a0432980aa01d40f84327859a0c9631b872d07125c42191c3b914050bae07b82eb03ea0c8c02a866703de182c3458055129e2144305889307490c8e1758667064e03e40fb81f5129e0ca427392f3165a091a175c055129e060407b8323053a01d41ae83270716151c1268d9b04d6) (ReplayFast.packedGroup 6 0x2e1a4d0c851054e0b92491c395071906ce0bf84c50366163e26585f11221095606b8ae3072a09542cc83ba84ab0e5412a8d268743015c2c784950646118466d89230d1216cc9db89770742035c3a083d90b2227524bbc7250b221b3a491cd3508d20b1a3f5d4d327ee036a2c7cd2d08ca0b1a17fc16b128603f2149c337047f0a4c34f87eb2081074e0e98209041a48620e9d07904164212098c131181a074c39a93d117e5074e0e98131181a350c50f41d397e6163c098c49505fe326460a8b2317e608fc5eb8a1f0262074c604423f847e2a6c1f5824118210bfe24a82ff182229bc9f38bf285af11fc16b42ff892a09045eb82ff17e51d8e1cf86151341163e9fd8c0c85ff30343b18c0914da0bec2c7872504862a6c49183e717ce2fec58985b3259a2454254897716460e5c17f856d03d22f22536cc0d278a1f545918775181a163c9e08a478102516a098c243153608f4186935907ce02e45f38bfb137e04c460041d3981a090c54d83e717f62ef40a481d28ec7090c54d84770d121d8c1f38bfa943f2f9c50f8c151646015c6088bd715363a8c3ea8bf30f9604645238c09047a1bf604086fc948f4aac1f48bfa8dfb1bf49f64a1f982230341f580571535285633a86ac93eb08ec07549d592be15ca4dccac319820fac66149b38b964002401c3231006336a4cdc23f0482336a460c8c115f524be1dd885492170c440df4151a8fa4d9a02dc05b02a1238e10b845b26dd05466578c630572349202dc15100b515a619993c9148d15962b2856903dd217e276879a8fd709cc81847458df2238c28082ac8e130bec094861b83c2085a1abc1e905e500e607c83570072240cb7280570b775be43a283228073017402b80f50072175c29b85310e56196c2dd84cb0e12198c36d890a8b7714c439580d70ac717544bb435780ba015c07a80390bae3b04298872b01ae0d5c2b1865b0b4a198c2d989388ac7015c2b180f906ae4d6c2eb85370e56035c004856b042d158e02b80f900ba03d401c835726b65b9401d8e230bae14dc298872b0b86035cb07885f0a96132c1cb85630b4a09043fd87f104be0b04149899f12c900f601e85148b6f06fc123457d87ea006c4978792807b00f402b80d706ea1c042d985bf0b6e16ec12386790fd50dd602b80d714fa236c677403d80ae035c1fa80d70afa00f44cd807911b6186c1ba457d81ae0f843d786f30df616cc2be899b81ae03e4481879307c2211c01e801a88af1cac22b498b8b6a16c42d989b92c2d141e31089410a3a141a0a5c14b131525f61028fba92f3500cb4785dc92ab52cc497c07b01811c5631b85f68cfb1c547308dba803319f49e68018917751d4b5a83e08fa7081c07c89528f5f0f7445d83e086eb0fd403f879306ea57bc292478b80ae2b8a37ac39714e106fe632930f165a015c3e986f5001a151c906835d037e07248a0974120151bd63e9816b06861bc4632930f165a151c216967d0dea4a644bd8237272e243c3268979133644b237ac7d302d60d0c37886f50f5e1e2c92947d3965a233c497816b06861bc4632930f119e015c5fa8057085a1f4a3d7cb2d18ca151c0b583430de24c3c46780572df251bc3d7892f17ea1f4e3e9830f16c6254653c83eb16c91f4e5f48d59058a1f4c006492f8b3e023a3d7c64d0a5510b60738a1508591bd66328b2d0a8e015cb7c805d00764c3c467852b0c9a4e5c205840d0f5e1bd2295c52b15d9241e5d08089979a2ecc0448bc09143015c3b4489d8ba24d8a28fc185056625f428f818512fa070c159897b125e241c4c082711fd22274450492f8386241c0c282b312f617542ed85c3038640444be850f006625dc2a58ae4920f077c80948a18a1e13bc01985f101aa2dec0d286932ac1227628784ef006617c406a82b30e020b7c2b28a6d263650f228fc1c312f6143c2eb92d313025a04276803304fe404c32d86610a3e0b6a440c18512fa2cdc7fa47e3a65a4e9c70247af80ba00ec2a3895312a91e2e94c8a0111151d76072826886cf015c06b973b01f20d9c04c85d7040e174c10585930b1a09042c0823b13325cfc5ed968712a21d74a3a892f097d1d7602b80d72d0e4fdc56d474980ae035c1fa882e8da72fa45f18057151a05945e68ba105660b445f387af0c0e59f44ea9547193a2d82295d4911ab509be36f841516a90796521822917d5052e159869f2a4902ee30c86d280473d4c9c1400d801a07dc8b6820d23c2154c10491bb03ca052c548401f879e212a006c0570e92170c00681e5219209bc0fc91e109ca41b4011852b0e9208ec1378181003e3ff405d803b280e532c26184c512221524135452ba3be079486491331142287c2954749801a09bc0f290c9003e3ff43a488a119111d260fa8181007608a412394072996130c0b580e5068633dc19443079d821d22137d06d03ca4324011801f1ffa00348ef830713e2017401d88a125161e2c3f1826e860f0794864800d23be137c8b6906d004622048f041e581764be20a5c025004e41b410290c8801b0c1c8f0800d0b86052c10281f7219245b4013892082974784836802503ca07d40a541e5a0da00948f084e300ae035c8dd81e503e6432494b94ff0dba2e8c0fe87df0a96478c8c892ad113a15da0f2d06d004a47840a5c92122d9003618391e109c60034102820303e641b48dd875d22d9))) (q (ReplayFast.packedGroup 6 0x12f4323868b002a1d9c0fb8547249a1efc099803b06f91d9e2a384f113d608e459f4765897a143c391933d270a09ac323c68b062a191a39fc30100711c16a018a6f002229a2370c24301ae188c0d246d3a4ca335a366c7d52e011ab60738e5a862718f4189809926891aa64e083188be7091c19b82168b770b345f5812c887b202c4284257824e596c21e942c8133095c04c452d8536099a12bd3ef11ae046429682568ac7095425f425784ae235c66d8a530b75095e46b825719b5158652a8c750ac21aa215dc5db0ac502ee39180bb2d025a0c31985f30cd902ee06b820b057602ea32bc1e1016518362e3869b107113569f7832286cf5b94191428f845e1d942bf42578b220d9c9f784d504822664aa485d70ade103412b828f0da51356120836727de015c06b85930b1a10342048257189a0b449fb829b09aa2b6c19144cd83763f3a1bbc1ad007e22ea15cd47519624fdc4c4928484571cbc30641538e5e002208dc5d70999044e277899526c5025e4508113012e4bdc02b80d7048e046c0f180ab2dca05b49c38d430de608d49d4870513d61d946bd83188237293c089c09701ab5b942a3409780ae336c1bc89f7012e015c66d89f701aa26e442a83792926044c0cc80d7009614740e687950f6a52644cb8d6f15e60fac6b64113987230ec1f58aa481ab015c66d885506f2524c464949301ca015c06b80d4812f2154a4982b301ae025c4dc80e501ab37c456d4097856e285a043c71b0586517a00cc11b18262c840a98a8718160354098808708622ffc08d8c13164211a402b8a9902ca2eb400c95f517e22f1c39f8c06810f021c08d8c13150e302c590846901aa04c44ef8823104a1e7c429816b06ee2eb41878607266e0ae436686e10cf62eec5e38c0701ca044c0608311012e218c0e8822b044a2e621bbca871816046c6098b2101aa04c432b8bac810f2a1c60580d50262015c3f7808708622ffc5f280e70ece1baa043cb210236304c5ea830d150e021c60540d59642046c60980d502a70c3c5d640d5950e015c3758153107e2f546a083771356301c08d8c130cf6302c23487130dfa1f1c43d86ad0bfe0b3c41f8bd500ae2a1c6a083770dd61cbc0a9811b0fde28e40c089032dea132c1cb856d01aa29c241fc1530236304c02b8a8718163504375811913562c84603830d0fb3296437ec7750f961bf49e045bd8b72240c2de86788f7b0c44596411b950e046c02b87ef17e2350415ac9f11289054e54382ae8237015c5f28b21150e302c5d6811b056a0abc41f8317178e2eb43de8057119e0464164930d0dae2eec74c86890496054c8ce47bd80ae0c0c3de8bc6856b015c54382b48237015c543811b056b11fc4fb411b97ca015c5ea8b2106122a1c60582b50fb21f5408c87750fa221a454c816515120c545e381050236291c5f84a8980ae2f940988a8718161b5ca2685ff257e2ffc07392af0dd52a1e2f78bf094fb1bcc24f4a7183a2365215ac2b305860ad40988f8f177517de00881a70bed29bea3a815494db090c06b865f074d293e02c855d80ae1572524c2a9299526a609889a9174d1db604d876c92ab25541df44339a8210cc3fd4a418cde04c250fc115000527e652483be93d7143c123822911c5268e5ce81c503863ec246cc66f011d06460c889f8907f11fc3dec1190c79040619b81008ecf0fd49e746098c12311a363c203261d183630286708aeb03f429fc05911b508f698d8c41107d05062e18119047a4f5c37589ab028230141f58a948283170c11e93d70dd6046406b8575163e14fc23f894528ca0c5c39483bb0c7a1b5c5d581310d8e19d43428bc50c3a0c0c52089f9292605045cb83430b4e1ef41648bb88a7f046411e93d70aea2c7c46c85c30dd6035c607871127ae2c7c4d58c0f02862eac4d1853f077e020437483cf0ecd14fe33d8387072e4fb440a88750a7d15d62e1823d27ae1bac08c80d707d629cc2328575153a19ec30683bf070e0e5c9f6881510ea2a1c187853fa66e14fc098460d823229cc2328575153a4f5c46c871d150e020418786e90c0e0f3c098457588fe0c5c31e8a870e862a2430e830325f2317a11ec1190b86035c11e8a731516183438f8d4328b625143758a97150e020409889ab05863e0454a423d82320fac2ba83872c7a0eec5e98b1f08e608f4602457587d604642e180d70bde1bac5e98b1f0e3e26ac6028107024e303ca2d89450aea2eac0409618824f3a8c09393ec847b0efc1dd808108fe08f460749ab88e639fa306c9eb0bde0e1c5458a7302be170c37583950c1a2a524a2c47f0a0a2512306ca8b14e62a744d593ed0c1a20724f5ca8b023229cc1df83bb010211fc2398a9d047a2a5229fc72f059e0602292c1e306c713d422d40d586c6149429f80d49297130c4a549758e5608344ba952888af1aa422b49e7886236b49b28a828bd74e542f59390855f015c4fb415182a20aba1ccc399077d014689691bf1fea01448e047638d3e279a2c7c4bd0b1d1a4e01987628a7f1a4c29f49d589ca4a4246ec02113d5015631980548dab00cc36a43578d260d5a01cc53d0071229e30c8a4e8e0b13c49b144e78baa139a2c2c5850e09219e43382688f3303e446e44dd89ba1e6244cc899114d1ad627786b48243057409042a981ca0aa216dd60d1aa9060651c82da80f3060403c477d8efa) (q (ReplayFast.packedGroup 6 0x78c38540a581220e6203fc49f09421bc4ae5406f88e6095200fd39700fe01bc02b84ef014a17140d281fd00ba210c01b801e83fb01bc27780a50b8a069403f85430226310402b8509003d06960378547014b01fc037805701ae044c27785d70bb6175405297350a8a1e6c2f5893d0a1a1da476086b507b21e1c1dd40a580ae035c32d81a5074e55840528eb701de03d401b86db0181029608980db04762b5203fc06f00ae035c08984ef00fe14342a286610eb6310405285d501b6169448940a589de01fc0378af880ff01bc03f806f00ae035c08984ef10861e6c330865b014a143c2e288d50476558456a40a580de02920f8c0572df90296052807f80ae3b04277884301ae03d402e8adb095a00dc0f897350a8a151c2f5850b0bae176c1ec807f12721c1a0f8c05700720852052c057022613bc62080db014a2b8c6cf83e0814b1034b9d407f877e0f743fe406f80de01fc08996f10bd501be03f81fd03e2015c06b84ef014a1034037823903ee4d8c2a08247078a143410e81e3012e2ea2037c1fd00de07c499c956100ae035c03f80a50816044c277840d0e7a14449fc86a50436310410b823926c6212a11cc5e51321086eab0805701ae044c1bc80f5052e12ac0a594b3124d01be0fe805701ae044c09e81472636016400d828b00de116a0fec05703e21b0435b84a903ea1b2403f80d702262dec2ea82bb047615b459f853f01b507c603f85ea829700348dc918b236e1f8c860407f8cb6198429e853500ae035c08984ef03e2025c0a581fd06fa103498d96e500ae035c22e840b1476086c123816b165a03f40fa807e8437290c42a41fd86fa015c1e784c729c6091c1ef86111286102c7af41f193e2196c330853500ae035c33c840d0cc60eea0f4c0571441044e33281130a8e1994277811301f20d6a0eac7b1168e5462089c2410cca13bc16881130be20b7414f821b091e5582089c2410cca0b44072805701ae13bc484853302263bac15d411389de090433282d101ca242402b80d70bca03dc08986cb0132257c299874107720a8c0ea801b16224fbc15985ff277e0b1c4e885070905075604c8f7f00ea053403d842e822713bc120866505a20394484805701ae026408985db0baa179439e8144822719947758a370225046e1da84a0822700cc15d406982c6057c5404017802e4e5c47a401780d227c4801811b0fbe4ab400b8fab041207dc7fa8fdf0aa6275c2068ffe802f01a49cb8fbb004e005c4f8900302361f943b087db100a49c43ef84e309de07547ef81f51fea07f47f385f124a655841c481e905da4e5445f81131115075695685ff0fd23a3c94885c901163a1c0ae871105a60754ab08fe7081632cc7fd41d793c23f7a08dd3211c0a25f47d5406989de1e6c034811b200613bc0eb8ff91c6227943ed85c30fce150c2e2850d1fa2148c7fb41d780d227a432d86610cc613bc30986790b9e143428484a91426200c22797108297198c33c40698472075c7d58069004a07c42c9814b069908e627789f120060df428681d7077e08e47fa8fab05421a6499087df255a138c10181f511ea3f7c00b9589252208642e1939107c623a211ccfab26421f7c01284e301163f7c9ab85f11fce07f411c42a1a6421f7c95684e30b923f7c0f9935703ea3eec2f88ff503fa3f9a11cc1f31f7507c61e281d783e20ed40eb41f1841a08147dd8ff91c0a1f7c95687db24e2400c275820903ee49dc60c8ff51fbe0c1498e41d7876e400c2718fff040a3eec70287df255a4efc7fa86a70b9205fe0fb8fde82971f6c3f384ef0b8a3f442a1850d001a3fdc43e840b1ff501a6277814b0766175c7fc85c503f233147e88fdf00d23fda0a5c3bf272e3eac012900309c60d3c3ed87e709de3eecb3680170f36210c330800d0b4a143428784071fee3f4443e8ffa8197143c2a280438086082400a80cb088251d418b84ed00ae091c0aa85390e4a124c9c387050645032e0218015062e13b425e84bb02fe032c3af853900ae0b4415182310d624d4c0a582d1034e0a840bf80f70ce615f4497414b82fe1d7c16881a70035032e02180cb041208e411d8231002a151c391804305461ac4276849f078a336a065c043002a0c5c27682d11962197c45c82310d62075a00ac043062e032c29c825b008607c4104801509e230641ed4015829612f400a804304d607c4065817f09761d7c287828904621ac4321929b034e13c4104823f0a72135c23f8475012e18444c18793075e017c38146438a1e32c432184092975052e00a84bd008609ac27881f1041208fc01281f5151e13b426b869926c2052c156834f12ca1f8495a883b0aa60f6c8ba88fd22b9032e00a84ed097a143c065824305121e7411d85d507c24cf413593f9110e4d82065c5470e46032a0f8c043062e00540f8817f097a12ec3af86a504d64fe437886f90b2a26f223ec0570d7907c60218317033e1c8c29b80cb8eca015cb7287a527ee30da021c1f10196010a0f8c4bd002a09ac2788015097a1d6427687f315aa08ec11c8229042e4fe4b998cb129c6524c23e8a20819708a411c84f109da085c3a18930808712f400a84ed09e212eca01801103e209ac10b804315ae032c3b3c05729c5010e27687f3267a12f400a940304d6010c156850f051204f40ab464788122dfa00ac4bb048a0c5427689ff0a1e) (ReplayFast.packedGroup 6 0x2baa037c0b700de553a028c0a9013216da01ec05120cd00ce00889c480374364019801b0132430407180a921b6125c02b973b014e14ac571820d0079006e00d8fbd21b6436424b90df09c601cc1a540678b96001a019c9f100363ef402c803300ce0f1433b83ba80cf006c0338fbc80e71f84409843901c603e4860406780b2015c03c88a108b5006e86d90d9092e012c0108075070a029c03990df003e438436b86a100365cec6be401b809601d486d90d9092e0084053807321be0d343f08385103e006c21d974900cd01ce32280a9197d006e86d90d900420d343f08813092e10d4208804b00ea0df41c28033003e0eec1e28073081e006c1b2858a80eb436c86c8021069a1f844098497014e10d4322841100ea437c08480070362172c46e908f27ee434c209840b21ad042686f90db21b2125c00f854721c21b5c62a86a11ab1038e328864f00ce001a03ac64500960264860865110be001a033c01f21c100c60188025032e001c7de8067048626747f082290f3a0904803837f19ea227ca7f8ae1185a147c2a6951680cf020410b8d310a5e0dfa018c00709b221fc4e587db0fca1f7c3f3878d255a3a54850852f21a650cc1e3857b00cd002e003800b10fe272c3f2878d1d2a4284297803080cf4adc86a4031800e21fc3f2878d1d2a434c01884d90401002e23080250102065c003800b042e07442978229200e13fc99094ff130214a43ef854f255a015c2bb933706fe21d45758c310f3e02e4110400b88c200940cb8007264253fc4c087df095e154c2a7854d255a14a47f085770c0e4cdc297822907aa21d41bf82410f3e088c6144007800e019c86e805701c6019c005800721ba042460c80f901de03d48df895304e200ec10b919f00ea2732071c9f1006659b418387d28017001c0fb917b0102019c86e802703a6077c2a99213256a103490d84090016481a003c0072432019c04c897b0211001e03390dd09ca403c97681090fb61f7cb43927124e64ab40ee917b0aa627544f18699079a001c1f485aa800f019c86e900f1a3241e4a78920100e6038c1bf8073000e015c04a89dd242617bc2b140e380ce5a1c01980e2879b00c4014851923ed07760338109201e4374b4384e525da1f943c68e7d12f615bc003805703ee08a42979079048e0dfc05f826715c2467c1e2827903b9001e03390dd201e170c054921909ca4bb43f287df255a4a448bd81f7000e41e2033c067040e4862033d20d09c6019c0f9917b040a154c83c802513e64a5ca7f83eb0fc2204c9cb864d0871019e03392f903e6135c8bd80630e0603e480743638c9a23620efc3cd21ba0d8c90d80f903be46fa1b1c3f9079a437402b80f901de03d48df8953183200ec138805d233e55844e6854906c50fe608483cd840e08140f99397243241e435d917a83bb103490d410b8c9a2902084d66d21b9019e102907880171a6c350869d0bc213842a981791e560d2c3ed87df24e249cc402877f00ce4ab494885a10015019e20885e109c2154c0bc877f0c5625a42a985e109c205e43bf84fb100a49cc938869b0d421a7479585a10c1a20d43e487cb00ce0424659948b29e20f1c1e4878923ed019e0ee931d00ce4fac0004109a51e528408483fc8017154c60b83fb07f2002c085863f03b64a3c3e387c50f821f2c3d188370892140ca7883cd044d14fe3d493068a47116400f82448a1302a429e85668a0f02a44a043b981520ee2276c7250f6d139e01c973504863b044e243b988fe0ee2263c0a92599115e22b96e50e7e00e49ad825f0e56388c104856088a74fbc24043ff8152085a1d4c21d13b505560aa8546815327c42ec93870482082c10385d30132164c2eb832317b602a41d481f112f50ea617d859103f2313a1b5c15d02c62d3a054c0a90b66157c9ee40a993e216042c6809905720ea41b583ff0152310441743ffaa76036a1b5d3ef0bae17642e9820713e216042c680990572090c06b85930b22039c3c187ed09820ffca42859d05ce0dac3fd43a98bb2174c2c085930b1a090c06b84c70f061b4422984510751131e4f885810b1a026415c824301ae2e549f785d90ba6081c441820b0482164404c865d0d4a29540fd800c896f046466d44a9957a2adc2318ab4891f123c2e1846b2a52247c4b9448f813219bc9938613042a170c395891f00aa167222eca7915a22bbc0938ae6842b015c10a444fadca29d21bbd49306ed10be0d4867e8853041409d43e395822bb45568acd025e2bba1eec1b71fb90f6e0608ce305610f661d484bb25f10a3618a828c876f4c849768faa83af400c0eb8faa875f199c32f85650cd10e9e08980990df6175450484e70bfa0b7c2f94389859a4cf4333850f006608c411481ef10a20e243168436871f17542ed82e48713256c52b85c484cf0a6c19f834104cd0d5e19b8b2c860b02643958a6d25990b76203842a8577268c5e842a183c223e2145c0f92de203d402b805d00760a8415d84a30516017401d820b048e07d4a24870a8577015c06b824703ea12dc38542a181ea015c251805d00765be407780f901ae4d1414582a108164e5c30c84290a8e336c2cd944d0a22222c28d92530d4a1d04006814b06ae03140fd42a18dae0e3c2cd8802851711fc66d4255895a3b0408a4239ad3e2c1a10dc2eb042d07f62b5868c83c742e413990fe834b))))) (q (q (q (ReplayFast.packedGroup 6 0x3f1c00f8119200a0f747e54119ad4208e2087cd5919f619f46a64109840603e45008057037e04249ad9397021e5be42e18999000e19344518844821f4d6c08480f9037e03d45008057272e07cc123866f00ba4be41d484bd0e021bcc37d85f72bc604a412a864d0c7214aa084c0f500ae4e5c103828b1d8212b435589148143151c40c849300ae3d1c36982ed11c5014602b811900a100c60f98c92801704240189011000e002c0508fbc8213002c9ad8fbc814308147d6802509ba154c0f98fe08063002c1038fbc8017002c0138109202200c47fa811320260284806957d0d421f8429f883b1fc2183c1758fe88143002c0188ff50226404c050810f03423fa2087c00b021200c47fa8185043502860058109202200c47fa81132026043c1da90090aa213ac01381752a724c1cb368c190b9a1f6c3ef927124e64ab493b81f72016180c34d86071fc21dfc43094f1006a18ac0ce80a0821f0204230800b021240440188ff50226404c28e8dd7021a402416381f702463f843b987770f2e1544275802702ea54e4983853f2cda30642e687db0c06073430685030efd043602b89dc806300c40054109801602647fa80318a3e007c12c901280170614005810d2021002e0138007260e1f943c6810f1fa6172c2b7811d09be061408481f71f5a00c400583c4823b001c7f08027023a40442e58920823b0614086c09912f659b2084c1c52495038e3959537264e08ec44840df8152007c4a040cfa3de09e48cb40cb8196007c06740cb819611ec06780a9041222cc2ea824301be0c8c7d0809481bf11fc06540cf819611fc4508385019611ec06740dd85820b0c09840cf84860374a718eb7019d0376065846101021c941218477098e488c359825f0412090408382510fe2067c516945e819f02a4392823b048608149668979041207dc12087fb0f7e0da4b4340cb819602a449940cb81520824288801f0ae5020e0418aee81631c9405480cb016225042ee89571a8616c41dc832281634fbc18d816301620cac0cf83350faa1f343e888690196033cb9a83230152090c4438a1b0c3a4ef436b40cf8a3a1c9405482431a86221ca04801f05b21cec91186750d1620340868d370f9618944188659086234ec04e83cb0276105c22540cb8162033c06580dd0e4a02a4966806b0d125cd406f847f28b224640ab40df8e4a02a4966801f0b66229206ec72501524b342d985c3123e2b6c28687ea81b307ec1f240cb8162033c345832b01960b4411d855a81971be439280a9259a007c06585c3123e10b41fa813d0956036a067c7250b660cac1218145019e0a44320864905a25bf406d40cf8e4a02a496685c3123e16cc00f891500d65cd4104945b15b60b64b758dc681631c942e1891f015202c42d992cd0dc21bdc29886230f4a237c0da80b783e2036a058d6e50b86247c0548323091e14dc29886230bbe0c8c38083b8810f02a445340838486020c39596e51a6a2c24263801f010e2ef41ca80d30f4a01aa043cd5301061cac12196e51612131c28e8d5917d20cac5b4823b186a29bc7118cbd10421d343ea80bf0eea26649e0408382c60cac0cf83350faa20a469a80831abe058c04384471a9602a41218d5916122a0c5de839508c202c403593dd27862942043c243088e2c245de814908e629ea041c1630656067c19a87d50eea354c03a8d5901062da408389992715020e25f80758bde34d2039c32f065a058c576406f82d618d4216400f9c0e40d2002cc73001e05ac043800f010608dc039806f00ea5b5c5b28005062635741878b2d0032356c2a382c50c0e46f490b83410a5a4c642014087810601cc03a8d5516ca0584037800f000a353c0438d5d165a57d46ad4087a6920c4a041c07300de01d4b6b8b65001e001466e83030032020c124824b197211bc6ad82c5059246f2041c06f00ea5b5c5b28cdd0606353c0838d55251e072c3e34073800a4efc02b807519b5003e02b807519b601cc002859b1bc6003a039c06f077a020469880751aaa01bc6a78d5d08c633f40b3800516ca2174093942d070e3cfa007c0751aaa33f4390806f16ca5b5c00796771ab6337430c859b0519003e03a8cfd00de353c5b296d7020e021c639400580ae01d466d80751aaa2bac0b280731aba11840378d4f16ca001467e83bd10ba049c041942d0cfa154427083e7256e49841c8400580ea01cc6ae8aeb16ca01bc6a781071aaa05943898461046e30c400283210136003c9f6965b016e1ba42bc83d1024a13842f080cf082e4adc35783fa816f01cc5b28d5d061e31ca007c165023900160398d5d15d62d9405c80850106020403a8d5507ce2b8c0378d4f020e059448f8c31064200144ef800f0ed620749f68387016e0b6c38683be816f039cad7845f0d220efa007c0751aaa2d940398d5d15d605941f38083010a02e4618800513be020448f800f1a8e0b6c07087bd059e1c3465c83bf0992179c34b8e72801f2d945758083010a003c4fe92fb1972036439c87db0909003e06f80dd1a8e4bec65c4005864201bc6a78b65020e01d46aa80731aba1c4c23089fd104620943cf88150eae214c9f6965b019e0fcc00280df01ba351c65c94bb26464b0494c4005800a003ca3387f910ee0e442d4822480e701cc23f80752a9e355203ac5ef1a6101be69885ef00e601bc6aa407380ae) (q (ReplayFast.packedGroup 6 0x98e25d826287f702a44c843e393e21b521e0c2412b410ece05485dc875f02a47c343638152255a0e0c1c113250d1e23083c085e7162c1ae41b3897a06ca172c6fb0e8905660ac8982857317d4a85426f841201c2131c4cb0ba508860d58d6484174c440fcc25f0bb2164c1fd895d0c09078e1c593108317176412f86070c0905c620a86df044209ba064c33d05c901fe11889a080a327c40288207019202a403f8099041649142af40c9819201fc054809913e205c4a5386332d0105c606480a9031503264f880c8827f05c400640c9841602640df813f019105c63b181e2828f00ec2ae413f93e2081c03f809900a208dc105924506c624fc4cc407f8416026403f89f1037d01fe03f859b18ce0eba03fc13f13e213cc30f85ed00fe01440a381f904160bcc054800511960fac1f14147815211c409fc01f0152096c09f80a903f201fc4f8854e827f026430b9327027e1cb402a84b3089504feb7283ae819302a412d407f8152026403f83af13da28a42d2868080ff014404c84f30b0e11ea028c051027e01fc13484c5013205b40a3405193e201fc04c826900a2099498d84bd098a032209fc07f04d217e4132813f13e212f4262809900a24c6c064c20b03f2032209fc0a9027e05b412d820b03f252240a48a4b24e9051e9a7931b0afd04fe0b8814680ff27c409f816d00fd051e04c873525a101fe09f8099047a051c03f813f015200ec45084a313da219c1fa8498828f026413181470de2222a131c16d027d051e93a813e80ff04fca2b813f25ee02640a386812cb211e403f840f0bf602a40d4844a828f026419288ac827f0ae41d780a90132166413185c5068e56640a3813f029e1d2c456890307c21e2a131c3af0b36082c15c80a9013219bc1d9842f0352112c1318a610c9a14aa217c05125310ece04c83af0b32161c29742b9875e02a404c84f3003e17c42cd81f924fe4c9c30b84b11ce6112c0d49599116a0dc412d41a98352096a028c0a90132082c0df825b00a207e4054854e80a310bc1d9801f075e16642c3820b0132388c2c7805105721274225442f8132082c0df83af0b3616642c380a90e6e158c297888f085e01422b1c099041606fc0fc80a904b6153e5f5878a876702a404c820b07660ebc2cd82070a9e158c13e454f8152157a1d9c099041606fc1d783b30152096c1ef878a875f02a41d742ed94460bb21bbccb106ed13766518b3b1762314a0f5c337001506560ca80da81d714e4054823b01d6036c02c837928de153c52785ab03d61372316c627070918a649084218842427a1bac5b300260dd407880f70af90dd62d9837511f5189e00f80e88c471884249459d8462096a110c1630441015e288859c8063015c018408380ae020a039c05700e5184e02b89508c1f015c48644a980ae12a222ec05708b90f8e02b83e2896f015c35943af80ae12da06bc0d7075d10be06b842e8c0b015c584406980ae01a212ac05704a914ae02b852a8bfb035c42c456380ae158a1d3c0d700ae0e9a2dec0d70b7908ae06b822a82a7035c0a945f381ae35fa2f3c0570be50ad606b82b48177015c05d452580ae14922c7c0d70b1d179602b8cde8867015c219457581ae15d20a0c0570281177e02b892e8bb3015ca0445d780ae23022e9c0d70de9173e06b87ae8afb035c2be42d781ae0b5a137c05704dd173602b886e8013035c00445b781ae35ea2d6c057126d16ae06b88da8b53015c49845a580ae28ba22dc05708b5167606b88b68323035c0c8459380ae1fc22c8c05711e105f606b817c8933015c24c458d81ae1e422c5c0571391162602b89668b07015c425458180ae23920b9c0d702e515e606b87a68aef015c35f445181ae114205ac057016915ce02b87f68adb015c515418181ae06022b5c0d711dd159e06b87988acb015c49d456180ae32822afc05717e9156e02b8a5c8a9f035c31444e981ae13a22a6c0d715b5152602b8a168a8b015c683454381ae1d02297c0d7172914b602b87fa8a53015c4d6451f80ae28d2241c0570905146602b89708a0b015c51244ff80ae256227dc05710a913ae02b8a2689cb015c4fd44dd81ae23fa264c0d70ded12be02b8ec0895b015c4e844ab81ae24a2247c0d712b5121606b868e88f7035c488447781ae22fa237c0570dd5118e06b85ac87eb035c1fa445f81ae141220ac0570829112e06b8690888f035c33c443b81ae19da218c0d70c59044606b8110885b035c313442981ae181220bc0d70b9d104e06b85888807035c58743fd80ae58fa1fdc05724450fe602b858287cb015c580429781ae0a5a0cdc0d70335025602b809487bb015c55443d580ae2af21e8c05715550f3602b8aac8797015c55343bd80ae2aca1dac057156d0ea602b8a928723015c542437f80ae29ca1a6c05715150c7602b8abe8627015c54f430780ae2a92176c05715a10b6e02b8aee85b3015c54642c380ae2b82146c0571545096602b8af084a3015c55c424b80ae2a5a123c0571589090e02b8aec8473015c557422580ae2a72111c0571595088602b8a7e8437015c564420180ae2b1a0fdc057159d077e02b8afc83bb015c55a41d380ae2a520e8c05715e9035e02b80d68393001c0e4800a839743440e391ec836b47048b2883320cd06868e985cb23a904ee2e28043803e010a092c4e3076d047618e84288233) (ReplayFast.packedGroup 6 0x2c69a8c690b5a34cc303907a811701dc2d980c701520904045830509921b9c18c935b042d022e2ed807706ea5cd408985b301ee03c404580a3052215f2051c54d081e229422a874a811701dca2c83f502ad021e06580da80ef01dc04580cb010e028c06d408780ee022c06580871316036a051c0a90af6028c063801f0baa08ec10b808b0646090439889bb0e4e0c644d08a628173145ca03408b81be141c03b93ef048205c4045972107c5022e9f78241095a08ec28f851901160dec38d80c70af6028c054821705f60cb43ea87ff004a0e1c2e183550f3a551420d889904b202e4490855729fd037e03b80a30af6031c054851d0a7214f4299881b07c6037c02593ef0a32120c11d8025042e0b1c28f85d5003e176c249824105f6241431081e505aa0d3c38d832f03aa1f6c40487d102ee06740cc87970c1e073c2558c190a96180206fc07711f5021e1d98731064608ec2cb4077847601dc0438241018e15ec05180a9042e06b4074831508ea1a244bb956101be335a074c241010e206407280c70af6028c0548217035a0c645318857053e0e3c07483230e6205b40da847a81d3028c159838727de05c424184ad0a3e54643ea87ff0442327407442218946293a074c51909060e0c26783552a8a08842eb40878482031c2bd80a30152085c03b808706321a541b380e911e6182a043c08700ef0eac4c6807702ad097613b800a836b01dc06041ad814615ec06380a9042e090411d89bb088206b414d88f9036a0d6418c41b5847626ec2bd81ad053623e412080c7014602a410b898b075a0044a0182530631028e0da80a304ba18b4191425d84ba0f62051d2f909760eb405184a2836b06d41ec43e384824fbc2c841b5840606d2173c0c7007216420dac24126b60b9c0da80db0f3a0dbe06d838101c6067a0d6c1af0f5606b20dac57b10c609040da42e7a6b615ec43193ef019615ec1208507036a5c842c841b5818e02a42e182c7124e06d48b290672382021449042ab8b6607c20f1c0c707fd032e02e803706a64fbc9888322818f4fbc06380f905560b9c0f185d901961814120859306de097c104954086df031c15581e30482164c0658605086604241808209003e254c18684b685cf031c15596e503c60c8c4ba801f01f2115a0f1c0c70556017401b81e28557031c02c80f501de13d42ae422790b6293a063c0c7044e189c5974227841208ec1208227165e07dc0638a6f05564cf408980cb0152170c9f782cd04be26642ec8607001648744e5917e8557032c9f78604844f09041048b2f018e044c10280a9120a032c4cc800b0b8607dc26d82ab083a089a155c9c7221d020e51680831a0109b648d836e844f272c85041b18016071c00340c7965e09044ba85a90122081411382b3019615749fd83851332082400581b10b6615341488133018d06c600385d90a5a071c0d84227965e090415980cb272e16a41c28975081a102c9fd8c4d277e2664470800b000e071c00d41d9a67a18dc00f866c83af18641f141cd855632c20ddc01f0f1613ec028840d070a12641e280590875064e10c82372ae207620bfd0cb05ce59b2012c0251291022e9f785072e42022a0bac21905a6159a082d12f218a06ec8e9408b86ea120a00bc01700a2400a00bc08b020a022c00b8fbb039a12c40c9408b81163ffc1028fbb10f2082400586a70a7e05fa045c4e308123fec0458ff90aa2075c102840d1f7621e480281751c0a17843ed87e50fbe49c43bf878d255a4a8c00581f71fbe275429f931d183259b42e1869905a60564290826b063240041e7824c83af022c7fc85511f56103499090050fbe4ab496381d70015022e0868fab002e009499087e50f1a103480282271f764a8c0454227821a04120c9cfab1f7604640c941d783ea005a082c1f3002d022e0fa800a802f041480280171fbe3eac01284e326421f7c045800b04063eec0e68139827259b2082cfdf1f561e04031855302f20094271856f2642267c95481d719061f6c3ef815d020a49c4956808b023e56042e4876f0136169c3888f250f3e270c2f182270a063cd20e6c19709c63eac13689b30a3a007c80284b11fbe064c0e687950f3e12cc2d3887313e512ce4969580896307d436e800a84db3eac2588fbb133a3f7c0fa800b115220ac1368fff081a4012258c02503e624847ef406f91ee01ba216c2c9046e23aa161c64b2db2204421c42999aea205c6c1421f83ca0b1c00282c3043e1c7c4ec4295adca4bdc6a1973b058e34d46998c6905aa11b4afa8d2c83cb33d421683ef096234142598d0d0c4a10b49f78d0b052a13cc2808cad176a07940708c2b139e169c14c4501885a13cc0728013a70e1bcc009816d0af913ce21693ef0ab512ceb72842c896333d4216829527de122c52d8d0a885b33d414a842d1a11128e03b8888885b23441ba856487c727c405d971d085a28721e8c3e318c60f441f58c610bde316a17ac42505e90f8e9f78c6118b20f441f383eb18ba0dd4631426186b2150a05dc3e30176098430c80bb115e1a1c3428579089d02ee04c80a90175127638c89e6893301442ef447b8152297a182c5b3060910f621e8500802b13bc00a4471815229da172c6ef05c901ae1ba806a88d727c4361444b815254a2037c2cf00dd0af62b782bc802f044c00b442f81521a4a20ac0a908d5))) (q (ReplayFast.packedGroup 6 0x1dc06380a900222064151800f092608ec382400f8476004412093ef004a002440c829b0566003c17d947506c600cc3928319084a298c0a484bf041500ce1b1800f00220904012947500ee002440c829b05660bec9f780c7015225e4263955b042600fc2d7803306321094531813d247a0d1c1054033801200441b18819004a0a8c0354011848200945008025047651d40088c41001e0bec00493ef00ee031c054836f078a26dca2d846104150046012800900ee031c05497350a1e08ec96b9475002205544e240258066036c9f784330066003c01c8025055601dc05480c709cd00960fa8024807309040048bf8804b02a40848899018e170c012862880670904019800f00ee031c0548039007a175435883c4807b1c94019807700122064b9a86f90b2a11da01cc00910324fbc019817101ca5cd428e82b3001e0bec03b80c70152170c18c80830072239c1df83c5078e16cc1c3839508c200f4310850b0c820a7c23b945301b2109426b80ff02920f849608515069e1f7440083ed00fa01cc3e887d510d21f2c4d393eb1aa101f64768cf9093a33fa01ec009103200cc00780e50632239c24940398012206400793ef01ca00cc18c88e702e2147415982fb0b2617640c5871b06621f4443486230ca900ce0078203007200cc0078009103207d4159824127de05c407285070562092401e84fd018e225c054902900ee170c15e9291109249c474382d312de0c6201ed3ef001228b400782fb02622e8416c8bcd2c5a02c43e88e2d010500e6004881900ee003c9df80a92d22039428382b103ea090401982b327de031c2e186d9080e0c6421582d311c240a444b896109f900ce257823b001e002440c80f30a0e0ac401983f5016900ce12080fb00ee02a4518883d111217c418c84ed0229003e01c85b303e201f403b80390b661164263873300662664003803d018e5a1c0058589001d00e603e8363007a01dc06380a9042e00e44fc83fa8073031c01e80a9042e09049f7852d006601f403b89992d0e12bc53540338066022c01e8077018e02a41df80390476281c10b4039807a02a403e84f900ee031c1df85b3072e153422893f6806701f42838039001201dc06380a9013a28dc14480330b660f849fb80ed05ba0f12019c00900fa02749f78077018e02a42ec825f0a5a0b14302803307661ccc2c9830b078a26dc23081f88067002403e809d0b6a00ca04ec0a100ed022e03e8039001201dc14d82a50116027411d8033014310bc22c403380ee031c0548a371dd600cc96b409d8a0e002403b80c7015216cc22c8a3705120f841e282dd0fd5022e3ce809d27de022c12f409d80fa11c401c829b00124fbc3ce8241011617642c995410c09022e2d9854c80fb01f43ce80770152031c004807d0a1a4eec1df83870bb6175401e803927de085c120823b29f6148c04580db0566224c4cc800b013a028414f899908ba036405f905e81430e9466b409d8c820e947a3408b801201f428680c7007a090401c94d3258212d4050932280fb00242ea80770152031c1df803d042e01f4b9a854d138900f69ad803d272e11c201ed3970212002412093ef1332001c03b80a9018e0f14230803d011e0f34492864b0ea100f600493ef010604244cc800b00ee02a406383bf070e26dc22e80bf0ea2181c1e940398012206401c800910324fbc03b80c70152022c01e84af013a0904296823b042e532c4a983bf078a283c92c8998807b028c045800910324fbc03b803d06ee263c29683b308b225ec39986050616164a01ec08b001220649f78077018e02a47e3852d0b66131c22c87332d5e281401e40a3a7de097c04ec0091032022c03b84c70e665abc2d9845906ee26641ce408b801220649f7950b003e31d412f85b306ee02da01cc10904760652004c241001200e420a40878d46311c1b6860880d70ee403b40398b5e16c40048447089500262ea8009018e00e403580da8013002453681ef09920c6403b80c7015229a41df807d26b6078a035c72b04760762004c5b3001201ac06983e080d716cc3958077098e02a406383bf072e105c26080090992123c298853703de10c47ce80f70ef100263958077098e007c29b87a500120e5c0354077a7de021c04580772b860272045d3ef00ee022c04ec7490645022e31380878482028c283808b27de05c405480c700ee24ac0f2808706ea142402c8591090654645c187d10faa203c3dc87cb06f60d54006834b0fb61f8493988051026032c9bc85d72c5606ac44582531aca35b43078cc71afa0274070940b137e32cc21140cb8a0e07941ba841126ba4c8c2fe9423086a0fcc02f849701960f9c0e886ed2bb6077c0fd82610489032e6b181070889028e043837501164fbc17381e50a7a120c38d81712a321f44434851d2a5a1464025880901521e5c0e780eb001a175c0d58d6d0c4a195403b8c190c0e016401381970b862e4c03c8864811723ec043c077010e0e3426a4077814601dc11d8a6f011601dc1ba80868147022c03b83750196028c06d80e3075e27d44a340a380ee131c03b8375075e1cac3998725033e0bba045c0770b66022c20a80a281bf052421240a3811601dc15980a3048208ec1ba83af17b616cc1298507019634bc1d08a67128e1534a11845313dd028e03b808b06ea032c2d980c7272e090412982030886) (q (ReplayFast.packedGroup 6 0x15cc1da871701c61a8c9ac81cf07a21bf40268111846e0c4a071c7170b96171c329880710da04ac4148344807b038c028806b029626ac071814b036a01ac01e810986c255ec01fca4f06f900f601f83eb01c632540358717039e041c01e8081865601441dd83bf126a118404089b519e100f664a8051070e049c64f803d28b500fe07181b500d60f441f58c8f192a052c02881cf02ba041c01f80a5020a312411b80e10eda306a082ca4f2531038e2f780e325ee0f42071c32b07d2350c6428c6918f20b1c221848b1d4631ec3ea877501c65cec230846d024226fc63e40e398d25b940478d43190a0b1c195844307d231e42458c7b1d461f4443487d50f9618943e681630636038c12b83ef18f9038e2e585c70e1d02b618b80ba80e3068c017874e80230044084405fa5ee031a004c01113e2016407780f50012433c702966d18321f6c938807123de09e48cb89cd0aea00c402f84f523aa03048b990711132156480c817503b501c64f880110012433c70287db24e603bc07a840b23b615d4018840d23aa45cc4d291e68013138c008800906961f6c939805900e203d4077855d0aea1034205805f218a22c4ba1407180e2138c1a587df255a002400880592b0e16ac862407180120044868800d0d46430405680710cde1b8c047407180b227c404b820900e102b6008800921a21a8486584e306961f84409800d0c0e02b41bc90c32662102486340ada1a21a8c86084e306961f7c95690cd03ea124484f400981ea03bc02c800d004e38143f088130aba15d401884f52d5a3064b3694ff256a0024060866f015a10e424a80e3092a27c41cc80da818327c41df8096815b149c463400981ea03bc02c855d09ea27c42ba8027002200c4b5692b52cda017c70287db100a49cc938840b081a0fdc04b82c7015a06cc00480c10b6e09ac2b382192afe45a48b7915d1b1e45aa004c69907ea0a240048a36815b05fc08284672e85002607a840d2e120022008d397002100c602c8078802308144f88011006101c62d583be806303e410181f304964be425c805900e2025c33789f101ea00c437887010e7a0d0c063812903be1934147808f1a1a0b1c0fc89bd022257e4a2e8298806303d407780590b56157410181f304964be425c8097055a02b4068820306f608043c4803117da1e4a100d3231c5610242508212815b02ac056820102a9092e1028a4f108e4be420284b9097a17cc9508269031a0a244454225a112129c2104143812225520a0c141003101d60a180751ab1075e10c80c683a7050c97b8d5881fb0b3471180e5140203f20a1c2db01e70fac00240eb8a4e090a012c02513e25b9407d80f30286303c30c81d701761b143d6866d0a7618c4214819104c603ac620414381f600641f584d10449009600c89f12dca03ec0128bd307d60d32012c171003203cc356802504c20c349e587d503a6050c9ec80c68287092c186801927961f543e587750fae0c6c3888143180a048433e942d0692596c20f860c83a70c3400c83eb13561bf40e9426180322c7c1f5837e8377172c0024009801206ea10fc009043d097e00484dc84b700242ce425980120bb20d4c0090351094e004854e84a30024309413b801204ea002c009000900c60048030849b0024227421580120852034c00900d10916004828a81ab002406a4241801216ea04bc009012d08ee00485e68033002400c422180121792109c0090931083e004847c841700242b4405b8012016a100c0090b99024e0048092809f002402741fb80120bca0fcc009142107a6004858283c70024b6041df801215da0ecc00905f105a60048168819b002406641d5801215b20e8c00906b5073e0048560836b00242af41ad80120ce20d5c0090b8906760048544833300241ae4195801214120c7c00909fd062e004820e82fb00245064155801213ea0a5c00903d104c60048b8e825b002427241158012093207dc009055d03ce004846e81db00246cd40eb80125b8a074c0090f15038e00483f881b700241f240d980124d8a069c0090a81032e0048546818f002412d40bd80121cda05bc009167502d60048c4a8163002462940a980123072051c00904a102860048c90813b002464d409580120802045c0091945021e0048ccc8107002461d407d8012320203bc009192d01ce99087df255a1f943b087db24e213843c089f31d0e3a3c2e480bd1e4901b6004889c80bb0024096403d8412000a00ac00914e9000e0048051017608140fb803d000611fc3b380950f7e01b402e88cf081a0e7c2c18073002a4d8a039c073124e25ea039c401021501ae004854880bb000c23f85a880af287c2ae400380ae014436b801f0c2a1874a268511007a07dc05d85a901ee02442ae805d046e1ca431e8985253205f45a081150006146a02ec00904b6359c16840578012014436b801f289a144401e81f701760814467825b08164c6c385949f2ac24fe465886a507020da40a5403f801213aa01ec8a1007a0244527403d8012350c02880bb00ba0c041c58547006e29d4004874308fe187430a851100ae1ca42c14039a72e1b5a019c275031d0096004801907520fac5fe4011804a0efa004c0770152002406383bf002200941c24011802201dc0548009018e0efc11d8b3f01b6009602c85aa8023189c004400f810e40a2004c0250012) (ReplayFast.packedGroup 6 0x4bdc0a080fa81070dcc00896c680bf0d5c020403f81060284063805f00ba0cdc01e80a52b8600fa061d5a7081a003a01fcb270186001c181830f184a00fc03a40c39866149c00240a5810603e4041805d018e05ac164805f07824bdc99e801f007a0cdc02880a101e24d6c0a1874301c20884096818f061e1f0a04dc0f103c6030c052855c8107031c018803d0106007c050809b0192033c00480ca8193010448181f10429026e06380310106026c97b8041185e03cc146409b818e014400f935b120a4cf40508fdb007a033c08a887918ea09a41a781f504120a4c3ed95ad18ed020e063816b0106026ca65931b0bd1026e050803d0192033c06396f1013604444858c21186a04bc612411180120e1204dc0c72de202845948c4318660c3c004809b1f8e080cb5340cf858a0adc61140c9818e0144050872f165a0f3c99381f50406258c20d889926421f6c93895810173108411281c5036e445a041c0c7006303940b59299055237c4018888b02a21bc41888342806300440b58a010172051c01880c909ea116a02fc3070106017c1f58c388143031c05092f7172d028605083908083010409080ce80830484020837c808b031c05a814929110106091935b003e240c02d8b2d018e27c4020804505c21bfc0c189cd24ca3e845bf404582222732020c0470082011405a81048247007c9ad808e8243007c04b803d002227c402c80f501de16ac1df820909ea273492240cf86fa4c6c6208535003e240c0678c412dca0bfc0aa80c7277e191c34140cf803e240c02d85350a760d943c980cf02421c8c05684630dfe07f406341218d5a016cb7280e112960e8c0a984812c0e1092067c9f1019d036e06d931b042a093409083cf02d607d49ed84128243036c126821518820484711801f277e240c2048b0307c1048606d96e5020707d408b40db81960bec1be850d03a2135c25e8121024e0bfc10781d501b6055409681712c5a1f543ba801705f64efc230811f0246040c381412786fa074425e84f109de048401e931b06c20d94093831706224a641359733027e05644d4811904125b641f8823e824f0df41b280c7143216fc7828043151e0b9405e8145054e1092090d31b1a864bdc9c1938706321d7437782f481b3036407684e8822f094c0634111834a031a007c00f2d0d041e1718104811b02342e0410582a20992073c01721a2072cb3640e38152037401e40e18aba293cb4640cf814a293c02880a506fa0d942ae404380860362054c0cf015207940ea877d018d033e0548258819b0044180809c816f17bc14a40b59eb2031a058c479052902a62f781e48147210444c40a187d6006204ec2e1018d026e0f5804c811f491401e408b8d3e033a040c4b90986143c289851704561dea03ec5fb03fd01de01d85aa80d700541ca80e8807f1a2ca32403d807a00fc0b6940100f900fe01e803e80b74c9c00f96f4807f023c05a831f0102022c38c8645029606d403580a300a226ac03b80b7014a00fc05080cd13a6038404e809b020e016a01fc361007d027623280a3247e026c7a180a9046e0f42047c08101161c64322814b036a01ac02889ab2d7a01dc05b80a5019a53d441687d7020a038c1e8408b813a023c0458b2d07a1022e04e808f0176022c058830d016d02c6047809d0176022c0a5806b0102014409093c4813b06d40358111013a0ad4047409d8102039c1e8872105f6028c3668111062a02c405b80e707a2052c0da806b010201444148775013a125c784945a8223039c17d814b00d60204051816500a2022c088811702431f544d580b70dfa01da08bc20b07a1044604580e707a20bec0a581b500d6028c04086ad278a02843ea88290eea02dc18c846913be04844df930b00ed039e0a581b500d60204188831704be039c04781098e5e0b3c08b40e7829606d40408645019a039c7158361279e0f5c2a64107846e02a2071ce790031027638c94f505ae01da040c03d013901360048016807b013407183eb029604441ef8c1b0136169c01e808f036a0424647808100d6014415a89ab193e3254388867b039e05740838489189202941658e73167e1c52088c03d011e020439780e3029606d40358397059e0602040c0e3009a0fac028806b036a052c4d58c95007a023c15a8c9f07a21c7c0e78127020e0e1c04040e3807a5b94047404d807a023c026803d011e038c4f8806b02960ed415a89ab07aa0774088872f07a2073c29487d88223052c03580e3007a023c08b82b30221045e51c83f50302132c0c84111807a023c071806b02961ab41de82b507aa27c44d581dd0cf60ed438e82cf059a0f441e5831b02ce0cd431787d50f9a1f2c41881cf0a52171c12b41099cb6053c9e940e3807a023c0da804dac0a08e201ec04d0bde00f411c404d80d606d40a58109007a0144035814b135607741da804d08ca073a026c05100d6013449a838708fe00f41de86250c8a15cc0a589ab03ba0ed407185cb0222209c4118869102a194ca4585ff07ba1d0c27b82fb26b20f42088c117039d038e0289236809b00f41de86250c8a15cc028806b029626ac0ee83b507aa19ec02680e30b4e0c4c1ef8387039e05bc4ef40e380a201ac0a589ab095207741ea867b076a073c0b08487129a0c840888528809b00f4028806b029626ac0ee83d50cf612a41de86250c8a)))) (q (q (ReplayFast.packedGroup 6 0x2b4b36409f83ea027c0658185047602f41b88bf71f39027e0c281f5047602f41b880bf066e02a417d82b3000a55343e788530faa1f2c00683c5077e11841c3809f00ea001438f82fb06320a8422e83eb0182526c226813d0bfe285421240c196c64fb46a640bf83ea061411d80bd06e20cdc00682d104da3d1c32085bf05f6001401e83c5077e248c23086b1070e11741b583eb149a01d46ab8607021d02f60c281f5047617bc05e40b5801a00dc0c28a45038e02d205ed49301d102e6ac09170816b00341cd4097806e002c13d8016812b09d48ca408d9a86282c24f4033801a0a04019406d8de21bcc0f6817280474a642f4400d807a023400f8095001a00dc0c2966d012e032c08a80b5045201b4287875918ea218c021845b057e008c04884810fea09f205ac08d2cda025c08a80cb007a007c04a800d006e061405a82eb01ee09a405982c908b616a4a00870b0006024c11087c2812f023404a800d165a02e404b808d001a02540c2803d003e00dc020805b057209a43ac931b0f7502e600680bb011a2cb401e80a90582007c04a80b50cce0bac0598e23270e0214385884d02e2103c07f8093065a11843ea93d5025902d601b818511020a0408c40978ba254ac48084850355023601e808d012a003401b8237015259b404b92e91cbe02ec056830906160e045b440ad806e06c204bc08d012a08dcb36803d030e02a404c800d006e0614b43902907260c2c2f88d852c6a13f2046c095001a00dc0c28237015200f4028809724a655840f09227042e1034001931b047a063417b85f713624c9c04880dd0fea023204bc03d015200dc0c2866f01ba005c04b897b0502072a04bc10b2636100479d8884812b025401b80c7012e017408a929904d1025e04a80c704ce00f40068097015a0b2492940ad806e0e4cb364097806e0614b43966c812b00340638095165a04540188268812b061401b81bf050e0282042c21d02ad01f608a80410315003601b800d129e168c19b80c703ea01f4134884d2c1e0b44262932302ae4bac119843d03de1cb41c0811680fb003419b80c700fa021408a80f7043a28c2042c00d0536388a03ec037070a00f4028800d05660bec1248337015201a43e887b3050a17fc0c284f9018e0a6c14e81f50b46253c07b870b043a1bcc16f814d07b61b3c07f807d00ff118410f400d801a0c4411b803104c9003610480a9001a494c1348265098a12f418a807f010a01040694085830a00dc068808480ff00f40288185006e0ae433780dd000a01d40738607017e090a006c0c7015200dc0fa8209007a014417d8249001a0254020811501ba09ac03483150fa21ecc14280a3012e01fa051c037002e009c0c2966d111a3f6c0398c76812b003401b80da801b00dc1c2800d0be256442ff803d018e02a40fa82fb0492001438f8095045e08c420c815b06661f443d982850582067c19381fa812b00dc09c40859f8e59b2006c037070a00dc01e80a90cde037400680c7010a08c403f82a7012a0c5404bc23d0179025693283190d62103a042c037030a3f1cacc823d2cf900ee07a855d10d600ec08340258142009203cc0f9041206fc0fb8a01018e16f43854077ade208dc48580311465016614a8014808b012c50080f501f21eb430b932701fa19bc929806b00b201144834059884a0c640a480b4806f00dcb36404b81f201ba01bc03701f2012c02c806f80a212bc07a806f052d016602584af00b2031c07c8037030a01e46a180510e1201dc0fa8081828e1c2c0588a7c80f3014402584af00b2031c07c8037030a09140a3870912a62864074407785c2254a025c05901f202a4025804d0582306202cc0f900b201440c280770a3a12bc0a381bb113101de02c84af007a05ac0288037052e051c1a981bf029204dcb07806f00ee06dc0404077801a46548e482790fc647b420591d880df12bc04b801f019605f449c890303e1016601b803d01f2012c02681c5036e09ec13f806f04e201640b5805101de01dc0408575020a01e406082d322ae41449549116810309c434f801f224d01de19e8051111e07d403b89a11492458483091b10432562203bc237091901be0288b2d119e001c2f58097229201dc1df4037806e02140258227009901a6196954d00d100de07c8209037e3adc01b8301010a061406381e9041a1bcc2df80950196028c44c806f0101028e3d080e8812b031c1808eb7006e07a42df8214810b0714042820912d6001a042c2b3010a007c0208115030a025411b8209006231d401e4095930e02a2042c75b01090206025804d07160204042c0cb042a524c1e780c6810315bc89b91c9000a1e3c1e383c901d21ff40d0816d023501be02581c5009a06ea035d2f70331017e11b803e80ab017c008820905f601ac06481f50172018c01e92f700a25a4402a835e80d71cbc01d884080bf1cbc11b82031f8e19ac7398081035d015618880ad0e5e0144104833b00aa266c074806f077e01ac1fa87790b9d015611b803f015a1cbc00480551ce619bc33882b7012a0c742ff8621048e088c2d3871d08d2280a02ac051046e00240088059014200f401880cf056e532c397805f01461ae49938b2d083601540fa95ff010a02e4084892107d63302067c03d00620b1415b8ccb07d6021a05fc017017e25b2064c1010835029623f80148143) (q (ReplayFast.packedGroup 6 0x74c97c84bb002a03c423983bf02860ec42ae83f50092015c01982d3004e0662007c02b2b86004c00780a5066e570c02c80030789003e00982cf059200acae18337007a074c01b802d08121034213800f033100b6006802d117a0c3c5588169097e440201bc00d000a074c019800721b207641f5858080670c3c1288b62805b003400390db03b211a40b4402b987a004a014c3c50029004e01680132b86031c04280b703e600a402782cd022d00a607f939700721d0c03f4013801a00a401695c3000a004c05d80328027570c01e80c7009e086401b8047018a004a014c00d005a570c24a8d4301625c44002899900ea436486f800700165a4471882c3004215c401587db0fca4384053809d03ee49c43aa8a370a4e42840148052809f00144cc800703b206641f580ea808f031c001861a806f000c04e40339332019c86f402d801a0becae1803d056602a4063820900d207d43e887b301e20a0c042821d049200b4019874704a500ce06380b12e220174168402d8aba163403d83191a86230c00a402b801a001c005908f03820d42013c00715ba020c954863a80275a1c00580210025008e054830b061204c41fe8b4d0cae2de200cc00d21be428409a90d480270034003800b00e2423a006c051007a004c00681850032007c922808b041207d4013966d047e034c03593210aa61f6c95a92710d32064c0114019acda00f4009800d017a00641048097012a001a00cc013005607d40098037030a0aec01e80bd1f8e008c10c823701520b048f580bf22e1004e01e80130032003401b8185005a16a410b8047022600cc12e81b90ee208a404e92992679011e00c80ad006609d40c285a9042e06240068037008e08dc59682c90181011e05682750066061410b8189001a00dc05480c70e120bf418482e103c2186402780c91fdd00b60368337018e03dc0788047011a5b94016408d8cce197c19b822f04b607bc174845f027500b600c802c808f03c407b8337018e07d400682d101b212e40238d43063202340d3858d051d023618c943511ce037a023c0cb066e0b4406381f5011a08bc12d80430546011a046c00d006e28647a39435015e1842036c06d066e031c10c80a903ea082417d8013056601a43e887b9011a0cdc06382190412061c0c482d101c208bc12d82a3034e055c2c686a880db004c19b80c7043202a40fa820905f60acc03487d10f7201b4046c00d26aa061c0c482b3003200dc070819719620e0445c8d2b293232d2036c33705a20acc05482fb00d21f543ba80370032004c05a818509f2031c10c81f50412061c0c4800d058e03840af822f0352069c0ab80ff023e1184207858d00ba5adc18c8585080628f44a3405d9a860c6424f808d00da069c2c6402d94320552009c01901e2016407d801303290066006805d04120614016801900ba0824051966d001a00dc0c2803d013e044c29d803304ba06e43b880f70711028eb36805d0122082400c800d006e061401e80d1022600cc12e81b90ee210b42ae8c57018d0176006818500ba00b402e80190146010401280b9183102fe3a9812481470174b36803d003207d40358023046e00340c2877d0146007c021808b047e55cc06940a3801a00dc1c093810399008e01180c680d700dc0c2811904f209fc051405d8032003401b8185007a59b4072805d05c201ac0898033019e097202ec05d017d03960fa80bf048202fc04f801903ea061411d853b0cbe003415a889b054212140f781e7074e55b41e140e1806e061427e902909a6225a05fd66d007a003401b8185017e0344089803304ba06e43b8850f05c206bc94c809c81a3570c00c40bf801a06140fa833704760b4404f80d9097203dc05f8043034e0a3c061c58d063102fe0fa818504760cdc16880e5001a0874a1a409f803201ae01b8384808f06b41744019801a061404f8209003200b6047801f005700340c28037007a038404b4019813e00ac1678209017600f400c8091001a00dc0c280c7133202b4005811303721dc40999493042900ae04f8209003207dc00680cb015a03dc0158341046e003406580ad005600f405f8187006e0614164802d146e01d40d780c2805b00dc0c28699168213f4b1a9028805700f44cc936d0189006600c802b05b20facb728be2805700f4159806b05b22c6c0ae80cb003207dc104800d006e02a4063830900d20fa400580070faa2f7426f949301665404023802b005a09bc08e8bc0813f027c0068037030a00f4068808f012e007c070d66d12f602f404ac1c30129034601b803d013e00340c281f5000a59b406886450172007c34f808b047e1d8c09287e50fc21d8440980d312fe0fac21c40d3801a1a7c8ba827922b902e605e818903ea00dc0138185057601541a780a9018e1f6c160821924e202e2068c03d017a06240fa8037004e06140658fc705760d3c3ed927101a208dc011c037263605ac01140d18196031c0cf8219017302e48f540bd806e07140e38016813f027c0068037030a00f405e8113078200cc12e809d2cda033e0dc8770817b027c06780bb00ea061410b805d046e0784a6280bc819f00f40c2809f042e032cb4880cf046e078406280bc819f031c01e80cb017e003401b82c92cda02b413a80c1818203242668fee8193003420e81c7224d030606384a5146e06ba05fc033017b) (ReplayFast.packedGroup 5 0x4ad42a9806680171454482804d00d6013c0388067076e015c0bc92a900e6018c3f2802f049d000e101803d004a000402089f1002a01ac00f81f504122254009400181f200041ab802526b60034005803d004a000419b8113085a4bdc076805f13e2000c00d856b025a063c0ce830f0059002e01289f1001a000419b805f085a03b410b801b0015003601e802501da00944f881130b52000419b805f042e0bac19f80f1015e27fc53192f709021fd4372400b8ad6213a000c0f9004a009c4f88023005600040fb81d7022611ac9ad80ad014e024c006800b021a008400c4001805600f40128113004e008c23586450152075c9ad82b313e2085c28a80b105d60234005801d005a014c034905f0066035c0f796d902ee00bc3ea85e3006e19d43ed87cb199222ac03086a100020194224402b804a008c29d8535004e4d6c4f8809d04b616a40f78091090a10c407b802b086d008e01281d7004e00f407b82d126b603c4059802b007207dc05685a90226000ca008023033a00b201cc9f1004a009c01e80f705a24d6c0eb80f1016600ac0898905042e0bac12e8cd70fe6008c02980ab05e100ae0eb80390ab9009e0138209004a197c17d82b3007a02a403487d10f660174124853b26b600ac1d381d7010a03dc0ab804700fe286c204849b2e12084a015c53b0a6a197c0cd81ef090a0c62013c2fb056600f401280a900d21f443d9805d0492075c0fa8f4901ee036407884b9004e027c041808b0ab9009e0eb8043016a00e40614025804e00acae18b2d00aa0092015c3852b86009c014c009007a017c01880a1058a0adc10d808725ee0fac6654027804e27c4007802b005200f2015c9f1005500fe124805c804f27c40134023804600fa018c21900610206040803e8037086404d400d801a006a05ac28f007d02ce292803e81631c2401f40af84320ca2056c0b3007d02ae0068c6c814f1c2c01f40a584321552051c2190bd1027ea1a803e812f21c401f4095846a00fa046c22d007d022e057803e810b08cc01f4083815600fa03fc5b9007d01ee00690cc80e30034819406d801a4302035c00d219d019e006909e80bb00341414059801a422202bc00d2119014e006908e809f0034868404983c200fa023c5bf007d00e60d3803e806f003486b4033801a42ca016c00d21c1007600690de800f419c00e906722ca001c8e0958109b24a9a015c00f022100a605482c10049009e01e8385001e002400ac0dd0151004e00680a9018e037410c90cf213e40ccac09295076d003e07c8013001e0cdc00a95c3272e1b5c6a180a4802b003c0f98013007a570c19b833f040a0b24487802b0052))) (q (ReplayFast.packedGroup 4 0x1bc0a38617014d002e000805100122cb406681d70176000c03c800b00de02c44a9400b8012000403c8044801300040058d43007a000c004890b00be00c49eb89ae8013000400484af0016350c01e8003033e075c532806d03ea0202005c001019600f4001800b037e067c054807b00da0c240b4400b83ea08240008009095e0014065803d000603d40778245028e00ec1a993670016242c03b88cd04aa23141f5843f0b01002e028819f063201ac0388e8500cd0026004800101950026000800500060144005819f0011002e001931b00024a6403b805f02d6028c7e3400980f6172c035400381f20264007935b0132003c00080cb059a0f0401e80a90636191400f818b0566241400180bb166a09a412e8021000a299403a954d0e3e007401680330d36180c3e685712afa05ec01a87db0b421dfc31588308007000c04c800f0002032c16683c10205000e000809901aa003a000c025000201040018029004a007c01e8001004a4d6c03e800300be00240188c748013000c02f803d000200949ad807d062207d4104826b052605640128515007a000c00089f1014a028408c8fdb001606f4139807300b1000e01280010082000c0718008800700949ad803d00060004012801f011e01044f880a9002a01f40eb806b00da09ac18588790092) (q (ReplayFast.packedGroup 3 0x17c363803100123114162859e80172cb405482c103320c9c48e400983920662002c003000200f4004800b000a350c396816d064a4bdc02d931b14ca075c4698785084a025c51f8088800b002c000800900060014596819901b60152002c009007a000c00080a9000a02ec5328199058201b2002c00b001200f40fa82fb03ae02a400080050006016c98d8c4102e24f243e887b3001a18643d6890302760252006c2fb0152066421282c1007d002e00480030002002c0fa800d01aa350c396832525ee185c02d87850422075c06f8094801b00040048003041200340cc804b00a900360eb81f50412000425780090006) (ReplayFast.packedGroup 2 0x8003000a080c103820503e60024006803d037e032c00880170152075c003830902d247ac837800b22e100360028203000600240f98205040e000405d8b2d00ea00f4008801701520c2c83391c1122e4592005c0112d2a005a004c005040600440018001007a4d6c00580152de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40676 : (runProg 6 (evenMask 217) (s40676,get4 s40676 0) p40676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h40 h74 h76 h84 h86 h88 h98 h104 h106 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z6826,(R u1 Z4 1)⟩,⟨(R u86 Z1111 86),(R Z4580 u36 36),Z7709,(R u86 Z1111 86)⟩,⟨(R u106 Z2112 106),(R Z5301 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2969,Z6035,Z2969,Z2969⟩⟩,⟨⟨Z247,Z3881,(R Z7028 u108 108),Z247⟩,⟨Z1306,(R Z4765 u78 78),Z1306,Z1306⟩,⟨(R Z2398 u78 78),(R (R Z5556 u38 38) u90 90),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u63 Z3138 63),Z6232,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4186 u78 78),Z7287,(R u15 Z619 15)⟩,⟨Z1504,Z4881,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z5716 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3257 127),(R Z6473 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4430 u36 36),Z7460,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5179 u78 78),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u86 Z2783 86),(R Z5815 u38 38),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3467,(R Z6683 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3756,(R Z6875 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1150 u24 24),(R Z4616 u38 38),Z7775,(R Z1150 u24 24)⟩,⟨Z2209,(R Z5433 u36 36),Z2209,Z2209⟩,⟨Z3018,Z6080,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4000,Z7191,(R u15 Z320 15)⟩,⟨Z1375,Z4802,Z1375,Z1375⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5584 u90 90),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3194,Z6282,Z3194,Z3194⟩⟩,⟨⟨Z695,(R Z4244 u84 84),Z7324,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5070 u78 78) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,Z5748,Z2654,Z2654⟩,⟨(R u63 Z3274 63),(R Z6515 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z936,Z4468,Z7586,Z936⟩,⟨Z1911,(R (R (R Z5225 u36 36) u84 84) u90 90),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z5857,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3539,Z6711,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,Z6916,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4682,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2313,Z5504,Z2313,Z2313⟩,⟨(R u127 Z3063 127),Z6171,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4040,Z7227,(R u40 Z368 40)⟩,⟨Z1405,(R Z4828 u36 36),Z1405,Z1405⟩,⟨(R u113 Z2529 113),(R Z5621 u38 38),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3216,(R Z6330 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),Z4340,(R Z7348 u108 108),(R u79 Z744 79)⟩,⟨(R u88 Z1650 88),(R Z5127 u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2695 u84 84),(R Z5767 u36 36),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3322,Z6590,Z3322,Z3322⟩⟩,⟨⟨Z980,Z4510,Z7641,Z980⟩,⟨(R Z1974 u104 104),(R (R Z5248 u36 36) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2855,Z5962,Z2855,Z2855⟩,⟨Z3591,Z6756,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,Z6968,(R u1 Z199 1)⟩,⟨Z1260,Z4716,Z1260,Z1260⟩,⟨Z2348,(R Z5538 u90 90),Z2348,Z2348⟩,⟨Z3108,Z6211,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R Z4148 u78 78),Z7247,(R u15 Z531 15)⟩,⟨Z1478,(R (R Z4859 u36 36) u38 38),Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z5676 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),(R Z6430 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4392 u90 90),Z7420,(R u15 Z762 15)⟩,⟨Z1796,(R (R Z5152 u36 36) u78 78),Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R Z5790 u38 38),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3380,(R Z6655 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u86 Z1051 86),Z4546,(R Z7680 u108 108),(R u86 Z1051 86)⟩,⟨(R Z2028 u104 104),(R (R Z5272 u36 36) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z5998,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3637,Z6782,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,Z6831,(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4588 u36 36),Z7722,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5305 u84 84),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z2983,Z6042,Z2983,Z2983⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3885,Z7173,(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R Z4772 u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6244,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4202 u84 84),Z7292,(R u15 Z630 15)⟩,⟨Z1512,Z4894,Z1512,Z1512⟩,⟨(R u113 Z2621 113),(R Z5721 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3261 127),Z6480,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z879,Z4438,Z7488,Z879⟩,⟨Z1885,(R Z5187 u78 78),Z1885,Z1885⟩,⟨Z2790,Z5825,Z2790,Z2790⟩,⟨Z3493,(R Z6688 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z6881,Z88⟩,⟨(R u88 Z1156 88),Z4634,Z7796,(R u88 Z1156 88)⟩,⟨(R Z2237 u108 108),(R Z5454 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3031 63),Z6086,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4010 u36 36),(R Z7197 u108 108),(R u79 Z335 79)⟩,⟨Z1388,(R Z4814 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z5597,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,Z6290,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),(R Z4252 u84 84),Z7330,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5100 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z5753 u36 36) u38 38),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3294 127),Z6520,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z961,(R Z4476 u36 36),Z7622,Z961⟩,⟨Z1918,(R (R Z5230 u84 84) u90 90),Z1918,Z1918⟩,⟨(R u63 Z2821 63),Z5865,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3553,Z6718,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z6921,Z139⟩,⟨Z1235,Z4690,Z1235,Z1235⟩,⟨Z2319,(R Z5517 u90 90),Z2319,Z2319⟩,⟨Z3083,Z6182,Z3083,Z3083⟩⟩,⟨⟨(R u88 Z391 88),Z4048,(R Z7233 u108 108),(R u88 Z391 88)⟩,⟨(R u76 Z1426 76),Z4836,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2533 113),Z5641,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3221,Z6340,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),Z4356,Z7352,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5135 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u84 84),(R Z5777 u36 36),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3326,Z6596,Z3326,Z3326⟩⟩,⟨⟨Z990,(R Z4518 u38 38),Z7657,Z990⟩,⟨(R u40 Z1978 40),(R Z5256 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2870,Z5968,Z2870,Z2870⟩,⟨Z3596,Z6762,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,Z6973,(R u1 Z213 1)⟩,⟨(R (R Z1285 u73 73) u90 90),Z4724,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2364,(R (R (R Z5542 u36 36) u38 38) u90 90),Z2364,Z2364⟩,⟨(R Z3118 u108 108),(R Z6216 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4156 u38 38) u78 78),Z7263,(R u79 Z555 79)⟩,⟨Z1483,(R Z4864 u36 36),Z1483,Z1483⟩,⟨(R u49 Z2550 49),Z5694,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3242 63),Z6440,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4406 u90 90),Z7426,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1800,(R (R Z5156 u36 36) u78 78),Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R Z5794 u38 38),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3397,Z6664,Z3397,Z3397⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z4554 u36 36) u38 38),Z7684,(R u86 Z1058 86)⟩,⟨(R u40 Z2040 40),(R (R Z5276 u36 36) u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2932 49),(R Z6012 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3644,Z6807,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,Z6837,(R u65 Z24 65)⟩,⟨(R u86 Z1120 86),(R Z4600 u38 38),(R Z7726 u108 108),(R u86 Z1120 86)⟩,⟨Z2189,(R Z5310 u84 84),Z2189,Z2189⟩,⟨Z2992,Z6054,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z283 86),(R Z3978 u78 78),Z7180,(R u86 Z283 86)⟩,⟨Z1357,(R Z4776 u84 84),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5574 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),Z6252,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4216 u36 36) u84 84),Z7299,(R u79 Z659 79)⟩,⟨(R u86 Z1528 86),Z4901,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2632 113),Z5726,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3266 63),Z6488,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z888,Z4452,(R Z7573 u108 108),Z888⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5192 u78 78),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u86 Z2794 86),Z5833,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3505,Z6696,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,Z6904,(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z4642,(R Z7833 u108 108),(R u88 Z1162 88)⟩,⟨Z2248,(R Z5470 u36 36),Z2248,Z2248⟩,⟨(R u127 Z3045 127),Z6092,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,Z7215,(R u79 Z344 79)⟩,⟨Z1393,(R Z4818 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z5606,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z6302,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),Z4322,Z7337,(R u15 Z732 15)⟩,⟨Z1629,(R (R (R Z5105 u36 36) u78 78) u90 90),Z1629,Z1629⟩,⟨Z2678,(R (R Z5758 u36 36) u38 38),Z2678,Z2678⟩,⟨(R u127 Z3298 127),Z6524,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z966 u84 84),Z4490,Z7630,(R Z966 u84 84)⟩,⟨Z1923,(R Z5236 u84 84),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z5871,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3564,Z6728,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3817,Z6929,(R Z164 u36 36)⟩,⟨Z1242,Z4698,Z1242,Z1242⟩,⟨Z2330,(R (R Z5523 u38 38) u90 90),Z2330,Z2330⟩,⟨Z3091,Z6190,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z424 1),(R Z4132 u78 78),Z7237,(R u1 Z424 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4849 u36 36),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2538 113),(R Z5654 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3225,Z6348,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z752 79),Z4364,(R Z7391 u108 108),(R u79 Z752 79)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R Z5139 u38 38) u78 78),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u49 Z2706 49),(R Z5781 u36 36),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3352,(R Z6612 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z1023,Z4530,(R Z7662 u108 108),Z1023⟩,⟨Z2003,(R Z5260 u84 84),Z2003,Z2003⟩,⟨Z2886,Z5980,Z2886,Z2886⟩,⟨Z3616,Z6767,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,Z6980,(R u65 Z226 65)⟩,⟨Z1290,Z4732,Z1290,Z1290⟩,⟨Z2377,(R (R Z5547 u36 36) u90 90),Z2377,Z2377⟩,⟨(R Z3122 u108 108),Z6222,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4170 u78 78),Z7269,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1494,(R Z4868 u38 38),Z1494,Z1494⟩,⟨(R u113 Z2571 113),Z5701,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3249 127),Z6450,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4414 u90 90),Z7431,(R u79 Z794 79)⟩,⟨Z1813,(R (R Z5161 u38 38) u78 78),Z1813,Z1813⟩,⟨Z2755,(R Z5807 u38 38),Z2755,Z2755⟩,⟨Z3452,Z6672,Z3452,Z3452⟩⟩,⟨⟨Z1075,(R Z4566 u36 36),Z7697,Z1075⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5282 u38 38) u84 84),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2947 113),Z6019,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3661,Z6816,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3738,(R Z6858 u108 108),(R u65 Z30 65)⟩,⟨Z1129,(R Z4608 u38 38),Z7730,Z1129⟩,⟨Z2197,(R Z5419 u90 90),Z2197,Z2197⟩,⟨(R u106 Z3003 106),Z6068,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z305 15),Z3992,Z7185,(R u15 Z305 15)⟩,⟨Z1366,(R Z4781 u84 84),Z1366,Z1366⟩,⟨(R u40 Z2471 40),(R Z5579 u90 90),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨Z3177,(R Z6274 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4234 u84 84),Z7305,Z691⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5062 u78 78) u84 84),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2636 113),Z5738,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3270 63),Z6500,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z922,Z4460,Z7577,Z922⟩,⟨Z1901,(R Z5219 u84 84),Z1901,Z1901⟩,⟨(R u86 Z2798 86),Z5853,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3517,Z6704,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,Z6911,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4674,(R Z7845 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z5477 u38 38),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z6098,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4032,(R Z7222 u108 108),(R u40 Z357 40)⟩,⟨Z1398,(R Z4823 u90 90),Z1398,Z1398⟩,⟨(R u113 Z2525 113),(R Z5614 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,Z6314,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z739 15),(R Z4332 u36 36),Z7341,(R u15 Z739 15)⟩,⟨Z1645,(R (R Z5111 u78 78) u90 90),Z1645,Z1645⟩,⟨Z2685,(R Z5763 u36 36),Z2685,Z2685⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩,⟨⟨Z973,Z4500,Z7637,Z973⟩,⟨Z1970,(R Z5243 u84 84),Z1970,Z1970⟩,⟨(R u127 Z2847 127),Z5938,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3575,Z6751,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3829,(R Z6941 u108 108),(R u76 Z176 76)⟩,⟨Z1254,Z4708,Z1254,Z1254⟩,⟨Z2343,(R (R Z5532 u36 36) u90 90),Z2343,Z2343⟩,⟨Z3096,Z6202,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z524 15),(R Z4140 u78 78),(R Z7243 u108 108),(R u15 Z524 15)⟩,⟨Z1465,Z4855,Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z5664 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3229,Z6408,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z757 79),(R Z4378 u90 90),Z7396,(R u79 Z757 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5147 u78 78),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2719 49),(R Z5785 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3372,Z6623,Z3372,Z3372⟩⟩,⟨⟨(R Z1045 u22 22),Z4538,Z7675,(R Z1045 u22 22)⟩,⟨Z2022,(R Z5267 u84 84),Z2022,Z2022⟩,⟨(R u88 Z2900 88),Z5986,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3620,Z6776,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3875,Z6989,(R u65 Z237 65)⟩,⟨Z1297,(R (R Z4758 u36 36) u78 78),Z1297,Z1297⟩,⟨(R u106 Z2385 106),(R (R Z5551 u38 38) u90 90),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3126 63),Z6227,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4178 u78 78),(R Z7283 u108 108),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1499,(R Z4873 u38 38),Z1499,Z1499⟩,⟨(R Z2593 u98 98),(R Z5711 u36 36),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3253 127),Z6462,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4422,Z7440,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1854,(R Z5168 u78 78),Z1854,Z1854⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5811 u38 38),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3460,(R Z6678 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z4574 u36 36),Z7704,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z5289 u84 84),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u113 Z2956 113),Z6024,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3670,Z6821,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z6827,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4582 u36 36),(R Z7718 u108 108),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5302 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2972,Z6036,Z2972,Z2972⟩⟩,⟨⟨Z249,Z3882,(R Z7029 u108 108),Z249⟩,⟨(R Z1309 u10 10),(R Z4767 u78 78),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2401,(R (R Z5557 u38 38) u90 90),Z2401,Z2401⟩,⟨(R u63 Z3140 63),Z6234,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4188 u78 78),Z7289,(R u15 Z620 15)⟩,⟨Z1506,Z4882,Z1506,Z1506⟩,⟨(R u49 Z2609 49),(R Z5717 u38 38),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3258 127),(R Z6474 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4432 u36 36),Z7478,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5181 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2787,(R Z5816 u38 38),Z2787,Z2787⟩,⟨Z3488,(R Z6684 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z6876 u108 108),(R u1 Z41 1)⟩,⟨(R Z1151 u24 24),(R Z4618 u38 38),(R Z7782 u108 108),(R Z1151 u24 24)⟩,⟨Z2215,Z5441,Z2215,Z2215⟩,⟨(R u63 Z3019 63),(R Z6082 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,Z7193,(R u79 Z328 79)⟩,⟨Z1376,(R Z4803 u36 36),Z1376,Z1376⟩,⟨(R Z2503 u108 108),(R Z5585 u90 90),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3195,Z6284,Z3195,Z3195⟩⟩,⟨⟨(R Z696 u10 10),(R Z4246 u84 84),(R Z7327 u108 108),(R Z696 u10 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5071 u78 78) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,Z5749,Z2656,Z2656⟩,⟨(R u127 Z3291 127),(R Z6516 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z940,Z4470,Z7587,Z940⟩,⟨Z1912,(R (R (R Z5226 u38 38) u84 84) u90 90),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z5858,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3540,Z6712,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,Z6917,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4684,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2316,Z5508,Z2316,Z2316⟩,⟨Z3068,Z6172,Z3068,Z3068⟩⟩,⟨⟨(R Z374 u24 24),Z4042,Z7229,(R Z374 u24 24)⟩,⟨Z1407,(R Z4829 u38 38),Z1407,Z1407⟩,⟨(R u113 Z2530 113),(R Z5622 u38 38),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,(R Z6332 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z745 79),Z4346,Z7349,(R u79 Z745 79)⟩,⟨Z1655,(R (R Z5128 u36 36) u78 78),Z1655,Z1655⟩,⟨(R Z2696 u84 84),(R Z5774 u36 36),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨Z984,Z4512,Z7642,Z984⟩,⟨(R Z1975 u98 98),(R Z5252 u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2859,Z5963,Z2859,Z2859⟩,⟨Z3593,(R Z6759 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,Z6969,(R u1 Z200 1)⟩,⟨Z1274,Z4718,Z1274,Z1274⟩,⟨Z2351,(R Z5539 u90 90),Z2351,Z2351⟩,⟨Z3110,Z6212,Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4150 u36 36) u78 78),Z7257,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R Z4860 u36 36),Z1479,Z1479⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5679 u38 38),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3239 63),(R Z6432 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4400 u90 90),Z7422,(R u15 Z766 15)⟩,⟨Z1797,(R (R Z5153 u36 36) u78 78),Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R Z5791 u38 38),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3392,(R Z6656 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u86 Z1052 86),Z4548,(R Z7681 u108 108),(R u86 Z1052 86)⟩,⟨Z2029,(R (R Z5273 u36 36) u84 84),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6000,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3639,Z6790,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R Z6834 u108 108),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4590 u38 38),(R Z7723 u108 108),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5307 u84 84),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R Z2986 u42 42),Z6044,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3886,Z7175,(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,(R Z4773 u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6246,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4206 u84 84),Z7294,(R u15 Z631 15)⟩,⟨Z1513,Z4896,Z1513,Z1513⟩,⟨(R u113 Z2622 113),(R Z5722 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3263 127),Z6482,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4446,Z7567,(R Z885 u22 22)⟩,⟨Z1886,(R Z5188 u78 78),Z1886,Z1886⟩,⟨Z2791,Z5826,Z2791,Z2791⟩,⟨Z3495,Z6691,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z6882,(R u1 Z89 1)⟩,⟨(R u88 Z1158 88),Z4636,Z7807,(R u88 Z1158 88)⟩,⟨(R Z2238 u108 108),(R Z5455 u38 38),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3035 63),Z6087,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4012 u36 36),Z7199,(R u79 Z340 79)⟩,⟨Z1389,(R Z4815 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R Z5598 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,Z6292,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z729 15),(R Z4314 u90 90),Z7331,(R u15 Z729 15)⟩,⟨Z1606,(R (R Z5102 u78 78) u90 90),Z1606,Z1606⟩,⟨(R Z2670 u36 36),(R (R Z5755 u36 36) u38 38),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3295 127),Z6521,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z963,(R Z4478 u38 38),(R Z7624 u108 108),Z963⟩,⟨Z1919,(R (R Z5231 u84 84) u90 90),Z1919,Z1919⟩,⟨(R u63 Z2824 63),Z5868,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3557,Z6719,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z6924,Z141⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨Z2321,(R Z5518 u90 90),Z2321,Z2321⟩,⟨Z3085,Z6184,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4122 u78 78) u84 84),Z7234,(R u88 Z393 88)⟩,⟨Z1427,Z4837,Z1427,Z1427⟩,⟨(R u113 Z2534 113),Z5648,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3222,Z6343,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),Z4358,Z7375,(R u79 Z749 79)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R Z5136 u78 78),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2700,(R Z5778 u36 36),Z2700,Z2700⟩,⟨Z3327,Z6600,Z3327,Z3327⟩⟩,⟨⟨(R Z992 u24 24),(R Z4520 u38 38),Z7658,(R Z992 u24 24)⟩,⟨(R u40 Z1980 40),(R Z5257 u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u40 Z2871 40),Z5970,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3613,Z6763,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z218,Z3861,Z6976,Z218⟩,⟨(R (R Z1286 u73 73) u90 90),Z4726,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5543 u36 36) u90 90),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3119,Z6218,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),(R Z4158 u78 78),Z7264,(R u79 Z556 79)⟩,⟨Z1490,(R Z4865 u36 36),Z1490,Z1490⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5698,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3244 63),Z6442,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4408 u90 90),Z7428,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1808,(R (R Z5157 u38 38) u78 78),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z5802 u38 38),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3403,Z6667,Z3403,Z3403⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z4556 u36 36) u38 38),Z7685,(R u86 Z1059 86)⟩,⟨(R u40 Z2050 40),(R (R Z5277 u38 38) u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2940 113),Z6015,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,Z6838,(R u65 Z26 65)⟩,⟨(R u86 Z1121 86),(R Z4602 u38 38),Z7727,(R u86 Z1121 86)⟩,⟨Z2191,(R Z5311 u84 84),Z2191,Z2191⟩,⟨(R u106 Z2994 106),Z6056,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z289 86),(R Z3980 u78 78),Z7182,(R u86 Z289 86)⟩,⟨Z1361,(R Z4778 u84 84),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5575 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),Z6260,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4218 u38 38) u84 84),(R Z7302 u108 108),(R u79 Z660 79)⟩,⟨Z1530,Z4902,Z1530,Z1530⟩,⟨(R u113 Z2633 113),Z5728,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3267 63),Z6490,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4454,Z7574,(R Z889 u22 22)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5212 u36 36) u84 84),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u86 Z2795 86),Z5834,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3506,Z6700,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,Z6905,(R u1 Z103 1)⟩,⟨(R u88 Z1165 88),Z4644,(R Z7836 u108 108),(R u88 Z1165 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5471 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3049 127),Z6094,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,Z7216,(R u79 Z346 79)⟩,⟨Z1394,(R Z4820 u90 90),Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z5607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,Z6304,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z734 15),Z4326,(R Z7338 u108 108),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5106 u38 38) u78 78) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2679,(R (R Z5759 u36 36) u38 38),Z2679,Z2679⟩,⟨(R u127 Z3299 127),Z6527,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z967 u84 84),Z4492,Z7631,(R Z967 u84 84)⟩,⟨Z1958,(R (R Z5237 u36 36) u84 84),Z1958,Z1958⟩,⟨(R u127 Z2840 127),Z5872,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3566,Z6730,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3823,Z6930,(R (R Z165 u12 12) u36 36)⟩,⟨Z1247,Z4700,Z1247,Z1247⟩,⟨Z2338,(R Z5529 u90 90),Z2338,Z2338⟩,⟨Z3092,Z6192,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4134 u78 78) u90 90),Z7239,(R u1 Z426 1)⟩,⟨Z1447,(R Z4850 u38 38),Z1447,Z1447⟩,⟨(R u113 Z2539 113),Z5658,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3226,Z6402,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),Z4366,Z7392,(R u79 Z753 79)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z5142 u78 78),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z5782 u36 36),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3357,Z6616,Z3357,Z3357⟩⟩,⟨⟨Z1037,Z4532,Z7664,Z1037⟩,⟨Z2015,(R Z5264 u84 84),Z2015,Z2015⟩,⟨(R u88 Z2889 88),Z5982,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3617,Z6768,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,Z6981,(R u65 Z227 65)⟩,⟨Z1292,(R (R Z4751 u78 78) u84 84),Z1292,Z1292⟩,⟨(R u106 Z2379 106),(R (R Z5548 u36 36) u90 90),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3123 u108 108),Z6223,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4172 u78 78),(R Z7278 u108 108),(R u76 Z599 76)⟩,⟨Z1495,(R Z4870 u38 38),Z1495,Z1495⟩,⟨(R u113 Z2572 113),Z5704,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3250 127),Z6452,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,(R Z4416 u90 90),Z7432,Z811⟩,⟨Z1814,(R (R Z5162 u38 38) u78 78),Z1814,Z1814⟩,⟨(R Z2775 u22 22),(R Z5808 u38 38),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3454,(R Z6674 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R Z4568 u36 36),Z7699,(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2083,(R (R Z5283 u38 38) u84 84),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6020,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3663,Z6817,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3739,(R Z6869 u108 108),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1141,(R Z4610 u38 38),Z7731,Z1141⟩,⟨Z2198,(R Z5427 u90 90),Z2198,Z2198⟩,⟨(R u106 Z3005 106),Z6070,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u90 90),Z7186,(R u15 Z308 15)⟩,⟨Z1369,(R Z4782 u84 84),Z1369,Z1369⟩,⟨(R u40 Z2472 40),(R Z5581 u90 90),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3182,(R Z6276 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z692 u10 10),(R Z4238 u84 84),Z7306,(R Z692 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5063 u36 36) u78 78) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z5741,Z2645,Z2645⟩,⟨(R u63 Z3271 63),Z6504,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z923,Z4462,(R Z7583 u108 108),Z923⟩,⟨Z1905,(R (R Z5222 u84 84) u90 90),Z1905,Z1905⟩,⟨(R u86 Z2799 86),Z5854,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3521,Z6706,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3791,(R Z6912 u108 108),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4676,(R Z7847 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2295,(R Z5478 u38 38),Z2295,Z2295⟩,⟨(R u127 Z3057 127),Z6099,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4034,Z7223,(R u40 Z360 40)⟩,⟨Z1399,(R Z4824 u90 90),Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z5615 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3213,Z6316,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),(R Z4334 u38 38),Z7342,(R u15 Z741 15)⟩,⟨(R u88 Z1646 88),(R (R Z5112 u78 78) u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2687,(R Z5764 u36 36),Z2687,Z2687⟩,⟨Z3318,Z6572,Z3318,Z3318⟩⟩,⟨⟨Z974,Z4502,(R Z7638 u108 108),Z974⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5244 u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2849 127),Z5947,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3578,Z6752,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3830,Z6945,(R u76 Z185 76)⟩,⟨Z1256,Z4710,Z1256,Z1256⟩,⟨Z2344,(R (R Z5533 u38 38) u90 90),Z2344,Z2344⟩,⟨Z3099,Z6203,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),(R Z4142 u78 78),Z7244,(R u15 Z525 15)⟩,⟨Z1467,Z4856,Z1467,Z1467⟩,⟨(R u49 Z2543 49),(R Z5668 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3234 63),Z6416,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z758,(R (R Z4384 u36 36) u90 90),Z7397,Z758⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R Z5148 u36 36) u38 38) u78 78),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),(R Z5786 u36 36),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩,⟨⟨(R Z1046 u22 22),Z4540,Z7676,(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2903 88),Z5988,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3632,Z6777,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,Z6991,(R u65 Z238 65)⟩,⟨Z1299,(R (R Z4759 u38 38) u78 78),Z1299,Z1299⟩,⟨(R u106 Z2386 106),(R (R Z5553 u38 38) u90 90),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3127 63),Z6228,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4180 u78 78),(R Z7284 u108 108),(R u76 Z608 76)⟩,⟨Z1500,(R Z4874 u38 38),Z1500,Z1500⟩,⟨Z2594,(R Z5713 u36 36),Z2594,Z2594⟩,⟨(R u127 Z3254 127),Z6464,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4424,Z7441,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5169 u78 78),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5812 u38 38),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3462,(R Z6679 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u86 Z1107 86),(R Z4576 u36 36),Z7706,(R u86 Z1107 86)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5290 u84 84),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u113 Z2958 113),Z6026,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3680,Z6823,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,Z6828,(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4584 u36 36),Z7719,(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2135 u73 73),(R Z5303 u84 84),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2976,Z6038,Z2976,Z2976⟩⟩,⟨⟨Z258,Z3883,Z7034,Z258⟩,⟨(R Z1311 u10 10),(R Z4769 u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5558 u38 38) u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),Z6236,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4194 u84 84),Z7290,(R u15 Z621 15)⟩,⟨Z1507,Z4890,Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R Z5719 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),(R Z6475 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z864,(R Z4434 u38 38),(R Z7480 u108 108),Z864⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5183 u78 78),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u86 Z2788 86),Z5823,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3489,(R Z6686 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3759,(R Z6877 u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1153 u24 24),(R Z4620 u38 38),Z7786,(R Z1153 u24 24)⟩,⟨Z2229,(R Z5444 u36 36),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6083 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,Z7194,(R u79 Z331 79)⟩,⟨Z1381,(R Z4804 u38 38),Z1381,Z1381⟩,⟨(R Z2504 u104 104),(R Z5586 u90 90),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3196,Z6286,Z3196,Z3196⟩⟩,⟨⟨(R Z697 u10 10),(R Z4248 u84 84),Z7328,(R Z697 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5072 u78 78) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2660,Z5750,Z2660,Z2660⟩,⟨(R u127 Z3292 127),Z6518,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z941,Z4472,Z7604,Z941⟩,⟨Z1913,(R (R Z5227 u84 84) u90 90),Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z5859,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3542,Z6714,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z6919,(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),Z4685,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2317,(R Z5509 u90 90),Z2317,Z2317⟩,⟨Z3071,Z6174,Z3071,Z3071⟩⟩,⟨⟨(R u88 Z382 88),Z4044,Z7230,(R u88 Z382 88)⟩,⟨Z1409,Z4834,Z1409,Z1409⟩,⟨(R u113 Z2531 113),(R Z5623 u38 38),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3219,Z6336,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),Z4350,Z7350,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5129 u38 38) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u84 84),(R Z5775 u36 36),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3324,Z6594,Z3324,Z3324⟩⟩,⟨⟨Z985,(R Z4514 u36 36),Z7652,Z985⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5254 u84 84),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2860,Z5964,Z2860,Z2860⟩,⟨Z3594,Z6760,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,Z6970,(R u1 Z201 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4720,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2352,(R Z5540 u90 90),Z2352,Z2352⟩,⟨Z3112,(R Z6214 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4152 u36 36) u78 78),Z7259,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,(R Z4862 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z5682,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3240 63),Z6436,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4402 u90 90),Z7423,(R u15 Z767 15)⟩,⟨Z1798,(R (R Z5154 u36 36) u78 78),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z5792 u38 38),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3393,Z6660,Z3393,Z3393⟩⟩,⟨⟨(R u86 Z1053 86),Z4550,Z7682,(R u86 Z1053 86)⟩,⟨(R u40 Z2038 40),(R (R Z5274 u36 36) u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2927 49),Z6007,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3641,Z6792,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3706,Z6835,(R u1 Z13 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4592 u38 38),(R Z7724 u108 108),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5308 u84 84),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R Z2989 u42 42),Z6050,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3918 u90 90),Z7176,(R u86 Z276 86)⟩,⟨Z1355,(R (R Z4774 u36 36) u84 84),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5564 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),Z6248,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4210 u84 84),Z7295,(R u15 Z634 15)⟩,⟨Z1516,Z4899,Z1516,Z1516⟩,⟨(R u113 Z2623 113),(R Z5723 u38 38),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3264,Z6484,Z3264,Z3264⟩⟩,⟨⟨(R Z886 u22 22),Z4448,Z7569,(R Z886 u22 22)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z5189 u78 78),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u86 Z2792 86),Z5828,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3496,Z6692,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z6883,(R u1 Z90 1)⟩,⟨(R u88 Z1159 88),Z4638,(R Z7808 u108 108),(R u88 Z1159 88)⟩,⟨(R Z2240 u108 108),(R (R Z5464 u36 36) u38 38),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),Z6088,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4014 u38 38),Z7200,(R u79 Z341 79)⟩,⟨Z1390,(R (R Z4816 u36 36) u90 90),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R Z5599 u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,Z6298,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),(R Z4316 u90 90),Z7332,(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R (R Z5103 u78 78) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),(R (R Z5756 u36 36) u38 38),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3296 127),Z6522,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4480 u38 38),(R Z7626 u108 108),(R Z964 u84 84)⟩,⟨Z1920,(R (R Z5232 u84 84) u90 90),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z5869,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3559,Z6720,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z147,Z3813,(R Z6927 u108 108),Z147⟩,⟨Z1239,Z4694,Z1239,Z1239⟩,⟨Z2326,(R Z5521 u90 90),Z2326,Z2326⟩,⟨Z3086,Z6186,Z3086,Z3086⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4124 u78 78) u84 84),Z7235,(R Z401 u104 104)⟩,⟨(R u76 Z1430 76),(R Z4839 u36 36),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2536 113),Z5650,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3223,Z6344,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),Z4360,(R Z7389 u108 108),(R u79 Z750 79)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R Z5137 u78 78),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z5779 u36 36),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3328,Z6608,Z3328,Z3328⟩⟩,⟨⟨(R Z995 u24 24),Z4522,Z7659,(R Z995 u24 24)⟩,⟨(R u40 Z1981 40),(R (R Z5258 u36 36) u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u40 Z2873 40),Z5972,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3614,Z6764,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R Z6977 u108 108),(R u65 Z221 65)⟩,⟨(R Z1287 u73 73),Z4728,(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u106 Z2375 106),(R (R Z5545 u36 36) u90 90),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3120 u108 108),Z6219,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4166 u78 78),Z7266,(R u79 Z557 79)⟩,⟨Z1491,(R Z4866 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z5699,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3247 63),Z6444,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4410 u90 90),(R Z7429 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1809,(R (R Z5159 u38 38) u78 78),Z1809,Z1809⟩,⟨Z2750,(R Z5803 u38 38),Z2750,Z2750⟩,⟨Z3408,Z6668,Z3408,Z3408⟩⟩,⟨⟨Z1063,(R Z4558 u36 36),Z7686,Z1063⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5279 u38 38) u84 84),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2943 113),Z6016,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3649,(R Z6813 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R Z6851 u108 108),(R u65 Z27 65)⟩,⟨(R u86 Z1122 86),(R Z4604 u38 38),Z7728,(R u86 Z1122 86)⟩,⟨Z2192,(R Z5312 u84 84),Z2192,Z2192⟩,⟨(R u106 Z2997 106),Z6058,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),(R Z3982 u84 84),(R Z7183 u108 108),(R (R Z295 u66 66) u78 78)⟩,⟨Z1363,(R Z4779 u84 84),Z1363,Z1363⟩,⟨Z2454,(R Z5577 u90 90),Z2454,Z2454⟩,⟨(R u127 Z3166 127),Z6264,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4222 u84 84),Z7303,(R (R Z669 u73 73) u78 78)⟩,⟨(R u86 Z1535 86),(R (R (R Z5059 u78 78) u84 84) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),Z5729,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3268 63),Z6492,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4456,Z7575,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1899,(R (R Z5213 u38 38) u84 84),Z1899,Z1899⟩,⟨Z2796,Z5835,Z2796,Z2796⟩,⟨Z3508,Z6702,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z6906,(R u1 Z104 1)⟩,⟨Z1181,Z4646,Z7842,Z1181⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z5472 u36 36),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3050 127),Z6095,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,Z4026,Z7218,Z349⟩,⟨Z1395,(R Z4821 u90 90),Z1395,Z1395⟩,⟨(R u49 Z2520 49),(R (R Z5608 u36 36) u38 38),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3209,Z6306,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z737 15),Z4328,Z7339,(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R (R Z5107 u78 78) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2681,(R (R Z5760 u36 36) u38 38),Z2681,Z2681⟩,⟨(R u127 Z3300 127),Z6528,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z969,Z4494,Z7632,Z969⟩,⟨Z1959,(R (R Z5238 u38 38) u84 84),Z1959,Z1959⟩,⟨(R u127 Z2841 127),Z5886,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3572,Z6748,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3826,Z6931,(R (R Z167 u12 12) u36 36)⟩,⟨Z1248,Z4704,Z1248,Z1248⟩,⟨Z2339,(R Z5530 u90 90),Z2339,Z2339⟩,⟨Z3093,Z6198,Z3093,Z3093⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4136 u78 78) u90 90),Z7240,(R Z429 u10 10)⟩,⟨Z1452,Z4851,Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z5662,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3227,Z6404,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z754 79),(R Z4370 u90 90),Z7393,(R u79 Z754 79)⟩,⟨Z1765,(R Z5144 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z5783 u36 36),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3359,Z6618,Z3359,Z3359⟩⟩,⟨⟨Z1038,Z4534,Z7665,Z1038⟩,⟨Z2016,(R Z5265 u84 84),Z2016,Z2016⟩,⟨(R u88 Z2892 88),Z5984,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3618,(R Z6774 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3873,Z6983,(R u65 Z232 65)⟩,⟨Z1293,(R (R Z4754 u78 78) u90 90),Z1293,Z1293⟩,⟨(R u106 Z2380 106),(R (R Z5549 u36 36) u90 90),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3124,Z6224,Z3124,Z3124⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4174 u78 78),Z7281,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1496,(R Z4871 u38 38),Z1496,Z1496⟩,⟨(R u113 Z2574 113),(R (R Z5708 u36 36) u38 38),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3251 127),Z6458,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4418 u90 90),Z7433,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5163 u38 38) u78 78),Z1815,Z1815⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5809 u38 38),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3456,(R Z6675 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z4570 u36 36),Z7701,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2095,(R Z5286 u84 84),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6022,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3665,Z6818,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,Z6873,(R u1 Z36 1)⟩,⟨Z1142,(R Z4612 u38 38),Z7732,Z1142⟩,⟨Z2199,(R Z5428 u90 90),Z2199,Z2199⟩,⟨(R u106 Z3008 106),Z6072,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3996 u90 90),Z7187,(R u15 Z309 15)⟩,⟨Z1370,(R Z4783 u84 84),Z1370,Z1370⟩,⟨Z2477,(R Z5582 u90 90),Z2477,Z2477⟩,⟨Z3188,Z6278,Z3188,Z3188⟩⟩,⟨⟨(R Z693 u10 10),(R Z4240 u84 84),Z7320,(R Z693 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5064 u38 38) u78 78) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z5743,Z2647,Z2647⟩,⟨(R u63 Z3272 63),Z6512,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z924,Z4464,Z7584,Z924⟩,⟨Z1906,(R (R Z5223 u84 84) u90 90),Z1906,Z1906⟩,⟨Z2800,Z5855,Z2800,Z2800⟩,⟨Z3524,Z6707,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,Z6914,(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),Z4678,Z7852,(R u88 Z1218 88)⟩,⟨Z2300,Z5484,Z2300,Z2300⟩,⟨(R u127 Z3061 127),Z6100,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,Z4036,Z7225,Z364⟩,⟨Z1401,(R Z4825 u90 90),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z5616 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,Z6320,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),(R Z4336 u38 38),Z7344,(R u79 Z742 79)⟩,⟨(R u88 Z1647 88),(R (R Z5113 u78 78) u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2690,(R Z5765 u36 36),Z2690,Z2690⟩,⟨Z3320,(R Z6584 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z978,Z4506,Z7639,Z978⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5245 u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2850 127),Z5954,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3579,Z6753,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3832,Z6959,(R (R Z190 u66 66) u84 84)⟩,⟨Z1257,Z4712,Z1257,Z1257⟩,⟨Z2345,(R Z5534 u90 90),Z2345,Z2345⟩,⟨Z3101,Z6204,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z529 15),(R Z4144 u78 78),Z7245,(R u15 Z529 15)⟩,⟨Z1470,Z4857,Z1470,Z1470⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5669 u36 36),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3235 63),Z6420,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4386 u38 38) u90 90),Z7411,(R u15 Z760 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5149 u36 36) u78 78),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2731 113),(R Z5787 u36 36),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3375,Z6628,Z3375,Z3375⟩⟩,⟨⟨(R Z1048 u22 22),Z4542,(R Z7678 u108 108),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z5269 u36 36) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2906 u104 104),Z5994,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3633,Z6778,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3879,Z7008,(R u65 Z239 65)⟩,⟨Z1301,(R Z4760 u78 78),Z1301,Z1301⟩,⟨Z2388,(R (R Z5554 u38 38) u90 90),Z2388,Z2388⟩,⟨(R u63 Z3128 63),Z6230,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4182 u78 78),(R Z7285 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1501,(R Z4875 u38 38),Z1501,Z1501⟩,⟨(R u49 Z2596 49),(R Z5714 u36 36),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3255 127),Z6470,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4426,Z7442,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5171 u78 78),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2781,(R Z5813 u38 38),Z2781,Z2781⟩,⟨Z3464,(R Z6680 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u86 Z1108 86),(R Z4577 u36 36),(R Z7707 u108 108),(R u86 Z1108 86)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z5299 u84 84),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z2961,Z6028,Z2961,Z2961⟩,⟨Z3682,(R Z6824 u108 108),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z6830,(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4586 u36 36),Z7720,(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u106 Z2168 106),(R Z5304 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2978,Z6040,Z2978,Z2978⟩⟩,⟨⟨(R Z269 u38 38),Z3884,Z7036,(R Z269 u38 38)⟩,⟨(R Z1314 u10 10),(R (R Z4770 u84 84) u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5560 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),Z6242,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4198 u84 84) u90 90),Z7291,(R u15 Z622 15)⟩,⟨Z1510,Z4891,Z1510,Z1510⟩,⟨Z2619,(R Z5720 u38 38),Z2619,Z2619⟩,⟨(R u127 Z3260 127),(R Z6476 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z878,(R Z4436 u38 38),(R Z7482 u108 108),Z878⟩,⟨Z1871,(R Z5185 u78 78),Z1871,Z1871⟩,⟨(R u86 Z2789 86),Z5824,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3491,(R Z6687 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3760,Z6878,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1154 u24 24),Z4628,(R Z7787 u108 108),(R Z1154 u24 24)⟩,⟨(R Z2236 u108 108),Z5453,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6084 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4008,Z7196,(R u79 Z334 79)⟩,⟨Z1382,(R Z4813 u90 90),Z1382,Z1382⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5589 u38 38),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3197,Z6288,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z726 15),(R Z4250 u84 84),Z7329,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5092 u36 36) u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z5752,Z2665,Z2665⟩,⟨(R u127 Z3293 127),Z6519,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z960,(R Z4474 u36 36),Z7611,Z960⟩,⟨Z1917,(R (R Z5229 u84 84) u90 90),Z1917,Z1917⟩,⟨(R u63 Z2815 63),Z5864,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3543,Z6715,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z6920,(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4688,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,(R Z5510 u90 90),Z2318,Z2318⟩,⟨Z3074,Z6176,Z3074,Z3074⟩⟩,⟨⟨(R u88 Z385 88),Z4046,Z7232,(R u88 Z385 88)⟩,⟨Z1412,Z4835,Z1412,Z1412⟩,⟨(R u113 Z2532 113),Z5639,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z6338,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),Z4354,Z7351,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u84 84),(R Z5776 u36 36),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3325,Z6595,Z3325,Z3325⟩⟩,⟨⟨Z986,(R Z4516 u36 36),(R Z7655 u108 108),Z986⟩,⟨Z1977,(R Z5255 u84 84),Z1977,Z1977⟩,⟨(R u40 Z2862 40),Z5966,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3595,Z6761,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3854,Z6971,(R u1 Z211 1)⟩,⟨(R Z1283 u90 90),Z4722,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R Z5541 u90 90),Z2358,Z2358⟩,⟨Z3115,(R Z6215 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4154 u38 38) u78 78),(R Z7260 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R Z4863 u36 36),Z1481,Z1481⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5683,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3241 63),Z6438,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4404 u90 90),Z7425,(R u15 Z768 15)⟩,⟨Z1799,(R (R Z5155 u36 36) u78 78),Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R Z5793 u38 38),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3395,Z6662,Z3395,Z3395⟩⟩,⟨⟨(R u86 Z1057 86),Z4552,Z7683,(R u86 Z1057 86)⟩,⟨(R u40 Z2039 40),(R (R Z5275 u36 36) u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2929 49),Z6008,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3642,Z6806,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3719,Z6836,(R (R u1 Z18 1) u33 33)⟩,⟨(R u86 Z1119 86),(R Z4598 u38 38),(R Z7725 u108 108),(R u86 Z1119 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5309 u84 84),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z2990 u42 42),Z6052,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z277,(R Z3934 u36 36),Z7177,Z277⟩,⟨Z1356,(R (R Z4775 u38 38) u84 84),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),Z6250,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4214 u36 36) u84 84),Z7296,(R u79 Z658 79)⟩,⟨Z1519,Z4900,Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R Z5724 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3265 63),Z6486,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4450,Z7572,(R Z887 u22 22)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z5191 u78 78),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2793,Z5830,Z2793,Z2793⟩,⟨Z3498,Z6695,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z6901,(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z4640,(R Z7811 u108 108),(R u88 Z1161 88)⟩,⟨Z2241,(R Z5469 u36 36),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6090,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4016 u38 38),Z7201,(R u79 Z343 79)⟩,⟨Z1392,(R (R Z4817 u38 38) u90 90),Z1392,Z1392⟩,⟨(R u49 Z2514 49),Z5605,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z6300,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4318,Z7335,(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R Z5104 u78 78) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2673 u36 36),(R (R Z5757 u36 36) u38 38),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3297 127),Z6523,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4482,Z7629,(R Z965 u84 84)⟩,⟨Z1922,(R (R Z5234 u84 84) u90 90),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z5870,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3563,(R Z6726 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3816,Z6928,(R (R Z163 u12 12) u36 36)⟩,⟨Z1241,Z4696,Z1241,Z1241⟩,⟨Z2329,(R (R Z5522 u36 36) u90 90),Z2329,Z2329⟩,⟨Z3087,Z6188,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z421 1),(R Z4130 u78 78),Z7236,(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),(R Z4840 u38 38),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2537 113),(R Z5653 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z6346,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),Z4362,(R Z7390 u108 108),(R u79 Z751 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z5138 u36 36) u78 78),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R Z5780 u36 36),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3351,(R Z6610 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z996 u24 24),Z4524,Z7661,(R Z996 u24 24)⟩,⟨Z1990,(R (R Z5259 u38 38) u84 84),Z1990,Z1990⟩,⟨(R Z2881 u24 24),Z5978,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3615,Z6766,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,Z6979,(R u65 Z225 65)⟩,⟨Z1289,Z4730,Z1289,Z1289⟩,⟨Z2376,(R (R Z5546 u36 36) u90 90),Z2376,Z2376⟩,⟨(R Z3121 u108 108),Z6220,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4168 u78 78),(R Z7267 u108 108),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1492,(R Z4867 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z5700,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3248 127),Z6448,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4412 u90 90),Z7430,(R u79 Z793 79)⟩,⟨Z1812,(R (R Z5160 u38 38) u78 78),Z1812,Z1812⟩,⟨Z2753,(R Z5804 u38 38),Z2753,Z2753⟩,⟨Z3451,Z6669,Z3451,Z3451⟩⟩,⟨⟨Z1065,(R Z4560 u36 36),Z7687,Z1065⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5281 u38 38) u84 84),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2946 113),Z6018,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3651,Z6815,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z6855,(R u65 Z29 65)⟩,⟨(R u86 Z1127 86),(R Z4606 u38 38),Z7729,(R u86 Z1127 86)⟩,⟨Z2193,(R Z5418 u90 90),Z2193,Z2193⟩,⟨Z3002,Z6060,Z3002,Z3002⟩⟩,⟨⟨Z300,Z3990,Z7184,Z300⟩,⟨Z1364,(R Z4780 u84 84),Z1364,Z1364⟩,⟨(R u40 Z2465 40),(R Z5578 u90 90),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3175,Z6272,Z3175,Z3175⟩⟩,⟨⟨Z679,(R Z4230 u84 84),Z7304,Z679⟩,⟨(R u86 Z1541 86),(R (R Z5061 u78 78) u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2635 113),Z5730,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3269 63),Z6497,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z917,Z4458,Z7576,Z917⟩,⟨Z1900,(R Z5218 u84 84),Z1900,Z1900⟩,⟨(R u86 Z2797 86),Z5836,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3510,Z6703,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z6908,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4648,(R Z7844 u108 108),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z5473 u38 38),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3051 127),Z6096,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,Z4028,Z7221,Z353⟩,⟨Z1396,(R Z4822 u90 90),Z1396,Z1396⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5613 u36 36),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3210,Z6308,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z738 15),(R Z4330 u36 36),Z7340,(R u15 Z738 15)⟩,⟨(R u88 Z1643 88),(R (R Z5109 u78 78) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2684,(R Z5762 u36 36),Z2684,Z2684⟩,⟨Z3316,Z6530,Z3316,Z3316⟩⟩,⟨⟨Z972,Z4498,Z7634,Z972⟩,⟨Z1960,(R Z5241 u84 84),Z1960,Z1960⟩,⟨(R u127 Z2846 127),Z5910,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3574,Z6749,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3827,Z6935,(R u76 Z172 76)⟩,⟨Z1251,Z4706,Z1251,Z1251⟩,⟨Z2342,(R Z5531 u90 90),Z2342,Z2342⟩,⟨Z3094,Z6200,Z3094,Z3094⟩⟩,⟨⟨Z512,(R Z4138 u78 78),Z7242,Z512⟩,⟨Z1464,Z4854,Z1464,Z1464⟩,⟨Z2541,(R (R Z5663 u36 36) u38 38),Z2541,Z2541⟩,⟨Z3228,Z6406,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z755 79),(R Z4374 u90 90),Z7395,(R u79 Z755 79)⟩,⟨Z1783,(R Z5146 u78 78),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R Z5784 u36 36),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3365,Z6620,Z3365,Z3365⟩⟩,⟨⟨(R Z1044 u22 22),Z4536,(R Z7673 u108 108),(R Z1044 u22 22)⟩,⟨Z2019,(R Z5266 u84 84),Z2019,Z2019⟩,⟨(R u88 Z2898 88),Z5985,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3619,Z6775,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3874,Z6986,(R u65 Z233 65)⟩,⟨Z1295,(R Z4757 u78 78),Z1295,Z1295⟩,⟨Z2382,(R (R Z5550 u36 36) u90 90),Z2382,Z2382⟩,⟨(R u63 Z3125 63),Z6226,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4176 u78 78),Z7282,(R u76 (R u74 Z603 74) 76)⟩,⟨Z1497,(R Z4872 u38 38),Z1497,Z1497⟩,⟨(R u113 Z2576 113),(R Z5709 u36 36),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3252 127),Z6460,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4420 u90 90),Z7436,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5164 u38 38) u78 78),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5810 u38 38),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3458,(R Z6676 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z4572 u36 36),Z7702,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2096,(R Z5288 u84 84),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6023,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3668,Z6820,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3746,(R Z6874 u108 108),(R u1 Z38 1)⟩,⟨Z1145,(R Z4614 u38 38),(R Z7771 u108 108),Z1145⟩,⟨Z2205,(R Z5429 u90 90),Z2205,Z2205⟩,⟨(R Z3013 u90 90),Z6078,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z317 15),Z3998,Z7190,(R u15 Z317 15)⟩,⟨Z1371,(R Z4799 u90 90),Z1371,Z1371⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5583 u90 90),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3191,Z6280,Z3191,Z3191⟩⟩,⟨⟨(R Z694 u10 10),(R Z4242 u84 84),Z7321,(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5069 u78 78) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z5747,Z2652,Z2652⟩,⟨(R u63 Z3273 63),(R Z6514 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z935,Z4466,Z7585,Z935⟩,⟨Z1907,(R (R Z5224 u84 84) u90 90),Z1907,Z1907⟩,⟨Z2806,Z5856,Z2806,Z2806⟩,⟨Z3536,Z6708,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z6915,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4680,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2312,Z5497,Z2312,Z2312⟩,⟨(R u127 Z3062 127),Z6170,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4038,Z7226,(R u40 Z366 40)⟩,⟨Z1403,Z4826,Z1403,Z1403⟩,⟨(R u113 Z2528 113),(R Z5617 u38 38),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,Z6328,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4338,Z7345,(R u79 Z743 79)⟩,⟨(R u88 Z1649 88),(R (R Z5114 u78 78) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2694,(R Z5766 u36 36),Z2694,Z2694⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩,⟨⟨Z979,Z4508,Z7640,Z979⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5247 u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u127 Z2852 127),Z5956,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3589,Z6755,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3842,Z6960,Z194⟩,⟨Z1259,Z4714,Z1259,Z1259⟩,⟨Z2347,(R Z5536 u90 90),Z2347,Z2347⟩,⟨Z3106,Z6210,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z530 15),(R Z4146 u78 78),Z7246,(R u15 Z530 15)⟩,⟨Z1471,Z4858,Z1471,Z1471⟩,⟨(R u49 Z2545 49),(R Z5671 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3237 63),Z6428,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4388 u38 38) u90 90),Z7412,(R u15 Z761 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5151 u36 36) u78 78),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2732 113),(R Z5788 u36 36),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3378,(R Z6654 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z1049,Z4544,(R Z7679 u108 108),Z1049⟩,⟨(R Z2027 u104 104),(R (R Z5271 u36 36) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,Z5996,Z2912,Z2912⟩,⟨Z3635,Z6781,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z244,Z3880,Z7026,Z244⟩,⟨Z1303,(R Z4764 u78 78),Z1303,Z1303⟩,⟨(R u106 Z2391 106),(R (R Z5555 u38 38) u90 90),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3137 63),Z6231,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,(R Z4184 u78 78),(R Z7286 u108 108),Z618⟩,⟨Z1503,Z4877,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z5715 u36 36),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3256 127),Z6472,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4428,Z7443,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5178 u78 78),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2782,(R Z5814 u38 38),Z2782,Z2782⟩,⟨Z3465,(R Z6682 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u86 Z1110 86),(R Z4578 u36 36),Z7708,(R u86 Z1110 86)⟩,⟨(R u106 Z2110 106),(R Z5300 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,Z6034,Z2965,Z2965⟩,⟨Z3686,Z6825,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40676 ok40676)
