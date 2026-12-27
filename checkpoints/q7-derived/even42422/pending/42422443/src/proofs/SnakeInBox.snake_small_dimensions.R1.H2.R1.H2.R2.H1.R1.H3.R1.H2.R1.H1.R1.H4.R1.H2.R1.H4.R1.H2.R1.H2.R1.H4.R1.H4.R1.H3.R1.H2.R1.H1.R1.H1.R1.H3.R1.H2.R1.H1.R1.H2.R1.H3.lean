import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29862 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408225) (lf 936846584934170674) (lf 155653)) (node (lf 10920940896786378440740) (lf 7084306414808068325404) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315529797) (lf 1564708) (lf 7315529797) (lf 7315529797)) (node (lf 16040943823) (lf 7453376395475658784780) (lf 16040943823) (lf 16040943823))) (node (node (lf 3020038157) (lf 878294296783290396) (lf 1062957271447437380) (lf 3020038157)) (node (lf 1466419) (lf 7896071247040891846696) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 945863680263340100) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 954858784151855150) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 8265096203806836424750) (lf 12416639145) (lf 12416639145)) (node (lf 15101288605) (lf 108856349065224) (lf 15101288605) (lf 15101288605)) (node (lf 2105591) (lf 909834881834975268) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 1008922875703066708) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 8265123247394833252438) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 81373255860236) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 134152767569976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8707746009480191049784) (lf 1335443)) (node (lf 96218878664843) (lf 837755296490618908) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 12819185706) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347177) (lf 1044912086343942156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 981874339434151964) (lf 9002956974950468698186) (lf 13892706443)) (node (lf 33538661834773) (lf 8855446054063609479208) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295916741) (lf 945866978798223434) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 9002956945263654748180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127819) (lf 131952334995508) (lf 6107127819) (lf 6107127819)) (node (lf 103916399583387) (lf 963875879145439284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 13556596744) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 1044950569250865188) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 1117015863829921888) (lf 6510092321) (lf 6510092321)) (node (lf 5839118407) (lf 105015708942344) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 1044912086343516172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227955) (lf 114362497499206) (lf 3227955) (lf 3227955)))) (node (node (node (lf 107762072780933) (lf 3416479) (lf 9002893916859104002108) (lf 107762072780933)) (node (lf 33538124898317) (lf 6715389554328785485864) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465169) (lf 13289119814) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 8707610881700160389140) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 963877533915988008) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 127556167467096) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056379) (lf 12348489764) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799962124) (lf 927843788759089210) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 35738221977629) (lf 1080987063388209204) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 1098979471933243400) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 134151559610406) (lf 3219847) (lf 3219847))) (node (node (lf 88253503491431971867082756) (lf 963862685005709328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012361) (lf 129755190755336) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 114358605185036) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 127557442535506) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033271307) (lf 105564055535632) (lf 891820484265033796) (lf 5033271307)) (node (lf 1062952877763674252) (lf 864783491727261736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16107839694) (lf 15839256684) (lf 16107839694) (lf 16107839694)) (node (lf 136905641320661) (lf 7231925398996240449556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 954870334929666092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 8855401020266358947884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 81366276538376) (lf 8120901717) (lf 8120901717)) (node (lf 17248919741) (lf 936846584397053988) (lf 17248919741) (lf 17248919741))) (node (node (lf 12684861589) (lf 981890282822516800) (lf 12684861589) (lf 12684861589)) (node (lf 516151) (lf 7896161332227578953792) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1044943972181000200) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 103366038880306) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 113254932578320) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181393995) (lf 1062954524816015372) (lf 7181393995) (lf 7181393995)) (node (lf 16175177963) (lf 9002839847275296391180) (lf 16175177963) (lf 16175177963)) (node (lf 3457359) (lf 7305793456577180106802) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8560235103986494619698) (lf 1106053)) (node (lf 12349415590) (lf 774704901304713244) (lf 12349415590) (lf 12349415590)) (node (lf 1495239061718728716) (lf 103360468844580) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16040714415) (lf 9002902897670079692812) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 9002920943954426413126) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 8265069178910537269288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 1062957271447494724) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 891794095985967124) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 1008901984982138926) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184553) (lf 864791188308672564) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101239453) (lf 127550328438792) (lf 15101239453) (lf 15101239453)) (node (lf 2056439) (lf 1062957271447273508) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 76972189384712) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 747674506507878412) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 12617187388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3277173) (lf 7748542339243313807416) (lf 872488965)) (node (lf 129204227498123) (lf 1008892084880834588) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107210014928) (lf 9003074034455920082956) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 927837190347636870) (lf 1080953531236483100) (lf 8707809073069113884752) (lf 927837190347636870)) (node (lf 64324987412501) (lf 7822203208151649861676) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 945870283775557712) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956185273) (lf 9003056024455457079316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 878304194132918326) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 1116998268757737524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 15570108424) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105593) (lf 134148203937828) (lf 2105593) (lf 2105593))) (node (node (lf 1581217) (lf 774704900767711248) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 122608700391432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 6936723446222775697420) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 129755660517446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 89620666875920) (lf 8560181066288524214332) (lf 11208351879)) (node (lf 59927477723173) (lf 7822194198753371848744) (lf 59927477723173) (lf 59927477723173)) (node (lf 794705) (lf 14966931530) (lf 794705) (lf 794705)) (node (lf 16846315731) (lf 101165002326036) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 1116985077504344104) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8855274919476792344620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 1062977062656868447) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 13556596772) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 963877535123947578) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 8265006136212335362102) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 103359999082504) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 103365502009386) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 1116985074618007568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047159877) (lf 134155384815624) (lf 7047159877) (lf 7047159877)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603)) (node (lf 3424585) (lf 16375513176) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 116559171977232) (lf 7674755369545411149892) (lf 11476770955)) (node (lf 61026049810471) (lf 1008898681950601256) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 16376389748) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 7748434233061047418900) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 981891932693938220) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 8855446056262632734764) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765570287405265141786) (lf 801722100888010760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2007229) (lf 1062947375842476068) (lf 2007229) (lf 2007229))) (node (node (lf 270359) (lf 1080969474624847936) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 8265123235300205346880) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1044946171204288520) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 11946098738) (lf 3473693) (lf 3473693))) (node (node (lf 8486322021408760414342) (lf 136347495333904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206509461643) (lf 12819005460) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057823917) (lf 7748479264659274694668) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293523) (lf 9002893911361545863218) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 9003074055346641010738) (lf 1597573)) (node (lf 127555698237606) (lf 7600833263271384809500) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465414) (lf 6376063012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184976) (lf 8707773006888699510796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 774704907278172292) (lf 837759151358033948) (lf 1044943972181147718) (lf 774704907278172292)) (node (lf 1089973376620322978) (lf 8265096200508301541416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158293) (lf 945864779774967878) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305946681) (lf 7748542319452104507412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10738647188) (lf 1116999921649516590) (lf 10738647188) (lf 10738647188)) (node (lf 1531963) (lf 1116992771199516724) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 846767993437601800) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 1044943972181000228) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 1117010368419266646) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 12818087944) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 828739301008506892) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 108864805060676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1044936275599753272) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 8264979100320919928860) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 12819300408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 882786895388770324) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907356971112272592904) (lf 783718705078321192) (lf 1099005860212703320) (lf 82209907356971112272592904)) (node (lf 31339638464533) (lf 927836086473228332) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1062963868517261392) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933496) (lf 846767993437601828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1117005965339246644) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 891810587452260360) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249018097) (lf 97867675353126) (lf 17249018097) (lf 17249018097))) (node (node (lf 319523) (lf 774711497837576208) (lf 319523) (lf 319523)) (node (lf 5973270597) (lf 111057050353672) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465828) (lf 7674611223571009454092) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 127556905664586) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 107213926793232) (lf 8560235109484052758588) (lf 13356032135)) (node (lf 103915460059277) (lf 8855211866882985787432) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223377) (lf 14094426194) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 111060607123476) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 107213926858796) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 8265069181109560524844) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348821) (lf 9395339272) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846332093) (lf 15570108452) (lf 16846332093) (lf 16846332093))) (node (node (lf 12684861595) (lf 1080966176089964602) (lf 12684861595) (lf 12684861595)) (node (lf 12685107357) (lf 8855401025763917086774) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 909834881834975240) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 127554758180906) (lf 3211529) (lf 3211529))) (node (node (lf 30239321546759) (lf 954857684640038928) (lf 30239321546759) (lf 30239321546759)) (node (lf 5973352457) (lf 9396019212) (lf 5973352457) (lf 5973352457)) (node (lf 16040943787) (lf 7748434228663000907788) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 6936804531906789441586) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11476885643) (lf 119859854393360) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 131403384971431) (lf 7822239234749645635624) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 1062972119552196658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 9002812830075578630164) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1116987276527599660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 1008901980485484590) (lf 66524279136297) (lf 66524279136297)) (node (lf 16846119123) (lf 1044916484389896200) (lf 16846119123) (lf 16846119123)) (node (lf 1056887) (lf 1062950674377408548) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 954876383787122766) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 8043744299713359953998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 1044949469739221000) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 103366441533496) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 1008919572671741968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 909808494965243924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 8560181060790966075442) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 9002857885863061717048) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 8264916049926136627228) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912858300615) (lf 129749620613156) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188991568) (lf 945832893468000268) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 9003056051943247773766) (lf 3154255887)) (node (lf 33538930286643) (lf 8855401018067335692328) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 1044943978019749958) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 936830092259754004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12349341844) (lf 116561319460916) (lf 12349341844) (lf 12349341844)) (node (lf 94905178124558541550665754) (lf 1008908577555300404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 12348489736) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 111056580591652) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 1080983770423492698) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 1564680) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121098345) (lf 909804095509135372) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 13154058308) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7453367414664683094076) (lf 4630814725)) (node (lf 1417261) (lf 8855392004271011168284) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 14966816828) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 1044916484390027284) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512712200) (lf 819747502097350696) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325524299813) (lf 1008900880973856812) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 1044950569250971730) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 828755793682972708) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1116992774085738550) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 1080980466318344244) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 1098976173398310920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 114360350015526) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 837761893560287248) (lf 1400995) (lf 1400995)) (node (lf 7047094343) (lf 6376062984) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465768) (lf 103363488743436) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375425) (lf 127557308317776) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751602697) (lf 100066497314832) (lf 9003056046445689634876) (lf 2751602697)) (node (lf 103365704237196) (lf 8855220874082240544808) (lf 103365704237196) (lf 103365704237196)) (node (lf 7583965201) (lf 1826904) (lf 7583965201) (lf 7583965201)) (node (lf 112434528969722038816768052) (lf 127553281785876) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 878307491996762156) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 8855392013067104190508) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 76971719622664) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248985325) (lf 846774590507466788) (lf 17248985325) (lf 17248985325))) (node (node (lf 10805813389) (lf 927848738507571264) (lf 10805813389) (lf 10805813389)) (node (lf 12684992669) (lf 7822284280641524072506) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 1062957271447273480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 8707709972986590625834) (lf 3490065) (lf 3490065))) (node (node (lf 96218610196615) (lf 1116987273641295888) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460473105837752328) (lf 945832893937762316) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 9224444023324234301610) (lf 7305739392490930634764) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 9002839868166017318962) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 131954482479120) (lf 945863679793578052) (lf 1155085)) (node (lf 1071961176664260774) (lf 7822257249148155150376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 122608163684412) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7748479269057321205780) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 837765199141748782) (lf 1237139) (lf 1237139)) (node (lf 66524816023593) (lf 7822284274044454305838) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 294920) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 1044938474622779428) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 8855419056655101018196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 134148203937800) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 114361557975096) (lf 3195173) (lf 3195173))) (node (node (lf 31338833158153) (lf 1008926169741606928) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436432397) (lf 122605479329812) (lf 5436432397) (lf 5436432397)) (node (lf 16175194347) (lf 882782498684698636) (lf 16175194347) (lf 16175194347)) (node (lf 3473755) (lf 909824987169898546) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 8560226096787239862322) (lf 155655)) (node (lf 10920940896786378440712) (lf 8855193845887406506012) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436383245) (lf 778276) (lf 5436383245) (lf 5436383245)) (node (lf 16040943791) (lf 891789697939456012) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 1098986069003272260) (lf 3020136461)) (node (lf 32439284441139) (lf 8265006128515753967656) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 107758515585092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 882786896731209748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 954870335063883822) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297257) (lf 8855392014166615818286) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794261) (lf 111055640756232) (lf 1794261) (lf 1794261)) (node (lf 2105583) (lf 936856480001851428) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 1008922877850550356) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 8855419057754612645974) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 666609716570521612) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 107764756545596) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3506545) (lf 9002893914660080746552) (lf 1597587)) (node (lf 129204361732267) (lf 864776894657495068) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 11409285162) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856721) (lf 1062926485121859596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 1062960569982320714) (lf 11745222791)) (node (lf 64325524299827) (lf 9150593959243499175976) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443416787) (lf 111057050468426) (lf 16443416787) (lf 16443416787)) (node (lf 141303956283625) (lf 1044916484390453268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 136350381572148) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 981890277923356724) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450662480) (lf 13959299080) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 8657969249) (lf 1062964968028782628) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 122608163454984) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1062926485121433612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 115462009143366) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3359103) (lf 7453376421863937851452) (lf 1105927)) (node (lf 59927477723179) (lf 6862963506918730334248) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 13288333382) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 93468420816916) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1008898686447255592) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 127550328922200) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 12616957988) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478020865789331144716) (lf 954865386523361338) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738221912093) (lf 1117015860944044084) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 882808885621522440) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 8560136018197622521894) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044227608610) (lf 981877083783626768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973352517) (lf 129749620613128) (lf 5973352517) (lf 5973352517)) (node (lf 7315742763) (lf 9395961868) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 134154512400466) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 107215269134352) (lf 8560181070686570725444) (lf 5033517067)) (node (lf 129754989961356) (lf 954855485616848936) (lf 129754989961356) (lf 129754989961356)) (node (lf 131956429430990) (lf 15839518828) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662549) (lf 7305712375291212873748) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840616371454885892) (lf 963864889196724268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 9150548925446248644652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 747678904554258440) (lf 8120967257) (lf 8120967257)) (node (lf 2105533) (lf 945853783786012708) (lf 2105533) (lf 2105533))) (node (node (lf 12684861581) (lf 981891934036115520) (lf 12684861581) (lf 12684861581)) (node (lf 516143) (lf 8855392024062220468288) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1062958370958917640) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 107764085456946) (lf 3326229) (lf 3326229))) (node (node (lf 6715398561535624495238) (lf 116553870114832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107521035) (lf 81370236092436) (lf 6107521035) (lf 6107521035)) (node (lf 132507057873069) (lf 7231970430594467725324) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490127) (lf 7748515314347014651954) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 9002956961756329164850) (lf 1138821)) (node (lf 127555698237606) (lf 6715389547731715719196) (lf 127555698237606) (lf 127555698237606)) (node (lf 1495254455284219916) (lf 108864469516324) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 8855513644349823500462) (lf 7674755338759085572108) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 89620667072540) (lf 936857580050448454) (lf 85771370446980)) (node (lf 92487031319405306755432466) (lf 8855364989270316662824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 1098986074036666436) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 8560181044298291658772) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 1008913530592428078) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 954863182198259764) (lf 16711688377) (lf 16711688377)) (node (lf 1843357) (lf 129749620129800) (lf 1843357) (lf 1843357)) (node (lf 2056431) (lf 1098986069003108388) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 1008923975214694486) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 122604941836296) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 765688905285795852) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 127555966140476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 8707773031077955321912) (lf 1409359877)) (node (lf 129205167055019) (lf 1080949679992504348) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 12819251250) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837160) (lf 9932406804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898509) (lf 1080971123422527516) (lf 1098992666073038928) (lf 44531361898509)) (node (lf 33538930286629) (lf 819749693805723692) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443416773) (lf 945870277333106768) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410315284712) (lf 9003074038853966594068) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 864791194952532022) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 954876376337989684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 15838576648) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105585) (lf 1099005860212703268) (lf 2105585) (lf 2105585))) (node (node (lf 1843361) (lf 85765396856848) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 108864469516296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 9002758782482003574796) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 134153707094086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 107212852920336) (lf 7748542341442337062972) (lf 13355835527)) (node (lf 59926403915789) (lf 7895981175048344272936) (lf 59926403915789) (lf 59926403915789)) (node (lf 925777) (lf 13960208464) (lf 925777) (lf 925777)) (node (lf 16846315699) (lf 103364025614356) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1116999921246863400) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7822284272944942678060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1099008066416705644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 13959299108) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361557) (lf 981886984287633466) (lf 10537361557) (lf 10537361557)) (node (lf 12953559227) (lf 9150449851752004452406) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 1044938474622779400) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 107763548586026) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 94561490010128) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 666609717040283660) (lf 5973254153) (lf 5973254153)) (node (lf 15906726091) (lf 6789203536828359393292) (lf 15906726091) (lf 15906726091)) (node (lf 3457353) (lf 129757942218856) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624254603) (lf 116561319460880) (lf 7748542345840383574084) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1080956277062271016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 882810542271004722) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443547861) (lf 801722103438393364) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312389) (lf 1008900885470511148) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136309) (lf 9150593961442522431532) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002650) (lf 828743699054886920) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1941693) (lf 1098976173398310948) (lf 1941693) (lf 1941693))) (node (node (lf 270351) (lf 1080971125838446656) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 8855446067257749012544) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1062960569982205960) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 127555295051826) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 864791188308672528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 9932890132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177901) (lf 846753701665669132) (lf 16175177901) (lf 16175177901)) (node (lf 3342675) (lf 7453376416366379712562) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 7674692312553558081592) (lf 1138823)) (node (lf 15570763945) (lf 7822194192156302082076) (lf 15570763945) (lf 15570763945)) (node (lf 100948774286038799349235726) (lf 14965997604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510992464) (lf 9002920912068589207564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 94568470126724) (lf 878304192388087836) (lf 1062958370959065158) (lf 94568470126724)) (node (lf 1089971177395601554) (lf 8855392010868080934952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610181) (lf 108864469663814) (lf 64327403610181) (lf 64327403610181)) (node (lf 66527500640313) (lf 909808494495481876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402580) (lf 102265520603188) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064487979) (lf 864793387331960884) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1098969576328445960) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1062958370958917668) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 1008926174237950042) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 696389) (lf 6375637000) (lf 696389) (lf 696389)) (node (lf 8121032807) (lf 846753699786424332) (lf 8121032807) (lf 8121032807)) (node (lf 3457325) (lf 111063828348996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1062950674377670712) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8855274910680699322396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 12348809272) (lf 1712209) (lf 1712209)) (node (lf 1153054011597586640) (lf 891794094777729044) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10035389073414974177288) (lf 92362466721827) (lf 1099008059235991640) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 954857684640104492) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 1098992671106433104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315186360) (lf 1062940778772611108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 963886874261880884) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 909824986230177800) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 101166210285606) (lf 17249018081) (lf 17249018081))) (node (node (lf 352291) (lf 783718697226534928) (lf 352291) (lf 352291)) (node (lf 7047012421) (lf 114362027737096) (lf 7047012421) (lf 7047012421)) (node (lf 9150666052579048063144) (lf 9002776796880513089548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 129755928952906) (lf 3391803) (lf 3391803)))) (node (node (node (lf 891803995751956615) (lf 95668450738192) (lf 1044938474623008828) (lf 891803995751956615)) (node (lf 130304812884139) (lf 9150359772062875484200) (lf 130304812884139) (lf 130304812884139)) (node (lf 7583965201) (lf 14093639762) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 114359142055956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 819749701120606252) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 882782497342062600) (lf 5973401685) (lf 5973401685)) (node (lf 2056429) (lf 15838576676) (lf 2056429) (lf 2056429))) (node (node (lf 88521223348365) (lf 1116994973108994106) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557073053) (lf 9150548930943806783542) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 936856480001851400) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 129753781469226) (lf 3375377) (lf 3375377))) (node (node (lf 56628540153895) (lf 981879282806915088) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094281) (lf 14966423564) (lf 7047094281) (lf 7047094281)) (node (lf 16846250187) (lf 8560090967907697573900) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 7231952437086679138354) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624369291) (lf 123156241842192) (lf 936856480538820676) (lf 13624369291)) (node (lf 131403384971407) (lf 8264961092519480180776) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 936853738202202168) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 8707691946493453205524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 95668450787374) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 1116988373152989230) (lf 35737953542185) (lf 35737953542185)) (node (lf 14698569883) (lf 1062930883167813640) (lf 14698569883) (lf 14698569883)) (node (lf 1056879) (lf 1098979471933243428) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 963883583041880142) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 8265105231896812109908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 1044950569250865160) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 107764488110136) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 1080980466318344208) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 936830092729516052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 9002902918560800620594) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 7305793459875714990136) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 8855211860285916020764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 129757338239012) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 8560235083095773691916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 7748569370736682729546) (lf 5301739535)) (node (lf 31339638579237) (lf 9150548923247225389096) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 1062972120894373958) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 113643749955258445145505848) (lf 8707800032884510294036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 117660831105076) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1080966172666970164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 12616957960) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1062960569982205988) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 778248) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642281) (lf 936825693676011532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 127556503011396) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 7748515319844572790844) (lf 10000375941)) (node (lf 33538124898341) (lf 8043744272225569259548) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 13154902084) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 1062930883167944724) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 837761900606865448) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 1080958476085526572) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 1062964968028889170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 846770192460890148) (lf 2056435) (lf 2056435))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 1008923970718318644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 882806686598234120) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 115459861659686) (lf 17248821441) (lf 17248821441))) (node (node (lf 1466531) (lf 864783491727163408) (lf 1466531) (lf 1466531)) (node (lf 5436399625) (lf 14965997576) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621449384) (lf 107761535320076) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408193) (lf 129756331606096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 107214597963792) (lf 9003074060844199149628) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 9150368779262130241576) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192721) (lf 15570821224) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 134150351650836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10182836931262867980292) (lf 927836092177694764) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 9150539918246993887276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 1044912086343319560) (lf 8120901719) (lf 8120901719)) (node (lf 2105589) (lf 882803388063301668) (lf 2105589) (lf 2105589))) (node (node (lf 12684894365) (lf 954868685058244672) (lf 12684894365) (lf 12684894365)) (node (lf 864795044787617948) (lf 8265006138411358617658) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 1098986069003108360) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8560235099588448108586) (lf 3522833) (lf 3522833))) (node (node (lf 127005338443943) (lf 954858784151683088) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593280008) (lf 76972190007308) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1941613) (lf 7453313345080875483148) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 846774592386596914) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1946263563) (lf 136350381572112) (lf 8707809066472044118084) (lf 1946263563)) (node (lf 1071961176664260750) (lf 8855274917277769089064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 1004411581708681284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 846758099712180244) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 864786796906020910) (lf 1237127) (lf 1237127)) (node (lf 106115288719529) (lf 7822347324439237607470) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 97859890610184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 1062952873400696868) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 963886879429279828) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 8855446078252865290324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 1062977062656868360) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 12348751928) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999397) (lf 1080987063388209168) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 1044916484390510612) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 8560172032700990390284) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 8560199075189475590194) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 9002947954557074407474) (lf 155659)) (node (lf 10920940896786378424328) (lf 9150341751067296202780) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7315529741) (lf 1826852) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 8560181039900245147660) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 9003074065242245660740) (lf 95118293049483)) (node (lf 30240126951443) (lf 8855301938875533361192) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 122608700555332) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 9002893894868871446548) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 9150539919346505515054) (lf 16711622839) (lf 16711622839)) (node (lf 1794205) (lf 114354578292744) (lf 1794205) (lf 1794205)) (node (lf 2105567) (lf 945863679390810148) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 1080980471888609364) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 9150593984532266614870) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8559955859918876213260) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 111063291478076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7453376419664914595896) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 954848888547082268) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 14966669354) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347153) (lf 1098955282677694476) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706439) (lf 1008895937198424092) (lf 1098989367538155594) (lf 13892706439)) (node (lf 29140480991253) (lf 9150666016837537234984) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 122609103208522) (lf 14295916693) (lf 14295916693)) (node (lf 141303956283577) (lf 1062930883168370708) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 136352529055796) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 1008911876090232884) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738332016672) (lf 14093533192) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 8657969217) (lf 127550328864804) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 1117024659922944112) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 107764957872136) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 1098955282677268492) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 13288276038) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 7674737350748855124028) (lf 2617319431)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 13557555274) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 8707628896098669903892) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 7084387488397454164012) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 129749620613208) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 13153894436) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478020867438799912972) (lf 954870335869190202) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33538661785629) (lf 1117024657037197364) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 891816085010481160) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 9003074048749571244070) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 1008898681950502928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094341) (lf 129757338238984) (lf 7047094341) (lf 7047094341)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 15570108504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 113260637044752) (lf 8707755023276515573828) (lf 9597722763)) (node (lf 1433647) (lf 963862685005807656) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 16376127604) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712114405) (lf 7453286327881157722132) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981059645553156100) (lf 963877534184423468) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 8265123224305089069100) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 765693303332175880) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 97862440861732) (lf 2007277) (lf 2007277))) (node (node (lf 6936696433977169445004) (lf 1008911880586788928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 9150539929242110165056) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 1098987168514752520) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 114361155321906) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707362447522) (lf 123151745187856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 122605478903828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 7305757406889440149516) (lf 15906726061) (lf 15906726061)) (node (lf 3539279) (lf 882803389405626418) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1098976173398622258) (lf 1204357)) (node (lf 15570641062) (lf 6862963500321660567580) (lf 15570641062) (lf 15570641062)) (node (lf 1495254455284170764) (lf 111057050353700) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1974385) (lf 7748542315054057996300) (lf 1974385) (lf 1974385))) (node (node (lf 94567463469188) (lf 107212853116956) (lf 8560226107782356140102) (lf 94567463469188)) (node (lf 133603213631667) (lf 9150512894450206359592) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 936857586962661446) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077785) (lf 8707754996888236507156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458901) (lf 1080959579020197934) (lf 12416458901) (lf 12416458901)) (node (lf 16711622825) (lf 963870381587218484) (lf 16711622825) (lf 16711622825)) (node (lf 1745053) (lf 134148203511816) (lf 1745053) (lf 1745053)) (node (lf 2056415) (lf 909835981346619428) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 81370235961352) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 9395535884) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 129754989428796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 9002947957855609290808) (lf 2483101701)) (node (lf 129204361715851) (lf 1116978477548339228) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297806) (lf 11946156082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1085498367919587536) (lf 801722100888141844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361882121) (lf 1116999920441557020) (lf 1044950569250914386) (lf 44531361882121)) (node (lf 33538930286613) (lf 837764092583641132) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 114362027802704) (lf 14295802005) (lf 14295802005)) (node (lf 9445854497302812360888) (lf 765703198936973348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 878307492667850806) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1008919572671742004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821457) (lf 16375513096) (lf 17248821457) (lf 17248821457)) (node (lf 2105569) (lf 1099008059235991588) (lf 2105569) (lf 2105569))) (node (node (lf 15101075617) (lf 954848888546885648) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 108858027065352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 93467883945996) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473719) (lf 114362765934666) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 92369915805712) (lf 8560226102284798001212) (lf 11208417415)) (node (lf 59927477723149) (lf 8043555127638289121320) (lf 59927477723149) (lf 59927477723149)) (node (lf 663569) (lf 13959422032) (lf 663569) (lf 663569)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 8855301941074556616748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 666609712007053320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846332141) (lf 14093533220) (lf 16846332141) (lf 16846332141))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 8855392018564662329398) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 1098981670956531720) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 114360618450986) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 837764092583575568) (lf 30239724216359) (lf 30239724216359)) (node (lf 7046995977) (lf 76972189581324) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 6936777489418304241676) (lf 15906726059) (lf 15906726059)) (node (lf 3539273) (lf 134155988795496) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11476787339) (lf 117660831105040) (lf 909834882774548548) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1116985074618105896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 891817741525762098) (lf 63228026200147) (lf 63228026200147)) (node (lf 1117027414004498644) (lf 8560090972305744085012) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14295474325) (lf 1008913530458210348) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 9150666019036560490540) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696389844702937114) (lf 846758097832804360) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153058959936815292) (lf 846777889042399268) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 221207) (lf 1116998271643877440) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1098989367538040840) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 129754318340146) (lf 3522845) (lf 3522845))) (node (node (lf 1384489) (lf 1116992771199516688) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 14966489108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 8707709956493916209164) (lf 15906676909) (lf 15906676909)) (node (lf 3391829) (lf 7748524321546269409330) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 846777890921480248) (lf 1204359)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 127556167467044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242064) (lf 7748569336651822268428) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1098987168514900038) (lf 1171471)) (node (lf 1089973376418857106) (lf 9150539916047970631720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972254741) (lf 108858027212870) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943320) (lf 8707773011286746021908) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12349259924) (lf 105564055535668) (lf 12349259924) (lf 12349259924)) (node (lf 32439015923739) (lf 954865381221548084) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1098971775351734280) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1098987168514752548) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 14965571592) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274537) (lf 882782497342259212) (lf 7047274537) (lf 7047274537)) (node (lf 3359023) (lf 114362363281476) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 8265006121918684200988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 663631) (lf 12819333180) (lf 663631) (lf 663631)) (node (lf 1990771) (lf 909808493555646484) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728588) (lf 92369915904040) (lf 9003074085033454960744) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 963864884029063212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 115455096979538) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 11408850980) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 981901273039798324) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 945853783786012680) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 103365233573926) (lf 17249018049) (lf 17249018049))) (node (node (lf 417827) (lf 92362466721808) (lf 417827) (lf 417827)) (node (lf 4765294601) (lf 115455096930312) (lf 4765294601) (lf 4765294601)) (node (lf 1080992019110461608) (lf 97865930522636) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 115462680232016) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1140924423) (lf 10939170832) (lf 1062952873400926268) (lf 1140924423)) (node (lf 130303739125901) (lf 783718697629237288) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096337) (lf 1564760) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316468) (lf 115458653700116) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7748434236364146507923) (lf 837764099630121004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8043735273822407524396) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 891789696731021320) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846266557) (lf 16375513124) (lf 16846266557) (lf 16846266557))) (node (node (lf 103914654638229) (lf 1116999922454822970) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 9150593966940080570422) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 107758045659144) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 6789203553321033809962) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120682653817520134) (lf 1008900880973791248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159817) (lf 909832137485139980) (lf 7047159817) (lf 7047159817)) (node (lf 16846250155) (lf 9002812825677532119052) (lf 16846250155) (lf 16846250155)) (node (lf 3375437) (lf 7453313365971596410930) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13624500363) (lf 123158389325840) (lf 8560226106682844512324) (lf 13624500363)) (node (lf 131403384938639) (lf 8855256902879259574312) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 1098983324787834936) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 819750800632234030) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023605) (lf 7822239238048180518958) (lf 66524816023605) (lf 66524816023605)) (node (lf 16846119115) (lf 1098959680723648520) (lf 16846119115) (lf 16846119115)) (node (lf 1056863) (lf 936852081955274788) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 8855401042256591503444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 127550328864776) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 108863999754296) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 981902372551442448) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432453) (lf 945837291984273428) (lf 5436432453) (lf 5436432453)) (node (lf 7584210991) (lf 7674728317161321299980) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 7674755359649806499890) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 7453367412465659838520) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 9150359765465805717532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300559) (lf 12819152934) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 8707809035685718540300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 954870333855924252) (lf 8707800062571324244042) (lf 5301985295)) (node (lf 64325255864371) (lf 8855419032465845207080) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544182333624451366932) (lf 1098987173548294214) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905775554793) (lf 9002947938064399990804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 123156241842228) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 1116994970222805044) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 13153894408) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 114355115524132) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 1080987066810892384) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 105015306240008) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161833) (lf 945832893064970252) (lf 7584161833) (lf 7584161833)) (node (lf 3522863) (lf 129755526299716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 882808886963765308) (lf 13221601413)) (node (lf 24741897609229) (lf 6420241649148895789096) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 13154115652) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 1098959680723779604) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 864783498371137576) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 1116987273641361452) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1062972121699680338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 936842186350477348) (lf 2056427) (lf 2056427))) (node (node (lf 10477894764999764770828) (lf 864793393975787578) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33539064438813) (lf 1008926169741606964) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 891813885987192840) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 11140792358) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 927833887449874448) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159879) (lf 127556167467016) (lf 7047159879) (lf 7047159879)) (node (lf 1925227) (lf 108861046964236) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 134154378182736) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 102265520603152) (lf 7453376426261984362564) (lf 1138699)) (node (lf 129753983303820) (lf 819747494782468136) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353743) (lf 15570108511) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724918087123332661300) (lf 6789203541226405904404) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10182981046450943836164) (lf 927848737165393964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 8043744281021662281772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1062926485121237000) (lf 6510288981) (lf 6510288981)) (node (lf 17248985277) (lf 891810587452260388) (lf 17248985277) (lf 17248985277))) (node (node (lf 103914386137229) (lf 954870336271843392) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 8855301948771138011194) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 936857579513495560) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 9003074050948594499626) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 100059182432272) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 122604942458892) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 7748461250260765179916) (lf 7584194605) (lf 7584194605)) (node (lf 3408207) (lf 8560136024794692288562) (lf 3408207) (lf 3408207)))) (node (node (node (lf 24740957921293) (lf 136352529055760) (lf 9002956971651933814852) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 9150422822457658785832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 909834883244310596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 8707709960891962720276) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 878307492130979886) (lf 1499287) (lf 1499287)) (node (lf 12953526455) (lf 7896161322331974303790) (lf 12953526455) (lf 12953526455)) (node (lf 15101288661) (lf 103358119837704) (lf 15101288661) (lf 15101288661)) (node (lf 115457138689183988937637950) (lf 1098981670956531748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 963886881576763476) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 9150593983432754987092) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 1099005860212703240) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 6346436651858344083484) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 1062930883168428052) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 8707745985290935238668) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 9002920932959310135346) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 945853784188928050) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 6420241642551826022428) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315431437) (lf 105015708942372) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 8707754992490189996044) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 8707773038774536716358) (lf 95118293049477)) (node (lf 63225610018867) (lf 9150449844055423057960) (lf 63225610018867) (lf 63225610018867)) (node (lf 48933972369477) (lf 1044942872669577284) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 7453376399873705295892) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 981880387217866798) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 837769590141796404) (lf 12953526441) (lf 12953526441)) (node (lf 1843413) (lf 5905874952) (lf 1843413) (lf 1843413)) (node (lf 2105535) (lf 107758045659172) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 1117009268907638868) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 9150666042126304673878) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 9002677717688710758412) (lf 16040911047) (lf 16040911047)) (node (lf 3506473) (lf 114361826410556) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1089541) (lf 3178869) (lf 891813887195267128) (lf 1089541)) (node (lf 129205167038635) (lf 963856087936040988) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 1044928579018416170) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 9003056020057410568204) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892968591) (lf 1008913529384468508) (lf 9003074068540780544074) (lf 13892968591)) (node (lf 64324987412517) (lf 783720896652492844) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 1044946171204460618) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641238713) (lf 8707908119275567382548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 1080969471201902644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450662432) (lf 720904) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657838145) (lf 129749620555812) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813469) (lf 756690501989793808) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 107758515421192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 6567788564747913576460) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 127556637229126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 891816086218522684) (lf 4764803079)) (node (lf 33538124849165) (lf 7600833269868454576168) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 13556768842) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 97866467393556) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1080956280485314600) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 7822257251347178405932) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 134155384815704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 13288128548) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 963872585778118714) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187757) (lf 7822284278442500816950) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990887) (lf 936852081955274760) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 101166478721066) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 1080956277062172688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436383241) (lf 134153237331976) (lf 5436383241) (lf 5436383241)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (node (lf 3375433) (lf 15838576728) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10403029131) (lf 113262784528400) (lf 9002902928456405270596) (lf 10403029131)) (node (lf 25841409253391) (lf 981877083783725096) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107962577) (lf 16375513183) (lf 16107962577) (lf 16107962577)) (node (lf 16712114389) (lf 7674647256766074994708) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537312403) (lf 981879287706239020) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 8855419034664868462636) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844703002698) (lf 9932275720) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443613373) (lf 1044932977064558628) (lf 16443613373) (lf 16443613373))) (node (node (lf 270363) (lf 1008913531800387648) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 9150548936441364922432) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 111056580591624) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 115460666966066) (lf 3391773) (lf 3391773))) (node (node (lf 8486285992611741450374) (lf 131948911951888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 765693306889125908) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 7453331359479384997900) (lf 16175177957) (lf 16175177957)) (node (lf 3162451) (lf 8707746006181656166450) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 9003056040948131495986) (lf 1335429)) (node (lf 127555698237606) (lf 7084324429206577840156) (lf 127555698237606) (lf 127555698237606)) (node (lf 1695823) (lf 114355585286180) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 909804096448970764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 94568470126730) (lf 878301993364799516) (lf 945864779305205830) (lf 94568470126730)) (node (lf 837769598262853778) (lf 7896161319033439420456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 1004417079401119814) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 9002902902068126203924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402580) (lf 1116988376039227438) (lf 101165808402580) (lf 101165808402580)) (node (lf 1116998273120780456) (lf 1008906378532012084) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123159933780124) (lf 11140382728) (lf 123159933780124) (lf 123159933780124)) (node (lf 2056383) (lf 108857557303332) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 122605478772744) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 801717702841630732) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 134153036005436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 9002956965054864048184) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 7084387479601361141788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 14966734898) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 846758097832935444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10035172900632860393480) (lf 774711505823563816) (lf 1062977062656868440) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 864785690750517292) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443416725) (lf 114355585351760) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 11140382756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 954870335600754742) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 1080977167783411764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 882803388063301640) (lf 15101206689) (lf 15101206689)) (node (lf 2105537) (lf 93469628776486) (lf 2105537) (lf 2105537))) (node (node (lf 303139) (lf 1116978477548142608) (lf 303139) (lf 303139)) (node (lf 5436399685) (lf 122608834625544) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803241) (lf 6936741460621285212172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 13556711498) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 94568939094032) (lf 9002947960054632546364) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 8264916056523206393896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096337) (lf 14966980688) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 94568939159596) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 9150449846254446313516) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 76968229961736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 720932) (lf 2056437) (lf 2056437))) (node (node (lf 10537361549) (lf 1008913531397734458) (lf 10537361549) (lf 10537361549)) (node (lf 12685107373) (lf 9150539923744552026166) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 891820483057057800) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 11409227818) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 864785690750451728) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159889) (lf 12818939916) (lf 7047159889) (lf 7047159889)) (node (lf 16040943819) (lf 7305712370893166362636) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 134156257230956) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624270987) (lf 119857706909712) (lf 8707773037675025088580) (lf 13624270987)) (node (lf 96218744414351) (lf 7084369471799921393704) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 122607492595762) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 8707664924895688933396) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1080958479508570156) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 954858784151732270) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698569931) (lf 81369766199304) (lf 14698569931) (lf 14698569931)) (node (lf 1056891) (lf 936849882931986468) (lf 1056891) (lf 1056891))) (node (node (lf 221199) (lf 1116999922857476160) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 8855392031758801862734) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 114355115524104) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 134152364916786) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 1116998268757737488) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 882786897200971796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 9002857861673805905932) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424597) (lf 891810588660383794) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 8560136028093227171896) (lf 1335431)) (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 127550328922148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323209296) (lf 8707800028486463782924) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140973579) (lf 878307490923020316) (lf 8707908146763358076998) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 8265105207707556298792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 122608834773062) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943288) (lf 9002920916466635718676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12349341846) (lf 107215269134388) (lf 12349341846) (lf 12349341846)) (node (lf 67623924949035) (lf 963872580610506804) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 11945787400) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 945866977925742628) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1080983768276009050) (lf 2214830097) (lf 2214830097)) (node (lf 125358554259650) (lf 105014769303560) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121032805) (lf 891789696731217932) (lf 8121032805) (lf 8121032805)) (node (lf 3408175) (lf 115461874925636) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 7305793462074738245692) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8855301932278463594524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223439) (lf 12617244732) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 936830091722522644) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 92363473453096) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538661720085) (lf 981879282806980652) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 1044950575089516626) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 801734195516096548) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1008922871206674484) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 97862440861704) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 107763280150566) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368227) (lf 819747494782369808) (lf 1368227) (lf 1368227)) (node (lf 5973352519) (lf 122609640030216) (lf 5973352519) (lf 5973352519)) (node (lf 1117020816129425576) (lf 101164465455116) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 13959364688) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924421) (lf 13086654480) (lf 1098981670956761148) (lf 1140924421)) (node (lf 130304812884109) (lf 7822203205952626606120) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223377) (lf 778328) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087124272185396) (lf 9932832788) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 909804095508938760) (lf 6510288983) (lf 6510288983)) (node (lf 2056381) (lf 828760191729549348) (lf 2056381) (lf 2056381))) (node (node (lf 10805813397) (lf 927847087293972544) (lf 10805813397) (lf 10805813397)) (node (lf 12953559197) (lf 9150666024534118629430) (lf 12953559197) (lf 12953559197)) (node (lf 1597603) (lf 1044942872669356040) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 9002839863767970807850) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 1080958476085461008) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532535098593296452) (lf 936825694683004940) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15772246187) (lf 7231952416195958210572) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 8707691962986127622194) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7453250302387237781643) (lf 131952334995472) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 9150404808059149271080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 936852082962071612) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 7674692292762348781588) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 7822257252446690033710) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698504347) (lf 93461307228168) (lf 14698504347) (lf 14698504347)) (node (lf 1007735) (lf 103359999082532) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1080977171206242382) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 9150548947436481200212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 129749620555784) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 111063023042616) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 1008923970718318608) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529803) (lf 81370236518420) (lf 7315529803) (lf 7315529803)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 7748542335944778924082) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 7748515317645549535288) (lf 1597579)) (node (lf 102816082665643) (lf 7822203199355556839452) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967751) (lf 1062972118746890278) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192074449) (lf 9002956940865608237068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 8707809069770579001418) (lf 11745222795)) (node (lf 33538661834789) (lf 9150566937645734903848) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308436063486509076) (lf 936859779543466058) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775554745) (lf 945837291514511380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 123158389325876) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 954868679756480564) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 13288128520) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 1098992666072973348) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1080987068958376032) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 122607492284424) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 76971719819276) (lf 8121032745) (lf 8121032745)) (node (lf 3162419) (lf 134153572876356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8560172059089269456956) (lf 13221666949)) (node (lf 59926403964965) (lf 774711498374479912) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 14966882372) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 91269397528596) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 878307491728326696) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 7084369473998944649260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 1098993770618060882) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056411) (lf 11945787428) (lf 2056411) (lf 2056411))) (node (node (lf 10478020867438799962132) (lf 878307492936286266) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738221977645) (lf 1117012562409111604) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 101160975794184) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139))) (node (node (lf 29139809902597) (lf 954855485616750608) (lf 29139809902597) (lf 29139809902597)) (node (lf 5973270537) (lf 127550328922120) (lf 5973270537) (lf 5973270537)) (node (lf 7449976939) (lf 111060070252556) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 14093582418) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885787659) (lf 107214866432016) (lf 7674737355146901635140) (lf 2885787659)) (node (lf 1062952877763674252) (lf 837761893560385576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034097870) (lf 15571083368) (lf 15034097870) (lf 15034097870)) (node (lf 16712114419) (lf 6936777493816350752788) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981059645553156114) (lf 954857689941966892) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1098955282677071880) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 909824986230177828) (lf 2105581) (lf 2105581))) (node (node (lf 10537312397) (lf 963877535526600768) (lf 10537312397) (lf 10537312397)) (node (lf 516155) (lf 8855392020763685584954) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 108857557303304) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 101167015591986) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360903) (lf 105557411659792) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107553867) (lf 1044912086343999500) (lf 6107553867) (lf 6107553867)) (node (lf 13429734148749317144620) (lf 8707691942095406694412) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440975) (lf 9002857882564526833714) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1946296333) (lf 756694358065217564) (lf 1044942872669519940) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 7822284270745919422504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 936856481008582724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 9002857866071852417044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 954858789453594670) (lf 1761431) (lf 1761431)) (node (lf 136902151184567) (lf 8043735274921919152174) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843419) (lf 107756703219720) (lf 1843419) (lf 1843419)) (node (lf 2105595) (lf 891820483057057828) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 981901280086278228) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 9150666041026793046100) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1099008059235991560) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999369) (lf 756690502795198492) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315480589) (lf 1062972117538930708) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 9002893890470824935436) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 7748569357542543196210) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p29862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb21d4c38b07510e961c583a4874f0e2c1d343ef871a0fba1f8c38d07e112061c78480898f147426344c98a3a13221bcc36506f10dee1b2837a86ef0d941bb44fb8a3613ea8d8c38b2369463618291b0a2ef06e48bb45578aae46328acc1a522b143fe28e90fea23706ec88d510986d244228e9c03d21ad0b4e0db82d2896300fc25851d18bfe18c213dc1e303d2162413d51cf819203c23b0c7fd0ec203823c2c8350f09473607f81108f5720d43d550e5a1ca0a228e5c5ff0c55472607e830f0229471e0d18110a38b04a40b251c383520df28e0d165105546fe02491b303cd46f62bb839ca37706ac08b51b98bc2179c2ac51b78e3209d40c951b580a2163c1d651b38146027c01251b186d219f407e82de9d07144439385269d033a0c244849709263a0274fc33723213a0e74f8491091a3a0a74fce9f093241e223fc38f08fd46be0cc8337023a04fa8d6c56f0b6d1db60cd880b027e1f143b65191834246428d5c1230d7211ac27551a98d820ca2295c5110a55469e26f84d5152d46962c285b6a34717ec2fc8558a3430da407e82daa33f200c419c835106546762c285b29c270fec2038e12a3373a14841848b20f911fe326847ea3330e3c1c484b2a32f1cac2f586ec9f873e7c72d848f1f8546560d5811288ff034c23f51938e56447c8c38558a3231444393852722560dca8c7c38d0bae15628c6c549003207a2195c3670655462e0bb8181021d1e3e3db878ea313032424051878b1a162438c4289836a0a228c2c24d1b19460e1c780c908fd4606360832aa23f1cac88f517f81fa0b8286ec1b70b0a07923cad0dd0f2945f604c826ca2f714e40ea874b10250cb61b3832ca2f30d9c360832ca2ef175c03a8234a2eb142c233427d86d609f28b9c2790c0f181c3018558a12306cc02f821ca0ff424483f83c120c142461e683b521210dfe39d837ea2e31c2437f86b2a2df03fc265516d82ee0604088516b8366018c10e516982ee060408b5167817e00d415e849121ee44028b2c7fd0ec11d8e3db87628e9f163c3a7516381b204fa8b0c4df0a4d457e1b2873b035a0dea8aec73b035a0df28adc5f506c60264135515986ae1cbc1be51578a221c8c22d8528a2ab1e243bb51538c72125c05e80e105121e7c3ae5151a0ee1ca438c45318e7614c28a7c6a10d521c628a6c49701c1452e031821aa293088411183f08f3f20f43cf45318a3206b42985147a28e15ac2b39084a28f3c242b18f0a82333b140f88f36822b04540bc8118a28b034c24142c986c20b22894c35d2251450e03583eca2831ee489fc8450f2938fe71581f11c7d44f62888529027a44ee400876790821d9a899c1a9213b03fc08b50778d7a1aec2ac40939d963ce40f88d22811f023c005809283cf06dc0f3506980d60fba3a7c1b70e9d385e7dd83fb1f59382e7059077226641a2705ce0b07fa0fec70b4e0ba13a101c705513986ca0dfa89bc16f016944d608f84eca2670ffc1fd8df4885b147c053842ca26301ac1f8512f8ade172c2f7512d8a220684894852922571f04403c809100d44a60d08374a24f00ec0618024a24b03f40d482fd022d448e35c8123063144861b386c9223f17e438c511d8a360d9c3658718873700fc1cd511b8c9a034c149483f8ac2071a3a8c779107e1d4288cc5ff0c5d445e15c824903911ad636087188d631ad438086b0a22b07f40e25113835e00cc12581c8a22306bc15c823b0391443e0d18112a21b02240a381530325442e19081928e8b1d14414865aa2131a1c08482dea20f02fc07051058c42186c38c5103892202fc07151018ad60af40e450ff8d0e042426550fd870e18dc05f8472a1f7038c87cc77b0ebf20643af50f78ef61d143af80e0a1eb1a743518718a1e700f41cd50f18bfa18ba877c17b02f209f438882e0a1db17fc13e50eb8a3214c2873c38d21cd0b4e2c2820705a601340f450e9821a18ce08581928c5b18b43818632a1cf175c03a83ee818b1b2419440c3818a030c0c950e58f3e20f4413442d8c1210b2871c36b04f5438628f86090861430e0dd90c2a1bf147c2164783a19e064a3a5c74b0f054376422881a8f9f20f43e750db8ed21f6641087d889630e242584789907a1e2286cc7030e161bb240ac0ff03251d063a08814a1af15cc4174781907e1e02417c389073512c62bc84b1073909de1b582768f1720bc3c550d58172434e402875790421d5a868c103020e0092080c10502020092867c0fb01f200921bec36506f9433604c80b6969718bc2b786308e9f01440f44349869206941be437386ba0dca3a6c5f5089e1c8c2898099033e14a43ff88050e9e1d343fa8757103e13b405a83ff0c2929de063829294df29bc17a82e705e629da537ca6f16960ba45434a6f85d60bdc53750cb9b5a092c7a950c99b1a3b4c1228eb496b30ce45ac50c3818e190c149502b8346408607e8116a03b40848158407203940861ff83fd20413bce1d983cd0792357a0e2c1af03890a6614c90c321923bf414d8fde85333bcc157829905563baa862d0c5055e0aac76a50c9853a0acc76c50c79d860a9c7b050c3a1863bce77982a305723b5a779cef3053e3f62862cec105723e02861ceed1fa20a9c80c49f18892113421a89f0a18301240268192a17f00f41ce50bd807603c285dc24d048636b285cc24304923ad285bc1a106e1) (ReplayFast.packedGroup 6 0x49648ff86ef012a05bc04d8099165205045988af306961d942fe91671639496692b8b450e5628b49138abd00fa065c5368331016a1d5c3df91eb24522ca292bca2d08b61c8c8f95255a1a614aa928c099042e02d48ad924da27e1d4a913c9e9249a17ac395922724a1494e35c83df09d94946926872b0bd649445a19253145a0d3c58e811d06aa2ca40cc833100fe488a929c09b01322cc4579845d22314946228834f163a0d545948727145a04740cc8331249314a440087672491040608082e0a49f027420b524d968a28b41a78b1d023a0d54594833113d228b4925d20f0f821dac0cc924980fe0502923c7392451491636584faa45306a491452098336116c03e9157241220140b787570169490e2f48558a4830e8433a80f7097d48fe22d91fea47b03f416f51f78be647da91dc09b082e0f0430b52398a7e0a4a91bc099246548d601d808aa4670dcc90580b4a46317d4915522f843e438a916ca2d157a020c0478dc6a457483c8f48614a4530c1c89c5227886618bc2fe8435166136c61258db0a44b048c35c831aa44705048eb80b4a443048c276521f82f606240885137a26e050290ec58503cd486e2bb8396a4331bac31741a7834e43aa90bc4330a61485602c80b6a427163c1d55167a1c61ec48b352098336482230cc7110999184e30c86f30c2548460cd8528a41f066490651f38662066c29491ff10022ca43b391f2a41b1c941b9520b8eb21f02536c33114da0d5c594850b168648160d0844923fd47ae393837294db28b48f58b4314da48144f45209a2ae481e89d8140a40b066c198845100fe47fc594834b163a04740a087690eae016405c52038a52201c3cd520181ae04428ffc72723f60dca8fec0fd061d47ee8958528a3f303f408951f7813610528fac8130c2d47ce1aa834b157a2c7404191f1823a05028f7c4011b7547ae5168a6d066247ac4f451ed8be60e8420b51eb832e13fc59f807f023e05043b4875700b2113405c51e98f8620928f3c52923cb201c41151e38fb61d4a8f0c5ff21c5477e30490e2a3bb17dc1364fc39d023f0a8edc573072d476605b91850c2d475e3ab8768a3ab03b408851bf83ee3b421bfc36506fd1dd63c78774a37b1d243ff50d5833e114404090d50a5146de3a38772a35706a489c519b82ea1bf28c9c0b50c2a46163ad88248c5317f4314517f813602da8becec50ad23b528b9c5ff04f1459e10a831aa2c3034c3268294a2a707a4088914d80120054078514b836e464a8a4c36b236d443601d910c84f706dc13d513d86d245fa89ac36b22e544b60da9152a23f066c89e5111836e46fa880ce81233543be015914ca16f1c7c8b0484786ba44b2422c5132355210e35e911e908309248c2483f86c645f241ec1af22cd20d62e2914a90530e348a448218a2644d240fc17d21dd206601a9100901315ac88847fd835e20fa0e0c1af03810dd61ae837484d70d8c13542198366086210ec1b30439086e0d9821a87cb0e141f247fb833a4332294c5110a510b2e1b082ca83ab06c40ea426d86c609b2166c3610599071e0d781c6838706bc0e141c9835e0722145c1b505151f161ae90b686e30d741b8436f86ba0dba238c38708e111be1c3846e89d3144c27444ed8a2613b220ac5170829139e28984e68edf1f143b747c38f8a1f0a3cec7c50f391d6e3e2875a82eb20240ba476b90121daa3f1c8090fc51ede40487fa8eb320243ac40078f6e001a3bfc7b70efd1d1e3fe87468fd31ff43f448139042207a3f0c8210fc11f2e41087ca8f3320843cc479390421e4a3f7c8350fdd1fce41a87f28f9320d43e447f790821fda3f6c8410fd91f5e42087d68f6721043d947a790821e9a407c845101d1d2642287488feb21143fa47db908a1f6a3d8c8450f611ea642287a890232064414480d907a203239ec83d0e791f9e41e87e68dfb211c37e480f90861bf229cc80f0a71203640685388eeb204c29c4773902214e20bac77302e91dc63b881748edf1dd40ba47498ede05d2003c749000d1d1e3a380068e871d0c003473f8e7e001a39ec73d000d445e0d78563222d0c661af831886370d7c18d44eb8a2613aa25dc515097512f628a84bc897f145425f44138a2e104a208c5170821105e28b841688e70e1c23945278a22149a291c5110a4514962888524a36b0e248de4e8383423a0a8d4c36723510dfe0d6837ea17f0e2485f516f8a3a45ba8c7c1b9231d46061b39180a3130e3c8c45157833e455a894c727225145ae2e2916aa2870e348a151458c9a4512898c38d2261444e2b39112a2470d7c8915069871a41a21cdc389073543ce1c490f2a1db0dac87640c586ce031213cc36b04f109fe1b5827e8863147c218422f837208ba119c1b9046508c60dc823087330e241cc439d87120e721cbc389072d0fce1c683f287db0e341f643eb871a0faa53bc1bb14ed10ae28f842a8853147c214442f8a3e10ba16ec36905b90b861b482e085c70da4171447b871e11ea197c367065d0ca61b38328864f0d9c19341e9836e07a20f2c1b703c907ae0db81ea846b06e411a428f83760a3a149c1bb0525120e1c7848288fb0e3c23e41e3836e078a1d5c38b0755133e28e84ce899b147426644cb8a3a132a16dc36905b50b7e1b482de86930d9c1a4429783760a5a148c1bb05210a560dd8294846f06e411b43ad8716)) (q (ReplayFast.packedGroup 6 0x4a40c952cf8dfe1b143648b4b0ab14b3630480a7085d4b2e11e8c00a5933b0c6dc823d1e9149ce07b9272a58f0cd4912c21724490a669528298a58b0c6c1b992c38f661eea925c069244317341195141a28209aa8f5c35124951e4e0d091ea8f231ae4910424f842e0cd412787910f2644fc3df826b0de60dca960c129230127b617389eca57f190c33652bd833a456c392913f0f720dd2901c11f22c516ee35c92028b7316e429d85baa26f065c3ac876b226d4aee86980b4a53704a494d48298c1227a4053827d105207640ed83ab08612cc6391819f16614ae607b867502ea1ebc16452b78146077c13e52b581d203bc01247718ee202d2959c47509954ac602281d4a4fb182493e52af84ee062417152ad854e34b2955c7e110094aa61419122a54f0a0c18c52a5818e0a3a951c10909994a7e8d9827ca5170a0c7b0527d814e09f2901c21722b6480c18d52738cea0b22936c42d22ee27a2934c117022a03bc867525da4ba1f7a3b7c76f0fc9385e17d91390e021c0c70b52678ed61ed2901c7b30f2d477e01d80889cf708848714e1783ae09f40c482e0989f0d1c93349e9814e477a166c9e9089a0b325a2c03d23692d0e1b3928a967f415c73d849920792ca62c583aa963b17ac3174abd9c2e3e52536c53d0a9a19b2516d0d324e124963fb880092470dcc3c1c1410c071dac3e043dd813602d2166c9e9059a29b4492892324da2ca41ee8abd189e312c7c38343066a28b458e81290d8245e48c0860300d21e0c1198b3f0bfe1cac88c86310e32191c2c091b8967f0b341ee8abd24da2ca44f48a6d1f0e0d0c5168335163a04a48bc86030f0601a45a2808d0bba00f47dd8d231f2a17bc2b783cd1f712cc62f9809b23251e0e2e68fbb04923b2a301c2cd157a02046e043dda4da27a430182cd16620f74042808700f249f43c143dd859a0f74598cb4315e71cb40d3481b8e6e43aa1eec2cd14da206c5798b11163a48b45a282cd22ae14143ff8b3f0fea1ae4091925309da2cc41ee842c90372ca439382cd1b8249f4536809910362d1439585eb0c5e097c2f88215240609aa916c72b0bd64462301ca2d24da2ca41668a6d1f0e0cdc58e922d15e6087c8bc8183026604c48718b3f0c0618241f98b3107be3eb2916c9e9145a49b459482cd253e01e493e92710eae20149348b430e5a49cc5a285eb0c5e17f491652698e4e14a2933d269043e0df40bb817b24cd4a860bd837ca53f0b34516807f1b814a760999178a537087c8bc5295824a049c012529381fe13323b8c7570ee14a063fb87dca49704a48bc51ff846e09825e9c3df104b1f6c20a42cd904a0b32588c21f04b10b369258b4308ce4a0494989e9157a0b34536928716521c9c93e814f0a5247fc40283350eae2c7405a927106ce1b048c0872b22f2025404d8af300d243b459885ff011a147c38c800d05b2191c14942cd94da4a1c594872724fa2f4c5e78db9066a2c7439581290d8246041408529100620143d58757016a49c404a817115e643b42ff81cb0e3219bc16c82cd16214a4e9408b4314da492c233928713d249f49498087010a1e0e5948727124a248c0a781590a5220143ab80b524e2025404d8af316620dac28f8782a50327a494a9280a533085c7a4529787fa3e7294ac079252729b423385eb04c54a4633f8718a51f0f7c946c5f708294a2e362832b2513191c38c5287834a4a1639c837ca50717dc135528181022af293fc7c1100e14aa93eca6d033a067c594915d16852096285924a9037456459487230bea01e493e8abd24fe185440d8825227e1f0c8ad824123d549fe126824523d645048ad527d8e4629b48ab85f50ffe201489f881322b6185410a927b8bb6097a93cc73d0eee0722937c0990bea464a925d26f145a27a49258b4508ba48b659889e9013629b48ae8b29145a01fc0cb80b50eaa1d9c9169277163948b60cb8a6d22ba2ca404d807f016a1d4c3ed922d0de617c42fb923315e60d0c55e821f245e060c8bc5277823a0cdc0a0524b94da4574594807f032e1c9493b923302de492a93bc07f24e62bcc536915d1652065c1a18337157a2c7410f9179030648bc2f886091662026c91691e3016949ce536915d16521c940cb80990bea48dc938919306861d4c2ed8abd227e456c10a825aa4df28b45a189e900fe065c937927324de29b493ac739238549ce59487270a5220143ab927115e617fc0cb87270a5220143ab927115e647fc05a8343066e025455e922f163949c604c80b4a4df28b45a189e900fe065c5a2846322ae20143ab926d165248fc05a8343066e025404c8abd163a2bcc304922ea4db29b4935c72f238549a610f86ff0e060cb40c1922ea4cf48bc385832ca40b173411848158a3a2052536ca6d240949960ce8081246529b62858a6ca40b48145a1526381d6039c012526182c2045292fc21706354816198925f240a2ca292fc35714d949763f984bea4b71cec9145259834247fa928c07d24a1495e01e8398a4571c949155227839608328f9c0d705ca04528b3c27704fa180c11a4a6d93d211348f98b4522ce2d0c3968a2d244e2af44f4807d032e29b4198808f1b821174598809b016a1d4c3ab87db0f7e48a459483730de648b620a83df09fe2cfa8f9d227157a1774375922ca2cf27a422889e9145a495c5a29227157a01f40cb833123e6) (ReplayFast.packedGroup 6 0x15f40fb80450b8645ea3afc75f05520af46c7475f8ebe07f46c6475f8c6e02fc070875d0ebe1f9c3bd84710ffa1cfe25a83ab0782365a0eac53f0ab6009c006873f1b4a337c0fe81d5264237520eac0bf1b4a07f49a48de11c524c5c0fe82b705260a546f782c1059e0c746d58db30afa011411f81d526ae071239fc0bf0a7e156c013800d070e344c7968d7f035e07f49a490351a2a40446a082b705260a5482d82c1059e0c747a28f5d0afa011402f81d50f021cfa6a0d3171e5934560fe80272641344e29f853d0ab6009c006800b1c72343468991130eee1f9c68a8d39197e13941f883ff1ad9345605f8d0d22261df48b280e3027235341258ab3069e0a52689c24b054a0adc69c8d4d1a820a546898311063a07cc84b8d149a830ac414982cf1a8138e620283ff1c720f548554e3987aa0f048529371212935f6167829299e314fc29d8027001a00246788d7d2162156c31b90af1e4a38840d7824b057a326440c4c6b98d61faa678cea71d5238e46788d851cda12d41d58e8b096e3a8a736cea31cda0eac1df8e8aa12f170c0e29155212139b631b846921fe425c88987770fce11c40608e6ca12f0a9c736c2931cd935f62348d7d075612d487f937b2132425c85a537ba12e389a84cc0bf212e3cac84c90f7a1ee444a84cc2a50526403a84bc0bf0c6e11c43f5876301c20aa415e82931dcd35f66be8e051e22425c84c934f849620f26bec0bf096e0efc6bd8d7d1a12336c31b81af049611c49a78818a6f303fc26453778916122475452d78d0e4b5a9b8c53d0a7610641d4936b80260fba9b0c03b01e2006c04853578f021de299cc4ef231146de390837110761a620e9c01b011907460d881d103a646da491c1991245470605e90f6997f030431d8472995b00141454c758e421a641ba883b8f8620ea635c76301c131463b0882a986330041408c310ada15ac6354c3198764d945e78be918621a2c6569339057a126401c83830362314411c936b103131460478c51026e18dc8e0910298634ce4618848f09324d5c65f4c3180724dc46188c75057a071c3be916526c204dc0725375802602329b0c36706d24dcc1474c75986200e49b08c75262d4dce006801b011531d61b38369056231d2618cc3107054dc6656836706d24dc431a8290a6e30da41b2830f057a00e40f68c9ca6c302ec9b04c75a65e31d29b7c01b051d32b61b3836919594dae9b58c50a6db0e0c0f88b98a6d7124405f90f6a6d312449b3c6370cb54d961b38369254930c60f78c30a6c70e0c0e58208a6b715341484cad8522190c6324c9384960712646ccad19260f446464cad87760efc6564c1d86ce0dac9ac4383983a4d6c1c1512f8c4644ba9b0c0bf06ce0da499c82970c8632fa9acc26304b2173411b534d86d20dac86e820718614d1e03d873c974b0d9c1b4836b04624d1c117438387062e9460e4cc18b9641a264ec1c719331d143bd4c8b85220a3c2a3801503d531ae1b3836919164cbc6354c41846e096a5d2cba518b52f1e03482369783058c12d4ba597822f1c5d24c0b89de0fc25e3d34d07662eaa5e0c3c1269a31025dec5d700ea08da5ced34f08e12e5e01682a70ff90e0e60e934d26b2156c2b985790aee0dac1b4853b03ca07b40f583670a7a004c11b853f002a0a5c1c180090732302c66083c119250e0e5e38bc117562ef45c88b97173a170c1c1857b035e08fc31c82a7101a1ddc0e14c0ba69a302c5d583bd1779302e9a6848503da0efc6054c6d8b862032605cc99181631b464e802d0c720a9c346865926221ff29adc18b02fa0da41b5935b21b94d7e006839ca6bb15141f7535b840e045a9acc18b02fa0e6c088535786ce0da49975355817e18dc23853518abe0aa49a8474d82461ae43a653538ad60a9c0e35321817a0a9499053518c724cea9a7c7e90ef94d361b4836b2697163c02881eaa69300d41589320a68f151400981eaa68b172c89853438026022a301c603027d4d062b9839aa67f1064873533d89de44c299dc68d092e196232ac77b1022195299cc36706d2034c3268296a17f15cc85f533786ce0dac991533586ce0dac902533381c247068e08658a66305741ad532f8c860a42996c30d0d654cae98981c6a6531904993c5710cd94c960af90bca64701a4117532181c243e43fe531f806a4c5a98ec58307554c6e31d80c108e14c6638387130d5d4c5e87b81c6a62b0724989c659262320443bd530f8c721962986ca6305da2c7a985c18b02fa045a984c64123114c1e0c5817d02214c162fa86149037117440d53038e4a48ce0ce9232a60306e40db8278a5ff1cc42d7862aa513192c9444e7b804a46cc73d41c1806a070297ec07f032e050297dc57921e54be6871827d0446076c2ac52f78bea116430b52f5a1d605ec86f52f3830213ea946c09d25194bc638087110c554bbe0d483768ea31d440e352ed8e52199c35752eb8e661aba905d20b06e94ba623090eaa5cf1c9c97143dd833e11141ee52e3833e115c295430986124b8a972c1f91da14b8e39a9138a5c334647be81fd1d81184640188051066204c34d86fb0c21449e03481b9224d4b7e0cd811f240f481c29352dd9b8a092c76852db9b6e092c76052d99d9e3f1c1258dc2a5af042426752d58ce21a62066c0d1019a064a851d0a31c460ff484052d38012004c04852d186ce))) (q (q (ReplayFast.packedGroup 6 0x18e48729350984b06bc40c91551069307e21c8a888b2b031c078453782ba477a0e3c1fd038d14ce29985370b2616549954c1ba622071a5ffc03501c12fb612a806901192f960ae808e8c7701a4119457b82ba42f22aec57721e50fce0d9855d18d90a2e1458ce907e62f9461f8c1b07e70a2c62f8c63184a2fb45ff857b07e6361c65e457b8a3a147c2be857b183d0fce63883f3185215840d7851b0a3e18ec2de83ea98e30fcc61480330eee326c5e2463b870e1e2440690910c7618dc1888c711b2e332a5f6cbed187f0a2c28d851f07d614f4203839b187d309614583f3184930a6125823d1851318e674828a9893146428d8e3a8517344c1458c4907fe318a145cd89187e362462f83c919490306060828a9c7705842874c9b8ac2445260fcc9b2362307a71cc5cd046933ce2528cf29c6b0684393837522563a0a652cc8507fa32923b7c76f082937be3f184149b67111404d819f24aa02da6d5c03f2369365e3218d91818e0a523c0c6370f011c368cf869a8e0b1c3438285190a36143c6c7c1630dd9362e29f935e9b1315dc1cd4d878a3a146c28f83ed07d6006c2a6848287e7146c28f80750bae0fca6bfc643052935b637985289a9b02749414d41831a05fc08b4d15813a17dc8a04d13831a05fc0884cf599ea0dd2681c72308b6455c67bd1e50c2d33d68fa87be99e7147428d8cee99e305942874cef819211f2676c38f228933ae15e81c699d3146c28f8ce58b960faa671c1a9061644e2670c1b70415337e028921299ab467c34c4ccd8e621aca35ac72b0d6932fe18082e0993b157c99d47fd8b0a1ff264cc24b103131462c183a88eeb091c3ba40e398a2038a649d0fb2225314623987e70eb92e5e3f487a2804f009c5cb4b9d8572091c0e44b97807e339a013cd2d004e33e239fc2bb0272440a013c4910c6e009c15e856b0e7e1e063c091028e7f124431b856b057a06bc32d882d0efe1cfa3c7c5cd0bdd1e068b2882b0cb51dd615b813921f607223afc5cb07dd1d2e11981d58a8a079a0dac5d707e101ee01e803f0af215dc1ca857300f601120d8c35904c501ee005807b0922122c7e4407b80f64ddc751407b80f633d42448cee80f714f403d81b1036a075474b83ef07823a3c20c84051d39075629e81d509123a4a0eac3ef07821224744840508323a620dace9507de0f04746841907a63a6a0d8c3ff1d561224752407b9b0e12246c14045804e0034005800919e2011403d8d810a7e14f42ad853b03623aac71d81b507823a320dac1fd0c6e0eac25a875f1cde06d43a587771d2a1f9c0ea83f08ebf07f431b80c1173a2e5a3a5c1fd035e18dc1c381b50eee1dec3f3881108de0f84406857d1c821d2c1598293059e39ca3a5c6590d1a3a920dac1c5048e08f473e8e45063a0a520d8c53f0a7a156c29d8405036206d471b83c11c664dc41ff8e34836b10140da8e9d07fe3a5c1f7841907823a3a0dac1b507fe0f042348e87075643fc14947458a1e0d4414a41b58c6e07f412581c50eee1f9c1f884e508de12d41d583c11c9d06c629e855b03621ddc0da81fd192506d62028e3707fe38d41f78419078238ca0d8c53d0a760e1c3f381b11c7a38b431b81b5018232fc23884e5096a0fc41d58e351c660184023873c83631f9c29e81b11ce232fc1ff84e507e23a5a0d8c55b080a14f40d882a71cce1d141e08e628e8b4dc41ff8e64836318dc12581fd038a1dec40886590d1a06c473541d589ca11ba0d8c7e7197e0ffc27283f11d2501ee2ad838719e6338467a8ccd0c6e01ec0d7853f0ab60a9c15c82b319d233b46758293052a0b3c188831d19c633942be85c30eea344a022c53f0a7a156c29d8027001a002c00480bf03aa18dc02281b11a16333c6288cfd0e8a1fac3f3878f104e1d2c1548cfb052a0c4418e8d1319ed1d2e31b933b1a0d1d1623984e507e214e61ff8d02836318dc05f8387035e0af40d88cdd0e9611c423984b509ca0eac1f88cd519ae15ec2e087450a711d2e15e87478fce209c32d41b1857a06bc0d887eb0ec61dfc881873f810620620d8c1b10c6e02fc23884b50756358c25b8d7683630af431b807b9932444a022c6370a7e156c29d8045036201ec15e878080f718dc05f853d0ab614ec1c3873f0ebe06d4154874b22ca1fa4877910319be011c03d87468ebf101429e8ee107fe3b7c1f7841907823b723a5c82b0c6e4cec883875d0fce1d7a39fc637017e3ba4154873f1056327239fc0bf22ca43bc79341b18ab61cfc0d88637017e14fc29e855b0a76314491c829503ee07fc1e0874a98a30aec9b4813910564594881474b98a21e343f4847108e612d427283ab07e21d2a628cd15059e4b820d8c53b0ab61cfc31b80bf0a7e14f462882bb056a0a4c14a81b10fd611c423984b509ca0eac1f883c10e973c4c1ff8f0c83630c44160878f0e9606c468a82cf1de23bb4689831d1d7134561888eb31a263ac418e8eac9a27170c122909099bf11c425a83ab1e1d314605f8c510ab61cfc31b80bf0a7a327699d8c6b0ebf18dc05f847309ca0fc479383ff1e311cfe05f82bd03fa4c5a022c637070e1d7c022873f0f0307f464e473f8f021cfa3fec2cf03d11cfe31b80bf0fd61cfc2384781870e18dc02280bf0ec643bc6cf41b18afa4ac2022c2bd05760ad414982951b46364c6c882c1059e0c746c48d8b0362) (ReplayFast.packedGroup 6 0x1c40c94e89a3ca3a226b0c7111ac24a4a9c4c4d316c92d865b384e116c135862c38d60a70f461c0f547a789be1e9a834c5cf20d14e1640f84b2a707060c197520f837206ec4b0920f12794e062c8820ca6ff03cc171537d8ba208c29bdc2e504114abe0dc81b703764aba901c341240545ee2c3917aa6d310f41d093690a554dde2bf85b4a6d34aac9275361802e0ea29afc0c72649494e0d585fb0bfa1c449498d61a4a635829abc19906820dc29a8c1b70411422e17a908aa693151c2a6860aa6772ac41ef8ab6a61b4cec50483371559452e38b870b0e2a1c448d1914b037206ec986533b86820ccc506532d85be0b7408281e6a65704c41195321886e2ac2986d30d05c511de23b84caa62f05dc1be5163823a0cec8b1530d83020cba984c1b703760b7297cd16121fd4b962bf85b09c9f171c2f746058c0a393a96fce170ab14b7626584c7020e0ea270bc38f0716131a40fc1bb071e19342ac42fb85f6385c0eb881e91db23ac47685589b330bbc6cc52cf85ea28fa95dc6b9024613aa95cd2b915d6135c57152b989c6136c56f5155a2aa136c2698adaa2ab2b4c2708ae2882f110404d84169e3b11dc8b74d618e220e941d4916f239a00546b084a5029603c274bc7030e224cb266ac0ff1e3920c605481928f4f1c7c3298cd48f4b03fc746469783420d048aa42bf850619cc15f86970f4a05b474b4697857e1e943d387b110620c6437786969d2f1ea474b51078e3e441a958c08325bd4a8e0368232a5033d149408f5c882f03dc1d08675082d2b46224843515a1335666a8522881b0e4c206529d8e3e14aa94dc01b251f0054054528382120b8a6bbc3ff1aed49de07b84bc8edb1db4294525d8e3e2a92733ce671e3e38dc1548ee0a4ab0aa415e8ee6882f497420b525380120ea28f8c19b067a47c2925c33f21ed47ee3939155a3f61f1287dc34502854076391852a9d131c8c2914e339d1238ca6efc171082d35d683f8d748ea345540c9405b8ea2016a6edc0cf0325375e80e8ddf1bae0fec6ed4d7b94360d0455d4d699af635a41ff8cdaa1170d0487d5073a1160ed4839523f82120b8291dc77f03892cbe4f38441165d48e63819228a1a7434c05852378346023a849c7f70f75420606684809ac742046bb8d6307623562840d09320ca0efc8405093876a0f2c849523199c628720a2c7f51e89050e0a181670289484e01a81c49e3b0e7c2664f1b8752028c13b49eba3ea01443048d7093bf27ac17589de9e2b2a2c21b8aa09e0f01340f44f0394ea0b9c5354e339e2a38cc1548edc9b4745841714d079e12368c1fe8f1a9a0b1c7c8584cff9a0e34141e883c319fd341678183cb1a09341e6838f1d078e3c1a907c133065d47d602881e6a3db0dc441d869a9aeb35d47798d54a2ab060c8aa8276a3ab1c0c38886b2a3630b4c0c9512da25a2b0c1738ace9e1f00ec0884eff9e1e3bfc67f83b11a013bfe1df83cb1dfd43de0d090f6a2f7107c02883a8a2cf06ac8754f0f9a0e3c1c1da8f0ea28345045235155864201c48b35145864208d28a0c3a1149544b617582f5157d44560d090b0a20f066c85851038ce61a6287dce8322561f1287bc72724fe1f12872c163011d42de0668482a16b1c0c38886aaa163138c386c70d0a553c060eb8cbe9b3319cc34d4d959b323c041ff8d949b33101c1fd8d98a14f057c9b04e29a10a429c1fe8e28851302f414450af802608ca855c2710461426609280d49ccb11647324c938066324a84bc03321ed39ee9808e7aa123181c97c508d8a2a4ae283ac70b259d14ce01c85328eeb00cc3ba5063a5ba3f2a598c4471661417e3929230a0b7067491b5011855244b2745c57f1d1539160cf8e44838f15840e34c29855230a235ac3670d6932660d78c988e7f00c439f4f5d813a4a3a7a2c12324a53c660ce92709e2710fc8f64ef1833e48fa776c511216d3ba639c91389d730d0c9074cbf81fa32fa759c34f25353ab60d5909c906b06cc41a4819835e20623e2c7270f893aae12a924a9d5312a4984478189221e02753d167045d3a960b080f09d47030c0784e9b8d0e4a8a74cc57f0b021c6274bc67305913a5610f929c9d2701a403290e29d1f14a495584169d1b068c8ea4d5f8e221c2c32791a2875f0ebc1e383bb20c10ebe6af83af1aa93a2e2e3856f0ab135c62c383a89ac31c5c388851d020e13346aec04b032527ee224844d089627ea6abc1ff25c9354e7db8d27015a370a6a7cd4f1aa635c41e08d609aa7353c6ae8d530772355a6a7cd4f1ae23a2c6b04d4f9aba353a745cd7107a6417a6b0cd6120e935c61e38d709ccf399c15282bd2009399e74e82a71ccd3a2674482a7054a3a3a744ce63057a3fca73ed067054e3f826b8c3cd076a42326b0c3d30776418a6aecd611ae20ecc6ae4d61878a0ebc6b04e7394d213745314e6fa5120a52736c333066e28a2513c333066e289a735c5d700ea14141f84e658be6026c3e087bf0eb21f8c409923b016d393e30085589c8b026422d92bb22ad211e39388469c83026c22385f3082d38ee03984f707e1362e03482349b0f1ca43554ce38e6a338a674c5f31a05332e08f8ca4997b134442289250a4932960cd81409937066493b4c7190161f0c8944c6d9b1611f23c0c035057a1e02144c6390511318e54784d9152130fe9868b0a8e0b2d143824c29817a)) (q (ReplayFast.packedGroup 6 0x201441988130d2a504e37d8616a823067c22d852aa81f00741f8540d8cbe361a261c4c3009e0eaaa05c67b099950269e28d271f8a0f347cc53c5a78a0f541e48d1ca80f0e949cc93a18b161c62841ce990b6135e684193a11af1377e26d8ddea80b337c13e86092731049e07580e706d646cc0c9812724c5500e2cc8a6a965f06dc13f49e1965e116421f89e0a80306749f053ff80960e9a3cac19d06e509b62fa826d0f2a4ef638e93bc9bbf17cc38e85990c2e207441187f31bbd43e690580b49df343e406d4ddf8fc6377a5accb591df22acc1998ac69df30cfc19a8b1496b32b2c5ac8b1e9d77166434d4eb19d763be475853618a964d829c8c54727214ff62239302a75706ec07c80fd27554fee1d5804b21bd4fe601f8398a7ef174c1f5416d8f7a1ee43d587b102da0b229fac35524d54fce38586ff0c554efe38586ff27d218aa97cd2f92211368e38e8455277d04260848e9b21fe47d46d153f18dfe1c2435553ef8e121b3c6c3527f8e42068489484e324fd4fb638586ff0c5d4fae2d485a320ed4b1607e82e282cf0cd410b87250bea059c135816b02de4b120b3c797227e1ecc3dc831b02ce48329f4c5a50b5641da9f3c1ab01cb1ccc87540df8e6218c2000c0e50002037a865c38b21954f962ce8612a7bb3e6c6e283fd1f611e062b58780a58318749ee45658bb6159223bc67f08ed2dae38e8b6a961b186c586524f8bee493a855c5d12155071e01681c68e0b4bec3824f1d8cfe3c7291fc687247d47d62c791f499ef0d44960476f8a2e1dba3b0c0bf0ec127ae67b901c8b1316244f553cf883e35c29e5c61b279d44067bf8f73080e36da865c5870ab1382e7058daf9b5e100420283f71be5432638f8526a1774ed434886931f9937b66c98deca0df43249f190cb047a371a2bfc57f0ae616d275dceb10926125472d4d93a176364a750c5cf07d536be6d783f9080641ba6d7cdfd07ea38426c9cea11b2608fc6d74ea184963aea305c57f0c153a068808e81092a121c7504f158ade17ba60fcf15089e307a0f9cec303e63cd28f3c58903c9185639191e70c2947a68f493ba9b634f2c5424d9b9b3608fc6d84d9b9b36091475e53e3a19208fc8654ebb848a093475d53e1a3d24832500c1a1033628029efcf7d1ee60f3468c51e9a3d24eda9eec5771c9d343e0fc8d0e9f9f15ac7e751bf8b12079a8bed17d0ad615b47cf4f438c72196a79fcf4f047e3f1a77ccfc90932395a758cf9f1f32125c7264cfd9d6234a467e8cf89d633ac48df8eae9d6307f40f88f3e9a2334a40fd8cf899fb07f40f98d0e83ef07dc6a58cfd03e634420fbcf431df207dc7584f4383e207f47a153db9a4e3cf40f88ecea7b33e947cc83b51a4d0ebe9eb83aea78f4f1c9ebd3d707a20f0c68e53d79a460f2c7ca53c7a78e3eda9eacfbb047e3d329e9c4db09c225f29e8cfa51a4e0f047e253cf8afe4f362b785b4a79729ec19b8a02878b0f146918fb9079a3e521e2d3cb078a0f4c68e53cb9a520f1c7cd53c99a4e3b3c0fe8fc49eb30cdc7ac538ba716136c2718a9684e309c49c753c79a4e0f1c7cc49df8c9a277a2b2c565228d3dd67b98f75076a34629e1cecb049637027a9cf5327853bce6ba8ef3278b34a41e58f9a9ea33d447684ef387aa3bcc68e4f519ea208fc7e550b987ee10047c94f53a1723d4c11d8ed2a7873d247c6823f1d8533de3918cf69eb304744914efb88723d726f6cded1eb208f477d47158e2e1c549e0c0cd08f90246007801d01214efe80e859919ed4ef62cc8616a7771c941ba53b99b863e641fe8faea76f1c9430a53b59ef63f143478fc8a7670684393852b22561e4a9d8c76b02754cae8d4932b230112ee33884baa75f034c25953ad843e04a41a6832ca73f06ac3818711273d4b7e78e92dea7570a4c2a990cea7530ed46fc40778302062403b90cea74f173c20d83eaa49306ac1809020a3db1c5c38a85d1046e47b4036819282db05b418c50a5833e4922712ce2507fe4292849d0931e894e9621b88669bdf10f44f04d499bde1f023d6c28f00361eb24f7c1b904b11eb6147801513dd1e663cc87ac9a87350c6a4483b90764b5274ec2b71d394e8e0d0852aa1a717b42ac46978e4e1a5a6edd0d30a511c3638f867109b21c324f7c0a91bb527b607e91ba93bf034c24049dd93ba277c4f749dd93da0bd417789dc93db27b4166503f81fa40fa88ac67305de4452839c67305de41ca858c19f216144563909114a1631c7c22b90b0a7430ed484a539fa526107c875539d83320d04839539b801e0074045534380124d0a060c6390181376e38b87150196376a8f6c0711add2d762c383ac946f190c1494a2b94562c9c5ae833b146d2dae38f872116d541ce39091eca07f01349c34b518ce219cc5a84d43a07e0f241ea8d42a07f40fc1e58d4a9a93414c81e83cd1a9135be2e88236875f0ebc8398d6ea733161c1d253858c864e129c4c1b904b92d865b084db2711097e12f832b046d2c6e5b684d716cd2c362b792e4946719c4586478383320d043c19356945728cc5158337163528ce1a0833314654e1e38b870b0e2a1c0c9c353978b9e0fba9cac06700ca064a9c9c451086e26f23a8c7170e2a09c41398750a2171c5c38a937d2546442a9c8c04b0751377e33883a11bbe12fa9c7c5d104654e361419272a7172a8c26b8a9aa3cb) (ReplayFast.packedGroup 6 0x156c9a78ffd28da3fca2adcedf28da3b721cac047072a11cc1df8ee4872b0efc80640d5880a0ffc2bc857301aa3ff4802900f26e23fcc1de900c81ab011420283ff01aa3fd425085731fee40249b88fed077a401a06ac389008a0e542a180d5004a010c2b98485080a0ffc2398edf1dc24dc4a544473817e0e1c01881af057a326464993470eed035602285730af2156c29d848500620ffc25080d51ff23fdc76f8ffb02073ff431b824b0d1a0af498a40d5802a02ec06b83f109ca035408183ab295211cc806900f077a3fcaa54cee71dca0ef476e4473857a32643bb877b0fce20442399009294f401c346865c808b011400683989a670af484b4045a952529c69980d70bb601e48ed839708f20e64022900707aa4022a53d4a71a660ffca558fdf23b60f547fd54a9a94e0ffca5494ab200e124423c900ca9573f7c7fc54a9a94e0ffc24b848b29523f7c23c8ffca95311e480554a78a7e0e5a7facff518163ffa699c3ff1a653f7e27784809a670e5c1cc853d1a66002c03d8c0b1a69397e15382b9057a397a738ce71054a0adc7ef4e719cfe0a7c738541f8cfa507a75dc67109b63aeaa52c30725dd517e0cb807f24dd27de39a89f6845f08bc050945ea6634c1c1b3836504ae4cc2a09c5470a7e16da948c35506f93d161418fd0924b147494847e186aa4a120b5c3df0d72048c7a289250ff205ac3f08414a6670d041664c87834a321a5cec637017e4cca3f6c4ab0af20e723bac56b1739038e7a38f5f06263dc205cc0bf0eea0adc29a80e2816702cc0b580b88d371c743de87bf1066204ca09869a8a4f149c24f87ed10014ff604d93fc924b14a449284ec86f31ce41bc50a588a24292a51c35525dd52861548ed4a93f17c41354f57848a3d5a840c0a728864202a4ec71f0a514796117806d23c9526e17c91289e6707bc0f88d189a1f343c7995251832e4942a4cc4f108f5525e2e583f0a92b169c2d685589d0b38c47f482a51d09524e24384931c3d52462a2853d0b65423e8479060a91f15242a085b2a91b152c2a185b2a91714ec1d554898a8a14f42d84b2f83722cbaa43ce9b23ea48faa42c36b0e6e17fc38c54838b5e1cc418186b2a90315cc2c185b6a8f3468c315546d88320fbaa35d0d30dd9518628e851f2381306e2b58c1b26cd42562279460a11f4254246908ea5e702fc24884738c6e11ca097c03d0115035609780d4a5bb06ac08847f18e7218aa378d41122564eea275c0990ee112f637886ef08d612f427586698fee1fc2330c6690cc21562903c19b240d47062c183a4990f0d4c9424bad80de0fba5d3c0ff238d07060e08035238127de18583788d8f19048b744798af20e5a23ac1ab10350edea3f83b6879f0f3c249848909de32021e7cc83091a13bc65a43b7879e11d41db83d1175911d664a83bb17710f9e23c8474879f0f3c1f344758cfe4b721e7c3cf0b0651aa1f3c3e728da1b1c1d443e793ee0f9ca3c847528da0e5c5d343e787ce27da363c009105e2e9a1f3d479086652041f387110e16109497984ca87cf03fc219948107460e2ca3c946d09961c2433f948321be0f9c2ac800f105e321c219948128da132ca3c83e7071614443638c10a907060c21384faa903132426381890e2210baa07d40f0ab151fe219947c990f0f3c6435479886651e4a3ec72d22cd51ee2fe93eb0e31321e66183c3190d51e62888513089a27e2a3bc18309f551d635f84faa48b04cc92246c7889a21ca361c6c30d8e1562a39c03f073927de28a8511089a27daa38c07307e130462c0867f0ab117163f58c110efe071a031c5170a26018c2e283e4a8df15142f7546d974e15cc1e7946b99860f445df43cf879e0f4c5dc541d8e6650722cac4ad0b29071e15e81c6a8d312948c45339894a4ce2237c5130a2a18dc23754678912320a5d3d46719060f445d35467878e0f0c5dc54658cf645baa31c4f3090211f433f9292a8c31c8c29451fb834247eaa2fd37d177a437aa2ec65f0cca1812a2dc3690cfa1c62a2cc66f0e220b2c0e5827ca487178c92141b580ea06d2a2ac05128a9515e2d485a30ab1074e00681d2a183003c00e808c9cc343040f54e319c620af41538e60a85f50bc4e58083135550be03f80811411454e39c9153285e472aa2ac58f0751514e185837ea89f1a0c2664e319c620aa476d515386ca1ce428c85ff06fe4574a2481ad289e141c8ac86d70e323a648a79453286e081c16982d522a550de2ff90ed286e09e2a29c739245251462a2853d0b6d513e1a5915ca89b4a24148544b8762347aa24c35522b94c562b593149a6f34dc69883b11a5d46c68d890ec813f004c04f81e921d9511e128808ea88b047c97e54438c92191438c54418cfe1c6432484cea87f095c872543d8aee20baa1dc09f21c550e6250921aa86f027c11a54358b0a07a2a19c2d3022150c631f863d0e3150be375915ca85b081c8d2483b833a1c8441d8374a8571b041975215833a110490a54298e624462a13c19d066a0dca8eec09d23b950962b785b0a5ef19e433b8558a30b116439287fb230a4bdaa11c5eb25fd434e2f290d2a84319ec976541b833a506a8ecc19d01361c942f9844723b104263438108a83f0c1489e541d8cf61aaaa0dd20b016d3c0633e8f00850b0a1416454198cce361aa08c7232821505e1858eaca82b1c7422d94111006)))) (q (q (q (ReplayFast.packedGroup 6 0x512428384ff0a82153c1c4838d071e17bc37e88dd11d2533447046fd8a0e13fc1c4838d071e01f437e899912f226141ef94ca8dfb01f428384ff0bba0e246fe838d1c220e3c81a897f07be25c21afc35f10ea1bf4428850b10952146428915d003e153c008813701120d2c375823520dd1bf61af944910e90d7e00c854907160e3c8ac884b03360d7c43c87390dfa216c2f591cb0b22528c1aa82e5250a05ec876820703d24b5c17f886d0e1a21f242dd4c527491bf61af88790e72456400f854f0022214404486fd046a47840bd837d10af1bac83746fd86be21e41a5927486bf0d7c671887c86bf1c8c8ac884b0336531443384430a52201c2f9851707160e3c42b885f06be329442888710dfa19cc338885b25ae21b2438c38d071e1adc35c88710e5e0d5498b84fa994b215c42f872322b2212c0cd94c510ce110c29488010ece020c8f84857a2b2212ca6288670886313c428838f071a4914438811f0e46066c29488010ece215c1a2808319490d266438349286d06960d2835706ed46c68e58207286d3c4e00f854f0e161b0411a90e28323008c00c801f0a9e1524a1b8235026a07a48f0817b0322062489c82d5229137ce397834b262e46026b6c72f245105160a285ff1e2505160a28967298a24b64ac8863003e0e24008838d0a1613fc28388970116258c4ae807f07be0e4c6f9440b871653220a2c38f071a05144b19245127e0d7c28d8863033e53144ac843b1e26026c28b836b0e56141435f8503112e1c6427d895d00fe04740bb8181081625bc38f9201223d102ea2d867b125a257c26880f7237a14920a2c863033e53144ac843b1e26026c1ef81450bb61f6420580810bd623623ecc7d50fb21f6c4028d6d08290516a62852107120e340a2845f1c150516431819f298a256421d8f1306d6007c008808d0116057c0ac814f028a472c0888115031a06248d84145a98a256438d86ff0a524eb43ff8145127d530e1c784e309ae25bca32895e9e27218ca62895912d6111c789846129860e4c283895ca9870e247ca4f13a98a25644b5896710c6067c2f98f1312de368e2718da29e27218c78994c312bd53361ef807f2997383470784871be5532633786712526257aa62c6092989531e9228962a98b0e2c1c680a70861530e33d8e16a9830e2c1c685fd086152fe1c5838f26f152f61c784dd09c2134c4d19465131932f60cf8cbc9883029c6205427842e52e2895c72725ce44aca1354bb8bfa10a2a5cc3dd249a3532870c0a721c152de15c8ee4a5874b0c89154b58a76151c2d19478a5a30c148fc52cf948a4b3c5294d9583464b42683cd951a0d52ce0d4873929630bf489c54afa95e2a8c2708a90a95f138c26e8a94a05b40b478f82ab209d3baea329161231938f671e82b91ce138f67758e3d054638b2775c2a105763baaa56c6df0da61c62a55c4e3166d52a6a218480a94f115ca3dc4e305ea43daa36c34d23894dc617e91a0a40f047419e8083240d4d760cd876c9d0b0e4c1ec4e319c623a129a7c5c70b921c62418d395106140162ff9004a68f29a426f8a62a55719f4976529da4fa4e5c8738278834f1ccc0d352838e521aca820c64109013fee0508ffa9cff197c332855893cf2d0422889e6967f2cfc8208e75092639fa820c495092e410284bd27d21cd2a6e26f84d11535408e80f8489204540d671184871c39403e2ea832aa00f13bc2594fff8b9a3ffa6cdc54d1b352a2621d8a88a00b1cac318500384c601a412d50018e021c443184cad8bd6096a3b0c48b0ec108761898cad04393ffe71c823100da09f27fdc3e921bd3fe67de8fb709263e5203dc39900f60e5a7fac67b09953c4e04d84d71e264aaca084ff185e22c227f6c72928f53d9e0cf929c9eaf1cac8e54ee181fa3c1a420c8411da6091c6e34edf8d0e4a0a75bcf6f054a396a742ce851e15378681a8f571bc138ce11386c9065d366e11191349a6b0c049a541d587e211cc0ea44f58ba613d41f84d33883251522adc5a925ed11ce0da89e907d90e56037841d07d9040e2a3853f0b61035627a93f680bf07a486e804921c5001e2038f63008a001c7234045895a4fe2018d371083220bc004800b26ba0ea2003c40507fe001c00580d5006220bc2b98ff120064dc47fd403187fe10140228007001603541ca84850062035c03c882f0af2040c03a805f26e240148008ee11cce366c239405f890a017c7f78edd1c661a3431b824b2629040e0188ff902063b7a239c68d0c6e4c521cac82f09423fb47ff93711fed035606a8ee5077e33ea06ac0d5008a1284003800b090a0af464c877b102211cc1ca90d7201111ce2b194a7072b158c9b340d5808a12ac80683bf1a71001e02284a10ab63d9c1ca800701aa011c02284851dca12ac239900c81ab001c7f780d507fe01140038d33269e34d2699c53d0a8a017c4178009075210647fc4007872a035429e8545008a0ffc003882f00120efc02f83a9083212ac7fe405f89563fca003c395017e0354022848500620ffc31b8d331a6a3b7c76e85d71d6e06cc02f80069a6b14f42a2882f1dbe0024649c4190751156e2028f64800f0e1c02384b7000e1fac2384395808a035429e84a1095634d4013882e81ab035402284a11ecd035602284ab017e121406b840501aa3b84733909681ab011424284ab01aa20bc013839507fe) (ReplayFast.packedGroup 6 0x12e404c837705ca0bf4846893a8a8302c44fb899089d301fc72244b993ee21f221cd4bf003210444d1898d0cce21c41ef8437023e154c2a0854f0a9206641a1833711da253c3609197133e10e425c8b11121510de1c5838d071e410c25b904a8823066c08f8437082202c427489f709722642208c43707be066c08f87270a521ffc3fa876f0fb610423b7c72703360e241c789910cce12cc06b876d068223a2274c145016227dc488441189da13a437c84b7082112e61ef83631eba17dc04e87dd0ede1fdc25c84e88f5345740584019a97e1b8c37488d900321ea44c3897d0aa6008c3d7895905260c143e2c67d0d5d1ebe37588d900321ea44c3897d11ba218c2a9802307120e3468382bd056623f44338dd68f534f4c00cc92d0f52058400c889f09b2141c453401991ba12bc3d487af224a1f14183855300460a4c00c854906da05140f587a9111e136448b8f311182141c46248c183e2345a447c0190a920db40a281eb126224144608355039a23940418da68f8b154c011829307120e343e286911fa6372c1fe8fd48f8b154c01182931fb2256417589308f5f058406b833101620bd4390819906e21f043b587af09b2257a3d4c331071a0e3c49f82e5125a035c0b088cb01621ea418288ad0f8a1f043b591af12ba2554922899a8f8b1f1428389a28f53058446580b101ae0b9419887a9113e06643d787bb8ece1eec1b747af871a0e3c8d7895d129249144c447a981620cc41c6838f0f5249cc447819906de1f043b591af12ba24a492289328f5302c419887af0f521dac3dc87c512bf0cc42838503114e26544aec199023e04fa465c553003215241b6830705fa0c2c0a288cb03d229dc49d8911039a3cc249fc8dd0aa6008c49f829312ba4aac4c8495d8dd20e241c6838f12ba257c25b90a11c3e258e1fe907c92bf0e241c5838d211238241fe906692bb0e241c5838d12ba257c15990251bb20ff480d495f87163b1a4aec389071e12dc4ae82b31e0a367420386eb1e4525761c4838d071e40a46ee83fd203d25661c5838f201612dc7f9493f91ba0e241c6892d095e1bac6eb8d0705663ff46ea83fd1fd124b63749198922f0e2c1c78ee3096e3b7247ec38b071e39a425b8e6291bb1ba446e88e891ef1a446eb48e9a97e246a46ec5530046237414984db09ae0b3448f83050cfa4baa46ec38d071e23a446e84b71ba20ff47fb48dd87160e3446e8fea91d30e241c5838f1fc612dc7f048e180fa248a46ec3fd1b9d23662428023071200441c786e91d4a3a0244bc8971d9d22fe79f8ece912f3d3c11e8dc2830f061c38c488184963bda16ec67d05b921e60d7803300c249e2438c9f70161217e851885f20da0ffc6fc4867860a0a4a431c02300223a9242fc3fb080e383a42dc67d290521461c4838b27b1212e7cc83fb1f5d208638486ff0d5d1f6607e830523751d3674486168e8b1ab424fc7090dd9102e03c835f8bb64f8a10ac36106c623da0c8c01f0022142c04540b190c608544b380b10a160642058c21512ce13fc4b18145016225ac47e88630132142c283889712ba114c0cb811f016a1d543b3813d01b2245a10ac0b112d6218c0a288fd1c8a218c10a89630a0a064210ac86306be13940a288fd016225ac43191570ffe44fc8ad82150a42143c3a691eb127d0d7e286819180fe225a058c14511fa218c04c80b106be259c0cf884b03222564a60818302f60624a618525100a1d5c24f840b12ba143444b807f0169127e1c6838f28e9102e4b394c31096067c29288030fde0e4c205848510021f5c1c5838f12c6143c3a28165093e035c384849d099e11ac4af47458a1e154c011838902c21d147188916893f1cac37691970bb62364040840c881712141c6838f0ca21b3c374849f09f6035c678419190c60d7c4b3884b033e02c4395814511fa154c011840b0bd61f644b18f5d07be4a043ee87db127e1fdc3ff86c1069e14a429286ed0dde1c7c410896f112e199c67b895d052619f40c847d98bd6051400f854f071a0e3c922823704b9102e431884b033e051447e838d071e2364040927129721d4c10b87db127e3d74a63435f86be24b2058c863003e0044045808d016214344ae40b180f2057c48b814511fa026428289630a16259c0cf884b0fb22564a6081890bfa530c29288050eae02c402c88bf2846443c4b782e508161e9a3eccf5d07be1f743ed87d90fee1ffc20485290a4a121c37784e6909710cc22d844512d6155c4ac419189a206422abc38b071a52ea1afc38b071a17f422e84288323385c4af4145828a0d7c2ab915903210d2672f8e708323064416080190a920d240f4888119c6523c67e4349860e154c16080230526007c2a780111be64bbca5186eb046a2214044906e83230b040c89159248e22020c8c7390032153c2a481ed03d20d249fa81908aaf0d7c2ab81448dfb0b540f445578e5e456444781a929610d7e0a286fd06be04dc0c894c50e5e470c09b801f002202241c4838d0dd6118c705437da3ae332a17dc72f2355064600f854f03223ba41bc817b069608d48f041918e5e154c011801f0a9e064417d82931be608d48d891e10dd64a820c8c72f003e153c1c6838f0aae0df41a586d7046a0644a3b91e08aaf17fc1b5817b02fe3c4c876871905aa155a37ed3f502890d7e09b835f298a007c00891530116)) (q (ReplayFast.packedGroup 6 0x3a34438d3f9022121b60c4817b00220444746926327b221b44c584d3130121b626e84d712f521ae2fe87310c6200442fe80a5031e147c8a785a30b520eac21485d30d7e503a433c0df0bfa1cc40c7818902f6147c33d94650e32473474684fb8d7e4622213c7272835037e0bd80a101be20ec2fe81890a3e063ca05842109f6109c33d94ad1c1520ee91a91cc89f71cc431885a90736473206fc83b01be10843ee84fb031205ec088850f095a3bca41dc0df0fba17f418582e5031e147c350883b229d218e787808a90a3431c7c746c980221b143649456907700442d485a30c4610cc0c7851f1fda210c35d81b9273641bc9c488ed1106235c34b88ce8ff70a9c98a40df89f617f405280a1031e147c06f914f0b460eac21485d307e1037e2fe80de8fbb11749f344fb8fba17f4398818f031205ec0c1851f0d7e13ec38c8503288619ec8c181108d9706ec0dc86cb065d1fde0cc819710c11f762fe8731031e147c20e86bf229e18c209cd39b13dd02e609c80b88f5f36fc7c984071f651ea63928cf48edf39949dd476d833e185622d926e842b1c9c10a44378cea10da2fbc07d042e36b22a9cf331a1d153e92791e30ff5152632982f5107512de0d482fd0e5e0d2c1bd44958e3e148a245c6c1069e465a243c67305de1a6221ece291c2641c41ff8dfe887311440cf8f67010228b221bc46b24ed0e3e03f8df48713167c17890b0842b31c49d1420f8bfa18aa0c8c345256102c60d6929080473d1c760823f1efd00662fb9368802321440c88019297a260c2868010803f0c342d7820e803352fc26b80230023006400f80110115008e10a801902c6008c058898d0a1a27dc1c442158032058c3d48023803201e448d8191131a1c9c011838913220bd4286889f042a1e0a011c191131a246c2a98023086e0a4c498838f06660d044a48cf7113d10de18292ab0f5d0e3e2a4897305ce10f48fd4191832200621c5d0230926121c817438992fa137c4c84215823e218a0a2c30d0229006600c8145042a0e2c21c838913061b94375888f10fa10dc46082a3123d0e260a2838b0dd6085421c838f0712122c2598145123e03b44538019086e0a7c151876f1b49122e0a286e5071510e626b814488230e84927438d8e4a185a1c5c38907160e3c21c8411071a0ffc24a8df688730e2c1c7843909160ff470e84b71c0d15061a589f6842b141c0a2821509a621aa24ac4b71be10e361c4838b071a0e3c3fb4411880e0fec208443987120e2c1c7907b096e419210ac14510e2141c0a2807f032e10e427f81ab00320a04433811f0e5a43ac219851509b6134c4c38971231a53144978215120603dc275443989fe0514438807f08220f7c283886688230e2c1c6838f1c0212dc7064145a97e10e44c681450a16227a0a2c14512fa13844c8841112fa0e4c1c4886d00fe21f43748de28873051426e897c88230cc424a414580321044198801f0a9e0e241c6838f0dd21bac28685070a0612cc44f898d1312035c0cd811f1a0e36bc3b687270e3e0514058899106960d5448d823711ca0c2c153829b1bc1104620889910a0e10e438f898c887321d444f85070a81104643a889f0d1627dc05885070a0626344c4841112e618542a44019803252fc21c87dd113e21d61c4838d071e1434285850512fa26344c484df132227dc05888750a9225cc1ef904b090e40e243ac5530a16263426f899113ee02c40d18023003e004448d8333129233dc14993ab060a045a3eec019087221c421b87dd0a1a52f426b89828fbb0e241c788a709a2136444e88ad13ee02c40d087290a06199c45184b301ae223419f83330fba221444983df0d82226c3769197298a176c4558557111121c6283850b09a62272433c4d312fd122e1c5838d071e427c25b9086887310e426d8439297e122c4c684df0e3e25f42a0c98d10da140c4c4811f07120e34852807f08a2447c06b91990dca246c15b8d068917141c9e94439a97e006421c85411322122c283897c891704dc24584958c2a21c2245c48500460e24008848b092a03c473a46158682246a2a0c439026e0064011838900220e3c2a0861510ce02c41a0834310e923061c4838d071e258c850488f87120e2c2438489096e419a43ec389071e524c6fb84891bfd21d648c80f111a23a04372826290cf04dc2a980230022457c43380f110ea0bf4149487591fa0adc48b486793ee0b3230ac5070871150600c8436892b008c008838f090a219a21cd4bf003210e43d78495086f10dc30a854090cf122c24380f11cf1125609b838d071e219c4c389f701620cdc24a894490cf04dc1c6838f09a2268c4fb80b1066e12544a747afa97a25f224ad2450a1d122e1c4838f0916125481d4439a97e10e43d788638a0626223d7c43909ae1eba3fbd06b096e41723eec38d071e1f7425b8f171d220ae425790a08fbb0e2c1c68f0d1d0e0ae425790888c2b0ff41c4838b071e18523d7c5031329185681d84b7206d10e6a5f80190872268c4c689f7016218542a0876f80fe21d230ac341123d12e6229945e887310e408f94bf0032066c25c84d7132225cca6289050a920d0c19b88e51292199c39486c1232e1bb44c785db0aaf17d422786148a9321b47789259131e10cc2ab454187160e3c6f284b71bd104f603f813c8973066c0a280b10a8227dc48881a906c6) (ReplayFast.packedGroup 6 0x6ec0dc91a9027e06dc04888d5110623ac08e819b1182232c79a831704d2099c47288d310fe49ac46b48e58506233a460c1bb037246a4221487f8a2204fc1b181bb036e1c9c3c987c10f7205d4460880e8ee304fc04c8363037606dc6d48dcd058a1dc2048c1bb037246a42218091110d155e93588f3037606e48d488e5027e06e412d85db0bd621fc44a896512d2066c2ab487f8372096c2f585db11f223d409f81b711f623b40d08337115221fc2fa844f1d6a3cbc0f791e891f723d40dc88fa91f323d40dc88f912ca23ee45283371e9123e647a81b911f227bc12d80790bd623ec44a8969023a066c84a88010ece050419d891491f7176c09f81b7034223b419b88a90bea113c9bd91e891f323cc0dd81b92352239647288d691eb23cc0dd81b923522354448894d033606ec0dc91a9027e096c2ed85eb0aae2542479c239037606e48d4844311db06e47a448e9867a221a472c89b1e91233649388cd12a522d63df88130f821d6409f81b9276e22d478c48dd86660b9c7a248d98866234639b9166919b06ec0db830305b9232e0dd8f60918b0edc63b48c18cde4dfa45dc0110aaa150c2a8854b281d18562ed8614916b176c03c8260916306ec0db937091470224443485380f2214a447c33f1225110e221888f11aa0d14448488f86720cec4414443919e244c19e888a86c306ec0db91a0865f0bcc19988ba864f03fca0541f3836e33f20b5d265115d04fe0b5813f111e07cc456846282d704fc1b0816b088622c422288ad10ed05ae1b088a3027e0c9c44781bb036e06e4980917304ee213438885f10e061c2c43b8183255e0cbc914872310c221640b5885505ce47ea0b5c85d10ca227c282816b10dd0c9e451813f037606dc0dc930104ee1c443858183255e0cbc19388bb1172231445a4327827e0c9c9808711255e1c0c46092291255230609f9301036e06e419388c103761c2c13b8183065e24f448a88c585063d92460d23926010c9e1b088a3027e223c19388c1113a0c9c0dd81b906273d941898f4c91831c9c45888ad118e230419b88a9260217c4282816b132d23060db937b23f50c9e09f8361064e06ec0db81b9260245cc13b870b27062542458c88f036e06e48b98976864f496444781b906620c9c4a088b111aa27bc12d80790bb62cc2458c1b911622cc412182491d7922c60dc8241048e3af21b0c1f3027e223c4ba88a3118622b44ce85f30a2e06ec0db81b9260209dc43984430e221c0c385809503064abc1978935129a0d84914896486c30d840dd81b703721c940ce8f651e9a3ce418a82c7862e0b14163919a915b06dc0dc9172914704fc0db81b922e6228a455d42b06b5229e33782e2914704fc44788a3114e110c43b844512ed229e0db8092914707cc0db899d0886024a223c09b2835110e0f9813f111e111c2218872888f07cc09f888f08b6111c4ba489f90c2217419b8848913b3bc492c8443888621923b7c19d0e4a1dba44dc89b11060cdc46a489b866a0d0c4484327837606e4193832903061c2c597489383720984198889310ee25dc4b488a90136067403f80b524661d4c37987db082a13fc1ef8996912706e413084ff06620d3c449886510de2124430885d0fee424c9064893912601fc0cb889b12ae25043928f58913717cc04d93fd016a25845e987529127226445088950be6026c1ef819d1a924832447c0a70c122cba334c669108907ce09f9301036e49f40dc917304ee05ec38192e8827f04fc860888f0dd607ca447c13f119a08fe0dc906e82770a9409d41f3847e04fc46681f3110f06e496441f3a18204fe0f9939b027d214e2ed9388827f04fc2f5938886e317ac9cd938883e70d640de813f827e07cc443413f827e23ec48688f306820dc406c88ff0a0e2424778885286e31f841b888f88fc306ec0dc834f23510dc609f88fb11e60d040cc890d0e4a1f841b887c10ed646ba3f0c13f11f606dc17a82e7121e507c47a476580f24e2215fc44f24b107ce486823f027e23ec392835910a61e543df881303e606dc0dc825b0bb6114c9c0861283e704fc47d890d10a61c943ca87bf102606dc0dc88b104b607cc2ed84530c2508fe09f88fb037606e419891a911f20ccc47941f786aa06f60dc8cac827f06ec0db813f26e223d209fcce303ee04fc44688f9037606e448781bd11e60a0c1758fd91fa23d5476b86e706aa3f5c11f88cc837b06a444688f903760b9418388f311620a0c15f890d0fc223340de8ebe857f223447c890f050622c40fb813f037618342cd948d057e3f740de8355119904fe09f81f7911a23e4479833b03ed04fe09f81f7a2b2221a09fc72f035244e447981a9027e223447c81b705fa0c1c47a88b105061d940de88cd06aa1f84a4681f68ecb06ec75f413f837623cc09f82bd05520ad41858ed6827f23cc09b888d11f206ec01081b7001e04fc078830b283e23d41418e2d0566397209fc5071212066c479888d11f204740db813f0eca1ec4a0f88f52552140c483488d837606e41a591a88d9704cc36548898e42506a442c30b226521f64e489c109b2271243ac5d50c7521b630e8625286121ae8d38c6290cf2cdc22d89e2907b3ed47de8e53107a3b2a06fc011031e147c39885fd01be151c29f85550cee510ca18928920ee193a06fc0df0fba0294050886710d610840c4817b10da))) (q (q (ReplayFast.packedGroup 6 0x51e248fc011277d246e0089294923300449f4491780224faa489c01125ed049e008812682030044080491180225172487c01128ad2436008924280ef004403b460580221812485c011229524260088d5e920f00447454905802239ea481c011212123fe008926291fb004495a48fb8022449a303c0110c0d23e6008907491eb004493448f380224442478c011237123b600891a291d3004489a48e580224542471c01120ed233600890ce919700448684025802200922acc0110ab111ce87384731d4250ea460d4a11d7d1fee31c87fa830f06140c3432f8a7e0cba45dc19d06e922d60cd9162871319cc1c448a7866238f2378c71d1d750f9e2a383e6850b068437840f581ea0a123a8c09b24290b8e3a882e2862b06ac18a48a38e4e4e8a44fc6492931226e9b68c008eeb00cc3ba488f8e724462443c19d277521fe28c948490d319dca0646018c023fea407c3b717e51dc61db8c4c8edb0edc63f4749876e303a30ac3b717ad16ee1db8cb08aaf0edc64f4555876e32aa2a9c3b7195d12e60088265027e46ca221c19f1bb50cbe2a39384862f0b9485d4315a73e3582171c5d122150b1e17a939c8033135c00c42698332480a0dec7211b3105b62a98eaf1d8207d467c4139a7aa3b2a058c13f1226085c4674091827e06e4058816d253204e4058809104d20b6c0de88eb109e1144943826ba4b2235a0dec1bd027109a609c81b9195a02442a8801d07de141405888db11ce0f7c7c241398122456409c4123824616ea09cc1b904d6096c2ed809104b202c409f81b71e923cd4134813910ee218416393e10866113c5798872858f02440d0850b10e504e604882c7033e067409c42c7836e02c479a81b91e92232c61b807901220b1c17187230e4a04e2171c09112d21c9c285899c858f04fc133816d062e09a418a80b101220d8c16382e312d224dc82d887f08662bcc4ce42e388a6464a135c0b1119609ac0b6813f06c606ec0db81b9109e23bc46b80990bea0674392920d1e923cd461b87b9062a0c5c3a482c7101e03cc45388d284d705b4058813f03724a620b6c1bb037246a40b688d501624304443416d8372096c0dd81b92352024442e80b1027e176c2f5895122b217d42299401127902c6058826b02da0cd419981bd119d0b76228884682db05b413580b1037a235c19c891485b71174579426b84d606ec0dc91a9016224f40de888f11a90b166d6823b1b1909ae0589287012102c604891590161098622980810bba464a0b6d159012102c6048850b02da04fc058826102da06ec0dc91a9027e21744a88913129a06742fa833f08b6235445a93bb05ea0b9c466426182da06ec0dc91a9027e098442e8951122625340ce85f5067e0cbc22d88d5116a4eea130c16d027e02c60dc83350666247442a88cf12422304058416d812206ec0dc91a9027e24f4430891512d20ce446b89ef04b601e42ed850b12ca1c8c3b641398a162592058c1a113de096c03c8614812302c404881391195024605880910042392a09cc139111602c41528ec2816306ec0dc91a902722244048872d0886222c19980b1112904e609c816c80430084007850701e1093e06c850710d105b60b681bb037246a400e800f11ca213c44f88a282db02448ae889b037606e48d4801d001e04e4044826b02da04e416288e911360244127811f0a2604fc0cb8099037606e48d4836305b61d240ba82610f721e6c3da88d30f2a0dbc89186f3058620fa16dc4e5037606dc07982dd11a60b6c172836f0f82141c3b588df2406233a16ec0f30aaa008407b88e30a0e06ac240881b26c21322127c01d001e08e4044824e858b23a444d8091003a003c09c8089058a093c27f88e6849f065c09f8099037201f46c9824e858b06ec0dc91a904d7221c46a4261827e02641b181bb036e1d240ba87b90f361e541b786f30e420b9413582dd12a6085c478416d91d2226c048816d04c222ec0dd813f032e02640dc91a906c61c9490687b9186e44fc8ad82e30e92047416242e3827e17d40dd81b706c603cc171866f101e155c0dd81b923520b1627f894a84c306ec0db816d1dbe04fc474889b032e02640dc91a906c6144c08f82610bea1c9490687bd0f821ee4419817501e60b6c17182e50cde19f440786b912a63aec4a34261837606dc130879506de1c8417282dd134909860dd81b92352254409f87b90f624b1c09c88ee82db04fc474889b032e02640dd81b923520d8c0db82610972144c08f877112a224dc4d286b90e420bbc33987950f8205b40ba82c51e691dc60cb920d0f821daca2244b991d2024445d813f032e226c90687b9227e456c39281bb037246a425c894b042e23b447344b989fe0242130c8e9012209842ed8771097222ee27f8996897304fc39284b88ee309842ed813f11d2226c04887710bea48ac21993e68ee324dc08f851309ca226c0cb8091001e141c8da88bb273601fc6f1877107ea379a130c89b037223cc9cd82611bda23ba479c8e911ea047447948f5812213fc0dd81b9235225444a5811f11e7065c44d920d0f821dac44d92fc91d304e40dd81b9235224f400e800f011223a446b489b91ca226c19b833d0272235a476c13f037212e49cd927a913706ec0dc91a911ca24f409c889a91cb457404848c18e462482048c1390121155e18b88ca86c30c041b040918aae) (ReplayFast.packedGroup 6 0x22c40db925b291a33f445c435386aa0242135c123037609aa122c245081602441a987e1010201fc4c4835511050d4e048801d001e43041a9808a909306ec3fbcf651f7a0a9c765424588160b0409f8123039a09123f0c1bb0f6736346da82a71b9117de1878a6f0f2d0916205812306be091422c88c686bf17dc127c24f061a4d42135c2c31ede0acc75f424f8816338c09181bb231a04fc122843327ce093c0e6826b126d091609f809901220cc43f081cd125624dc0ce87b30bea0d7c95e91e92606091446947e1827e02640488331117a231c0ce87b30bea0d7c95e91e9260609144574123837606dc09147b385e60b9c45c479b837608fa3cbc1bb0ea73e0476082a71ebd1ae609f809901220cc422e89a111d61c84932416b827e0244198905b00f202649c4816a8c07119c21745f78a8606dc2a585b1041910d60cf80b488171ba4048431b8e664bd2135c45b1269093e463884d08b6230a11fccf9255a345a091cf311d5e0a9c7a0402182461134010413b8d4e4c9a091c865086a0086048833104d600840918167113a04ea0b3c19f0e461f6c3ff85288277048c135816723ee008409f87230276208c98283ff1c89059e048813f12ae0d541ab834b11b6226492889408277067c39188070a51048e13580210e46024409f8865024621841ab835506962124427885d042e35343cd88072421048e010826b01220cc444e4021827e04ec135802101220cc40b3835706aa0d2c45288831122048c27f88a082cf04fc09d809904d600842fa8091066206e40b3889912ae0d64a0093030816236a0b3c13f0276026413580210bea0244198823f02ce225211fc13f013209ac2fa8091066222a40b3c72528024c0c3ca87c10fc60ffc8fb413b804209ac048813f109221cc1ab835106b222a442e884f02ce1ae4280886e804309ac09d802110ca21cc42e823f109e0474048833106aa1fdc43088550e4a0dcc1278602847f047409f80910662085c6a687970f660c6c35c84ff10dd0086135813b0042007409b800f0112065c09f809900fe02d43a98755227e1d9c8ad860d0a86154405885ef047e235447591630a0e237a010c09106aa09ac09b81bb003a003c1af8965122a00842fb8e471c560a9c75b86e7131917de06c850712b50d7e09f80990bea0244198835e87bb396c72382a71c550df6a4681f286bf5004429930282771f8409f826b06be0264048833102760d2c46b807f260504ee135835f032e04fc04c8091066201f493893030eaa1d9c00e8137001e02240488331037606e41a5942b023604ec48a435f826e0244198813f003a06e4007834f06960224427886106be417a135c89310ee0f74135837d0fc225321bec8ef03ee1f8449e426b827e17dc04c83dd12a2224c0488331111a250c1358883112a1c9c932426b833e0244198813f04d6239c03e92710eae1efc3c9893d0d82483a135c09106620df4135494381220cc44ba88eb129a25943658825132522361ee8893012222341a5894c911b25442fb83dd012222341a58890911b067c09f896111ce01f493887550ece22344a0894b297202c4048833102860364281894291cf235436588e692c302441be834b11a90df60cf8091066204fc03e837d24e117de1ee8893012221cc42e834b01220cc492c886087bb0f744a8837110ed0f761ee895111260244198813f10922194439884f0336047410b8d4d0f361e5c40387b324be1bbc29443dd92a2224c09f83dd12ea23ac4528217032e01f46a6924d24e10f7600e8951001e022443b83dd027e06e444c85f711b50f76048831106b604fc4b0888307ba1e6c8ee9247115e07344b4c8b111a50f763ac807f07b9258609f8217010252e24a8c09106ae224c048813f115223bc4ba835106b2253447582171a9a1e5c28287b3258e264a477c09106624962454c091066204fc4ab835106b224f446b82171a9a1e5c28287b3244a258243bc89310ee22a44bb899d01220cc409f835706a20d644b4895111de1e4c10b8d1490ef21dc449899d12ee0244198898f24b225a24c7c091027e0d541a588ef12a201f4a134893931e21dc28588a9032e25dc0488331027e00740078893011223bc03e92710ea61d5c89f87bf1a9a085c4a8834b12d20084490836f1b1a0ac46c04893931e142c04883550dd64e6c449498f8a160074007898f1322003c2a1882f003a02242a8801d07de06e483787af11b613fc1ef88e693231bac048498f8bd6263604593888277363409d8db493170acc166498986ae02424c3c8cd022126160278d5c930701fc89b498180fa48ca4bfc0750bae08ca412c09b033a020493283df016a1bcc412875292fb068c8fc497b8e521f124bccefd05523b624b9c0a5004925c61a1925892df047c1a292fc92d74f149d94967810e02144654963a3ea10b4a2a44258b9615dc2c1882f0012002c1d483ab07e2109449486c3220a1c6439485b092bf15c425486410d4e19b24aec4a92651256601e808c92ab152c2a185b692a716a436486c30269253e35f86ec9293156442185b0928f13449d949458b0a06dc2b886a321ea50c42ea85588b0f161c9d046698cd210da008c0111cfd24fe00890d292770044a5a493380224a7a2adc0110ab524c60088d9a925f0044a4a466180221982496c01128d51b0e00886c29253004460849278022)) (q (ReplayFast.packedGroup 6 0x3d32477cdef13c923ae15e8e7691cf1ff414944f9a27a507c2c085b6802f005400b80130b46254a0c3c4f9030d04d635f813491cb0d9c364851a91bf3b3c72b82a51ed1236e12488d7848e388a46ac4e309b62cea469c2b70572396a155c2ab05363d82467c6af0cee0a4a464cab909ae2ad2463c5fd26ed13162628b28918736ec7ca83f91f2522f655e90b91f660fd47ce48bb88ae085245cc335276522c61b480fd032522be18689ec86930d244bc8e2e915309bc0c948a5863a4582326c04d0092064a069c0d30c9a35f2154c4a519dd0a261548288828f210c0a38192914301c40c9489d9daa3f340fe8d2c913337146dd83cd19a122565378a5d059a0bbc530413b82762612449c13b1289161e09d8586912304ec4a4442582761092436c13b10d9223609d944c906304ec418488b82764d3a444c13b295121ee09d8d9490ef04eca56487382764792437c13b2781219609d944090c304ec737485d8276420a093c13b024d216609d939490ab04eca214853827650c2427c13b280d213609d8e60909304eca2d484382763a8a416c13b1d311ad609d86b48ffb04ec94447e1827623ea066c13b01991f5609d8b428f7704ec8a4479b827644323cbc13b10851d9609d91868e3304ec8a7470582762392365c13b21e91ae609d91048cdb04ec8904659827643a2319c13b0c65030e09d80c28a3704ec38c41938276064a28ccd571a2110d621a8a9484d306641a087bb04d1112609d9443216d102e48986ae872304ec4c283a8831b151c29f85b482ff135c5bb413b98b21124205813b17920e4423c8ba8827706340bf8111172a15ac205813b19e62edc31b84890a321964416877f0cda2e5409d87051b122e2c8898bc48a3333cc5db84890a31102e0c6817f0722146c5d443918722102a336cba908170ec4205465b823e4d7228ec4df09aa2cea28cc13b0a3214742fbcb3709b22cca2d9c53f0b65147e26c82cc8a3712b408844498a32147c1ea83bf07a2317ca30845f191d105600583ec87e718dc1f9428b8a8e19b209dc18d02fe044409d84ad082a06340bf8111027612b4145840b8816317ca308baf079631ea09dc13b031a05fc6248110851704ec28c851b05162fe40b0850f177612b46428449192e0f34a308c5e889312b420a428b8516331c15e8c1288170f24205428b8dd204ee2fb8d410892196c5d18b95173e0adc3218b8f095e031c9928b8b02760a2a32dc5f70cb61b2c35c844918261d941458d1318de4d7c5ee4765856e31e2365c65b07aa317a35cc4af1a25196e0c6817f022217dc2b88d410d4e112425792bf185d17de63485f7187118e610387fc8bef0ae46024551803608d2224c449053e3012224cc39180a0a9c3748c68886b2a6c5514415882a2eec1da8c84882b0efc1d88ba8881732141ea8ba8881315ac1538f4286fb006c241437189b62dca1b0c8050eae10d21afc54d0a7e17ba1aac5770bdd0c6e004937485b716bc109426b8cf219dc388890d25fd0986182867d283e1acc2c281e7022a40ac8a6424f87320e5c004853b0751087608f83df08121f543ed87f5082a1be427641f78c12147c1b5908083e707ec0fc8d6882d71cac58e41238cea49da058d1f51d35022631c85630b86196c41387890f3e0872010c0a1014a23f200fc0bf091e11c200ec01f10aa007c0108091003a06e40078123119e05ac48a834b06ae02c4445808900fa36b20b5c091003a15441b6816b0e4a1c843938921059a24742fe82db08ba0d6c18d86cb07e105ae1b688cf01220cc40dd81b90f2a1ee489f816b11160d6ca15811b11c105ae467813f0132024419883510162456c49082db123a11449324123803e048c490809106aa24541ac82611115048e048835906e1007e010813f036e003c0f985fd003e048c0b589550c6218ac67e843308ba50f442688c91186093c271843903ee22ba0b5c123003e07cc20581bb036e1c0439c92c50bed048e0f9801f081600840dd826b19c61f748c681230f360d7c02c88bd1186115c393816b0c4621221afc13f109a073442c426b803e07cc39880210bfa06dc0078cfd0c6218ac219845d287a230c671824f803e06dc67e8091066225ac45e401f83e606dc00f81f3248e0244198824f12da21ec13589a106a7115c92c424f83e6491c0488331049e21841358873089251ea135c02108ea07ca127c36104d607cc923824f0042102c1a9835f08ea04fc04c8965089a22221afc13f033e1c7c22b84e30a5620143ab90cc86a7491c0db820d0b2219cc04890b106be259439b835286bf164433990b101220cc409f8721033a22ec83987c107a21d644248f190d72188c3b243538bfa117490c426b83e6008442c9247127224ac048833108ea529c49a424f83e606ec0db82e519c216bc92391a104d6093c17a892a84d70b04175824e84c31c940488331027e114c03f905a849f24e4173896c848b19ec35741f383e60914127837d1099093e0db820d048a150c2a585b0848b07cc205813f0376463442c812304d607343cb830d109907ce0dd81b7049e09140f9893923420c041be88c883e709841278091066204fc0dd81b706a646841728301291a07cc45e88c7033a0dbc2fa87bf102611649de435384c2102c127835f0bed0986122824f027e02641a98969116224dc2fa871d0fc224d40cf82608fc3) (q (ReplayFast.packedGroup 6 0x121e390848692634c04499491f8a7a24c2456c8ad123d10fe21f8dde865f15341974903803a240a474c01d11d1365627784a10a7a0fc400d853f0901364e2f385e1003a15623b2c1cb0ec921e61c288788c231c743084b9d89222e72470c34311c102e601a80b891870344a3143f587ea230c7d683fd1b8135ae88481e1103d35867628f9d049636ea6afcf9f1d8a0af47264d5d9f8e3e642038dc2802f1cc430f80170a35355e12e8d4b046d35366a68dc723de37026a6cd4d1f2a101c7dd4d4d880a100c7ce4d4b84ba0c741314c6f8c3618842c28c6e9a9338948594101a61204026a3c3bf2035351642a84ca84d709ac6664d4192d6004498c4d3f869e08da68fc0cf032534566308b7d880e2f3a1b8c37116f925362f1894c96b703fc949871310c928d697886b2946328c451a8b2506762d6a51ace6d06822c62518ca351cda28c2689ce5107fe3602688c94f0a1d343e69683cb1f3d19ae33588ec99eb15342ea8c4d0a3532be657916e99bb024448b86a7232d335e67a8cd707f6337267ac40707fa35aa0bfc4dd09c605fa066c0cd111133ce33d9282924b246428d48f18bce1cac47888e3124933c68189027078234fa675c6c311da146a341c6830a3524ee398893a9183035c4604ce192265062663c5ff23cd32c695c8941195f1c243414cad92262db4366851a959f0bdc56f8ace80e701cc1f641e78c9a079a655d3211571329618f8860974311e485a4b91839a2aaa575c66d121d2b8e42993269443288426e84e115d52b7e17982f905992b6e434866728321c2433c88f118712b4e3608c3894471afc28d45d98e1217620fac1f514462bac26a8ade94472b4c2688ae283eb2b6c5118ad683df0e0c5d081f503de2e42603c64311d92e861c18ba103e2301a64fc4d9290e292a64bc2ef24fd323e0e581e50ecb0e0c3b2451f9572147c55a4ad389be288e26c8ad294432b6c2718ad68cc315142a686890cd9161e2c3886a88f3198423c40b181623b7a19ec0ed1b550cd619e8a2286530cd41a18a20825b0cb409688e7065132161ea8d1e98ff40046c34c7b8e423d6228cc51925c12196432944f0ab131e67628f9f054e3d8a537c3670325046608c8d1c912b29bc44a4c7781220044376405b805a016a1d6c04f01fe0eb246dcd9f11b637aa638c5d5046131be1b4855913361ff49964c698baa146a46bd05511ae3c9a631d0b50c552fe6398862b0bf22fe262fc01303c531665e78c610496300244ac895059a0be47f84c4d8b021a2204fc09f0461312661d8b99079a316a61cc72b0dd930be72582bd1f1d3086610823b18010b16760823b1e8d090696482c5048e090475a4bc584724cd45e24c139ee236dc1238ec0982317842f388e3162121064208ec31b72092c7c64c0f8b5e0c341094c05a5e233325fcc5fb002242d25e2cc2125962f3a1fac8c308060fd46df40c19cb6391c0608e54806f00dc7154b4b85be2f14380871116952fcea5582cc97bb159c7e74bd79d7e3b340608ed4800f36d40038f6c8a6f216429b4bd387960efc73e4bc98b4a186c311856f003a15644f885cb21bd2f164cd82de977706a47744bb7933648f25d7c18905a609f25d4c5a90b461a84382407180e245125d1c39b02292e7e260851a8adb2e7c104456980e208d22b2c5690ada15947964b9f8b0a21325cbccd92752380a5cac88b0bdd256e2b7895a827318ec09c4b8f8e221c0c3574b8b8b06513a5bbc3670a361b1633686c496e71c4c0c584cc8bb3176449440c181822e5c98d4b498e122d22190c32110e52db648986aa96871cac5a1851a9333266483143238baa0c8a5a4c5d913352d0e2c383ab0cfe23c2191c32304612cc6395862a90d704ec1d5443590d610d2597c64d03c52ca63b2884c933f1b5c4cf4b1d8bc21cac2f386d51623266c28d4af38e120c7c16f4abd809207a254dc8fd022128b6394884893df17fc132813f06d61cc4489851a934b481c53d49a38eca07a2362c6c50ab11a0e49286830ab125264a48b6c934306240bd8116932b15144ca499f8dc6146a1d4c587075126761ad86e111ce50aa4cdc6850d0215622e9c5d30a35266634992d8932f141c23349958a9a1a22352c69f0d4a146a4c9cfff04f126462e68558931b113c4f243218642064a4c4c6d50dc2146a262c04f098902a603680a88e0f262438390590d22414a383c68f0d26415a1e9c7070e2e18aa1ddc6bb0ab10ee61dd8d4b0772351a1ddc3d320920eec82643d3931a0ee61dc83d31a89263e48986ac931b0f048224989a032405c3469014930b439c70546fd8b1a1bf24bcc1cb07061ff416c888b0ab125de39486ec92eb514411a496d82b2053c0c947e180d21f848ef486790ce2ce23f0c0690f36054c02687e092a3068c40a486d8bce1cac43686cd12a123ae475904e92d7244c38249698db2214a4b2c50b011d24de30d893692c31cc48ea863092b751bc2d849578eca07aa4a9c859011925463b28558929b33343588575122524de04885a50ade18843ea85589237246c0c948c1926e23024a5c2b1056a3b524a4c2eb169125168968aab155e0bbc1664943a7863eea4a0d293257124f67658dc1048e3e1a49cc7010e2218ba49bc2bd1d6d24d62b5803519d524ae96d8f7e9197232c264492191aa0b3248ec661081524564e284d7138123ee6e08ecb047a) (ReplayFast.packedGroup 6 0x7bc8f08623015a521c266870d2716225a056c2fb058e188c08a81ef0d561f8404780ac8fc303b421a88951ef51aae00e82c70c3603fc84e8b8b02fa23c2163c5b9049626840f791e1058e40ac355906f149e294c4d889fd193e01fc6e146ab858e1336815808e858f0bec12581ef099a427416381a320de27f45298a45148226c4177807f1b6d13362668a4f14a629145208a4b05de13647bd44cd912a008a163d2372139092e2dc8115134207bc3cd824b0ade46b499a86230c4246942c08583105a43b4949832327162604386424b822a26843cd82fb0b2207bc266902b04964e2c96c8a53148a292c4fe8671058e28fa125d02b05f607bc91f91091d36092ca408a4f14a626c42718d531a66217a266c11513421e6c17d859103de1aac07f8b8b0b6e15cc26684331bea293c5298a45222a2902266c939099a1d3c876897f0f5d02b644a8f7b1a3236dc7bc80ad10f91aae17d859103de37d43f08a4f14a629145208a4b136210cc0ce86aa8f3706e401d8069266e23343cd47e183de37d4386ca4f14a6292c4d884d91aa51aae177870c864b294c52082eb147d07e653282cd09b229a20f7c519064a07bc0b681b70b0a3b8408b817b03f215bc9e585b50e6208ac8f0805f0d5631ba115c5cd169507e60b68585064a08ac32b85b50ae220840fc8a2d00bd07e6192811502da161411585b50ae220842b9865719c63b8408b81a302f61f840fc8a2d02da16142da85730ae238343a788931dfe343c1598f7483f305b449589631b1a1d3c0fc8efe912705b42c283251c1a3824464422b822a05b42c28ee1022e05ec0db83250e6216a411591e103ca463433e86af1b2e190c48588e484570c941158e251ba20c9408a816d0b0a3b8408b817b0b521cc40f781b70c5e366444980510d5e19dc8c7843108bd389608a816d0b0a3b8408b81a302f638bc2d481b719c6092c8c690dd0bfe38a2115c11502da16147708117034605ec71781ef1c1a0c94420822b1ba3187c2fe8ad11c4908ae39881b71126208412286af1092156c86e822b053223226ccc731286a37448c688210d92365a5a5c7310b52168c2ad8e070d5d25562c1886a8caf2e3c2b89376864b14640f781150b7238340b68585234a3b848d68573022e05ec0d181a91c5e255430f86270cae258c95c91090d0e43fca43851b22c20c948f0496382da24ac1258d8d221207e466f8efe8caf16e408a816d0b0a3b8408b817b034638bc0d491ad1c1a37d495c86571441255608a85b902da1614770811702f6068c71781a9235a38344aa9451127238b45a580c704964ae45108941290e03bc4b180511b324782717d2d30fc2478490e4e2d82da46942b9874f075d2b3e56f8acf155d092e420831d06b507e60fc824b1a55363666881f91b1938a61ad822b1a8137d644a892a931b43144c68df51f1d2b0e17b82e9158517de2fb82cc9c1b38347bd4e259d96348c0fc8f789c4720b42ac4e1f8ae64672170c99b05c138760418081134d384e3048e129c2f19ec1d54e13814e09fa02fc58500bd37fe99690dc9ac335841e58d2b19f2092c668465d8ba217543654657894a37fa29ac65d0a6a195a708c2b92025383669381f91d9d38263a78f072815381e34e87049c0715e425583969c0316647e24dffa1fe1d3c26384c90b1a3c1a69ec3cb076234f26fed48703c647d40f28107289d37e62c185b49bef0a7475f4df585663b0a4c6d0c51ee1236e229898c91af2a8c22d89c8849b235c12688da95af0ae474e48eb91d63bd2440cf09210a0a9c7f3424d849a2202453cacb108e2b5a1a4c8a7069137ce773931b1e4105e60c081789be3056c0a8819281133e1c7de8f651e9a02247dd4def929637b618b82cc96931c445a44dd59baa38aa68fcfc71f3210047db45d38196347a1f5c5d307d537ae2a683ea9bd3298410a8a689817302c2a68fde830f061c0664a6f819e032c53782909297252c7608e49057a3e026f3c2cd0b3f167ca014db58ba60fc215bc2b71b69379687387ae863b41bc18e88409b6b0a947b047af9b6a1eba356c7290d59378e7608e49054a3d7a511c72f1445174e2e785d29bc31b9c1204ddf88fa3f0a6eeca911526116c4df4da5847236926edcb371c6a2c7a6ecc4ef08f9252e4a58e2b0566396a6eac2bb1da921964328ed09ba321244d14dcf8cce1ac2617cc2f1d85371e06393ae9b7f352c14a4da79ca60af47de4b958baa174435248c1a9223c52432ce59057a3f32355c3690cfa222a1eec8c107b918663948b950d55101630c886487f3369c4bf43f79b9e0fdc1fc8dc687ef10141fb8dbe9b9f37047d683ff1f750fe61fc8fb2931f17b44c74dcd8e661aaa6e4cb730d052c461b48b1088171ca42054db59b6a4a5c6e34db587f60ffc6dd4daf9b86101c7e3422f845e41ba0f0c22303c136b64f4917721c136ae27a84309b53151429e85b49b4f4b348734da592fe41ba2d9c5470b6532b63948cac9b3f05f40b2468d8ade16d42a28f14862f0c5c9da8f7d0d1a3e026cec605085d366e95b89049b3301d40124b958aea1b645ca4ba58a7651ba0f0c1e10ab121e605e887893033b3c6e182471f111a163408685121a4bc20bcc17902c91f865d287e091cb1cc4472493386862602412c43b1049022615180888a9313542a441278346049a194d30d067e0ca20b3c45b02cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fea2efc1150e1a007449d85a9058e1cc430680ad0472245435580e9123a16f42a682930cce177c53484d714c9177e34883cb00ae451c44085df102e1dfc0e28edb053a3c2a348c69105660a7467d46919a720a6c68645f7977617dc2b987d50d2222523eac7d51ef517de3ea8115177602b47bd85f7112a44f48d0923f0d0216040638dbf27b24d0c1d547d5822a05b400e87d505f615cca4087e10c3e189ca288b5b27151f8649c9293095a10d23eac9a121da2eec32b479b8b52007449d8731285224e431790dd265a301c35746c78e62007441086af1092156c36381e48e9b34f46a38d3a8e0f212c7e346c78446017a348d1a509f1195e44a948712424e2c17b82f31635183e2b994728c074fec8e045f7a056225228ec2cd0a3a17da27dd393151227120cac445166d02b627d80ad032a17ce28786b0832b02b427d8519032a294c18b850f8962045227dd409015b02b4257c573174502b605681951d5a45a44d0930b0356045c458895501f650d40b68a4b27b2134c2838a4885f734647b983cb1ef50b16348898a8497463c3ea9176832b0654056873304961acc35882c505f615dc4b2801d122617346f043e799a2009c69242fba812092e0568195058a00744b2930b04961bac12042c5832a0b143588115099a1ba442042c5822a4d044d09169015a06ac458811701f650d49858ead12aa04540ca93e7099a41bc162865704fa36942188460858b4f9c22e8de4849b020c04089ac832b09343758194849b02b41bf9169134206ac4588df5032a2f9408a422b8eca079a0cac0ad22be45a44d081ab1162065444a8c1283df0b147b8419592ca02b60ca80ad03de1b9435841ef845607bc4d882fb049a1bac0ca42fb83de08ac52982fb148a4c2c4d0811522d225440768a4b1492152451f424d845607bc52982fb148a293c4fe8a3f06820bd427190148457065437582fb261626840f7811522d208ac17d80ad03de12bc3f0801d049a065498581ef022a023c1f3843513010f9e39585e70bc213ec2fe88ed07ce143a27dc683195e1aec27d44af8dca0652202c0ff0d06101438886c7219509360ca86eb022a03b417d80ad03de0934048811501da0bec0ca86d90d9a15d433184af112a17cc2ac899b0eca44f22f9c5cd011e0902257c1151342304c7b8879b058909364c682cd13fe29841a18706832b4c2c4d081ef022a45a42f98195205625440768603049a0cc40ae84af149e29445228a4b149226c422d8946895f232496c88fb1216134454c89c11de22a02126c603032a04548b4902b015a07bc12686b122e2430c19584af148a290451f88dd148509363018115032a03b44d0930b22d2254481585f3015a07bc21a8895049a40c48198a4f14a2291430782148c0706940ca424d9ea61d341264195832a02b435886e90c05242e5398a8305ce29a247dca7114fe0b9c5314603832a338c2f980ad22e247540f784af149e294452289b108b628b451f8603148112be7a9874d1081065617d84af066217cc0f78195149e29445228ef11361065617d85f3022a12bc19880ad134207bc06b916911922254458819511f62a8c5438a05154a272446b87270f2624cc03e87c102de4ec247dc8fb0e9a266247dc8bf0d263d42464c92b0f36008a257c0ad03de04548b492ef11923d4c5278a5313fa291418b9179095e290c52484df1d3d232697785f3015a07bc08a80d70e9a21045278a5314022dac18b8651095e292426f8daf0a4d1f8618b8aa313922a1c5028aa506863bc23a6c9a10f3604522f9c5f30bfa02b459844c5898a10c22f9c0ad25e233345dd85f303de1d34a2a929327164b643f0474da27a37d43a647e1a2823e923a6ca4f14a629145208ad1192d17ce08a89a1015a4c2c0f7916925e233345dd808f045740ac4a887e0815b08ac34680ac849715bc2e689130e521abc366882d002102b6115859103de092c2f989e9015a41bc5278a51136228f42fa8d02815b02b4671822b049604540f7808f205605747a98a4f14a226c45228a41147e116c301c2e7108d17ce125822b0b2207bc2f9906f149e29444d88ce9148d17ce125822b022a164498589a103de45a460f808f12a203b40ae8f53149e292c5288a4714921c8c2f984d10e99092e08a89a10f3602b4115824b119214ec29e85730cae23ec30183ab280a42ba47dc4651309232608a89a10f3602b4115824b037207bc46488fb12fe175c93e86090b0a350247dc11503de02b4115824b13421e6c46486570b6a160c21848c9983e11948e08943118345047d0489788c6250a449c1b91c0d1aae3558a9709a62a42355c4d709ba2a3a125c22b015a03fc33d8b8b0b6a15c439486ae845702b408a930b134207bc8b485a90b460b1c386824b0c461aac1158a4f149626c426b8d528457007430d822b19c6188c2d1824111f627c421783ab12aa00540d1899c8d5715749e3424b822a02b42d485a3058e07bc12586aa8e1b0074398918d0cfa1abc6cb864315d51aae2d484cd20de293c52584d707363572266c15f011d0b1e00e8731022a03fc84e867b1fea09140be864119d63aa2125c11503de02b44d0879b04960b1c30f85a9073613345278a4b09ae3572266c01d18b22d2c2eb87ae858f50a44bf83f68497007439880ff213a3fd4122817d0cba190448740ad858e2304163824b1342) (ReplayFast.packedGroup 6 0x312c42e404794e615740238a730aee20bc106800b284a2c3460e8a6e833729cc2bb8997072d011e5398577162e20bc00580470b96140c1f8404794e615dc417800d040e2c5c2ae830118de066c4cb8253173e08e4283834f13f60a3c7338046833729cc2bb882f001a00241038b170aba0c0463782390bb60b9412c85cd0a1a141c23389fb08521c34a2a82cd033607ac2a38d7d008d066e5b589fb08ce00740ed821f0ab23c741dc88d5144e28ac51886710b321844858819a8853081c180842d169610a42158049270d011e6918fa1008e3ee47298fbd1f5a37047658f650abe21e2591d0111ec92c8690f90e2962f486c5394a27962e289c5904b0996262c8c5848669164131ee010842e920b07644824c6f9b1229ca634c90503d5266e4cd830e8c9300cc91d44c78c92131a609c2d1063e146a247ce531f6a123c7ca4c0786ce0a3a13bc22104ed195632a81c294e728cca048583284a0c345394be59a6e3f941da8fee973f029c9a54a33a7b20e9e1d383cb289523a63398a32874f34741df8f90814f27a447440a3a80a028c05383a6808303ac02048e991d2515429d8f1a9717356c1538d2e970f3b547a081f11a59192e147864b06592e1636686d910b926ae7c38fbd05723b2a295d0971779066e4d5819b13c909de25c82768337066c295452391d247d21b0c3610a451a6638f869889d313a452d4b67940a01fc4e44a9b83562a6a4d6c85513592d963998b6c82f727a4871846102f603925adc9e9036a43825abcec51f3607f468e4b53810a021c5a94b55859e322a150c2a1056e3afa5a9c1a311fe261a5a8ccdf21fe4d2a5a5cd3504192c6e577833315ed266e4cd8a8891d327a4a2a88e9272209da575c18302f605923afc06f0ebd2b7e1e583bf1fc12b5e8fa81e323ce01242184acf908e29824b9c0a112e52b0e9888534952f0a348d44a8f885e0284a4b4a89a58a0c3a33acb5116ae19d45c34a8389c2134c5c2493f8eca24fa3f0ce3b0fc12a06538811094e715bc6fc4a7182ae052c0c94a6f8b0221da4d6d46909e22e7c4d6448d996612346544a0189be0b324f3c28f111a0a442e98423269126b642a9182933b519487f830e90cf2c7c59b8867108d266638087090e221a0a4c5ca77052603e408844eb86c613aa4c0c07f0165254e4ef8e9522c10a8e4a98981054652da4c0d00d053e3ca24a9d0571fb60a9c77b494d8e121c44389868291d7172ca3848db94de0a4a1b8c17f06e11c3638688ea9193236c4f3470d95ae3c7c15d8e368d0b2b3c967468183960e0c0ac814f0c9a1a020a9c15312a51a060ac814f106104d60f287650d82072c1c181e503c62cbc3b28013002a04d2017c02f0d0a1a0400e894d0e19083e107862c8d0b2324017c6810e6200742d18685005e186c2f1890d0ab61abc9858852805f00bc34046858d0216bc05646818d0226041088bbb0d0a1a049ef4985930a252417a82e7169d26164a48b4705d62d92107c20f08bd1a1644a801d0d0a44f24c0c6811191014e02988fc914322841668b2505de2c3a4b1d373217925261668b1f05de2c2a4a3d34326391a0634086230e1924a647186ec923b2d4c1738b66804b04ec0c983910142009248ac13b032601b401248a192920b9c17a8b54871f11341c9838e8d2306f45054681977608244508681112a1a42340c01d227a1a042c0890d1271228610480ac864b01b445042f1864a2b0c16682f115550c869518320921721648ef48dd818e21821d2c3a5074e15149b548c9842202b2440d1c10756004c052949721bd212e390905a902f23b431747fb8cf2385a3f0c41d032500be2d7802e8d233dcc3488d188fab057c91a479b937643dc4e2470d841200ba363d33718d2362a348c3c71ef1175e61c894f27ed00be348802f0bae3d5c8fa8d748d2300bc9f992f10bae072c1c191690d221cdc0d5887f04551a4601792f1199a175c7ab8dfd0a324e2a2ebc02f25e233345dd913d112a00bc9ef44f9937647ec4e242c790b2022a017c79b0faa168c2d4801d015a1b1c386802f06fe1a443ea85a30b52007405682c722d204544d0930b03564f9c27c80c312aa187c70392eb0ab64c940b693d904ba23ec26985d71dfe2994159843c858f1f542d185a9058d1a46348879b8fc200ba363c1cb0f360e0c30f8e070d8d1a46017869108ba3ab48e08f748fab00bc3ea87e18ae6141c1cb47d58faa00bc1bf9169134206ac45888948fab00bc348845d0faa14ec7bd8ead074a1d323eac5b70b063dd2386c507005d1a46468802e8caf2e2c2ac89291a890bee03f8c7a83c3215423d402f815a04544d0930b005e16140f085a90e1a1e6c0f2861f23c2224c36341e1805e1614770811703462eec98589a1022a02b432b914d243a07a42ff922f03c214fc2b98d912212337c17d93d9295e2b7c5b041e1a3c2088c2ff801d03c22edc39587fc8caf04540178bbb015a03bc07485f705f622542ef91f527b202b408a80ef01d22eec17d88950bbe195a17dc02f05f617de2b991a48bbf17fc6cd41e1803a07848f0402f822a17dc2d4839b003a17dc49d85a9058e0454985916905f605b42ef802f0d2200541d593d88d234f641d589550012068c078402f8bee0bec08a816d0bbe1c3400e893b0b521cc434580ad04721214074891d0a9a0a4c3338d271f923da47cc8ecf005e)) (q (ReplayFast.packedGroup 6 0x27439b845d10fe213c4de89b30742136c283924f137e1f7c1c987f3097601ec830409d8642272425a862d0866271443e872b013a18ac8e589bb0bfa26cc45189bd0ffe1f6c94683df138614144d3908b13690c8600e8bf8842f0bd44da409d8fe22eec17285ff136617f44de809d24ea4fd4a59834b136a26c44db89b9042e4e343cc949e8553160c64941c38d52189c2dc407180e2042c08688a90641060628d82d11119044e2d7817f02261ba40c081c30e261c3c98393650c9e13fc15441c3830216bc0bf873702261ba446891db0c3e11d48e087fd16820b34270863e830316bc0bf87370226060418088d123b6188c23a9247003a16ac2d285590d1219840e193070f2d070e0b0835b0f2e30ec0e1837104ba439c5f083fb17a9070e61d840718c106062d7817f0e6e06ac00e85ab0b4a070c2ac81170b5e06040c4818b01fa15b456b91e0838716bc0bf88d10e6e187c0e1930b10a9070e2bd85af02fe23448ed87370c3e188c92384750b564c2c2a6863516c200740f688530ffa2edc31e81c3071610f616684d31239070e2b28b4f18b2455412e90e71bae341c21e82e72626070a31ecb6109c218fc17a892b22aa097487388f68af7044c08a816306e34dcc2bd41138b5e05fc468862303561cdc00e85ab0b4a0dc42ac8b770c7a2a0c03487d5260e044c07e8ad696ef16ac00e85a506e215642d7817f11a2188c39b83010c7a2a0c0348ad70faa4c1a541c25b1ea645521b8c01d0b5e05fc39b85a511a2188c2d58371125118fe26d8b328c7b098c420915486e315342d7817f11a21cdc30f801d0b56169431e863f10a62ddc43f85af02fe06ac0c5811111a2188c2858371217a2c24131915486e3006c9b9823704824d648aa417f86e205fc5414d2f8372233411a8233097221ea5a1c5cd037217f43418d2924424a8c0098b43086134a605190e09a33215434184829a2f411c81e83b320a5343630e88f09a0b17ac5394d019ed6345c0fe8ebe98bf2d6c62f83f087470e8c5874cfba2ea023a09ec19702791bf632686fc99eb3e7c69683cd1f9933a638f8ce899d7175411949578a360b544ab4ce98e462bb264fc6fb1a093216a45882e90eb21d47558976958b15dc539432386460b8c28d43bd993e0ef4642432986520ce456283348c67401c0da45438b7236a42a1856f2796244c43b4149829218ca66bc5b3264d334e951900f10e53346913838299671b0461fc72d0dd9307636786ca9187230c9bc4bd390d2262a5a3c103264d2d0677f8bd316812a4694981f494f3335c60e498f8dca263a2a5cc3f05e60ba45a345438a96150c2da48b9952229fc45c8a788adb15b410945658aca451a635cc6b21f932be0e5838323f2462c4264abf85e60ba455f428b8a760a2a655c0a316b532a610980ac994b4c741d74b8b94664c74a044b419a6e3bfc5c58b41054e0ec46bc48f790be23dc21e42c590be375c21e82c51a0d13de27b8072958b2b1419d8a0e84ff337c13f8e1327310ce619c8334993f34a41df8fa69683327c68041f983f237a2593cb27108e2d0264fcd31054e359264bcd4b26b6355a34dc5990d35192e325898a97ff0d24195833490571d843be451f8a3e2caa40ac82b22ca2ffa121c3dd124102267dd8f871e9a090c0444395872a01cc40a4c8b96ee237263bca6124b229a2558ccab156131be1ac919698b337948374c1d9ab235441ff8cd298230a44120429f853e391a0ebc1d724f9184667386111a59301e58f8847166d2f166e388e686fb0df41f842b79c960adc76148e7980e239a558cab1154e2adc9408aac96d73f247b482a71d9d054e047803b02a52cae5578e3515710656595819513c52af68f08abd04f12cf69a382cc898f0aec2638dc8967717fc8df4b138eca07aa057c19d241602ba4c3c1a3130d02a613780a8927f198c36686d9127d263e2f286df131d25e61b4897890db17844364b0f85764b7a14cc299055928be37f8a2e94470d945114b09978a316249dc54b1275247e00e891e84e7174413949918372264256dc1972445176638885d895af174467a4017830a005a4bcc72b182121b60db886c837706ec4bc41478076051a496c09112592a6e6b5923e945f1c2c6524a2b8e5231da513c09115b5264e13e89930306460219cc34506520ce451749d1941e286450d82851351217603f89d0852317349959204819f0a4c14880cf22f10cd61948b13066a2aba334d09712fd09ce13992a28a3b147442e851d144e2c24515821516322cf459d8669161d28ae16688a105de22e45834a279292376a4a6c94d135b113c22889d6929b27542298ae891ab364453b80fd10f521e60bc91c690bb2ab455a8ab3156e19a4555483d89721e0630390e286270c4c7c342bb8e022532157c2bb205a0abc1598ef4857740b47088eee855b0ab415d42b5894a26b2156c2b51cb60ab47c742b5855e0ad472542bb9ee23e0415d8e488ba7174c14740678116019c03286588e1b1c3414840c58b920d9c062812d0e1b0da4168888a8c230af467c455f8f023ed2215c42b008e4f9c2158a7318de08e4a1c89fb107910ae53980470aee00742f2872916da265c8ed40478dd6011a214c1ab08cd011e02385b9008e0c3c07e819b18de00745398577162e20bc004800b153627ec3868de71f710ee63a790e115ad011e375804684a7) (ReplayFast.packedGroup 6 0x1f1c3ed841307be0be21edc1cd142609b450c801911a2286a174c1cd142609b450c801908ea286a00cc1cd142626a42da83db141e006450e84e10af60bba00cc1cd142609b450c81ab09fe1ccc9f383db141e18340de89a908c200648c28a0703ee51946554019839a00642c8859d27de27f451682e887b70734509826d14320f6c37d86f30b6a06f45048427143a166427082150ca61f2c41b8694884f06ac184c30b061202b21edc1cd142609b450c83db28a628721edc1cd142609b450c83db0b3627f492482e887b71c740e68a130b6a06f430b881d0f9208561c984e107b507360e684bf1439073621b8a1b042a283c0de89a9039a13e44fe84bb0b2246145038f0109e2282a0e6c4371436109c10a8a0f0e4a26a40de81cd088e28420e6c1cd015a26a40de8215141e10dc50d8725084e506c0b8819d27761f043ac843f0f7a1eac7808a0b097616443d486fb05970b2c0e5927c897707346e74427935210cc22d93e7143107364d48215141e10dc50d819d037a0b949dd87bd0f0a12fc50e830d060a109c4fe8a0b0b2247641018a110396073493e8a06884f139c1828a0b042a10dc4d48a0f033a286c17293bb0f821d643de87ab037a12ec213843f012a05c4a2c9418886f15442a489fd0a0e10dc6078a1c8aa310cc46885508a9313e410a8a0f0a0e211c50c44f9842a283c1798a08842b48c428384f9143106f60de821509cf141c50c421589ce285425d84d70429139e0de89a900b227f42738a1d061a5082273c1bd097f141c21bca190aa2138c10a41bd9352196c50981bd14360ba4136924914310bbe34d888685d3284c5058437061a0c1c50e8a0f05de0ba450a4437822a284c1368a191d5a285410984ff23b6285c67784d3072611ac83c42ef935209b450c84d505de221c3de87f3086e0be627f8a16837b284c4d4805913fa491c50782e9142a0be40de82db143906f650989a900b227f49238a0f05d206f45058a1304da28644d4805913fa491c50782e90356285417c9020837b285433889a900b227f49238a0f0e42134c0ce82ef01ee0dd43de87f3106612fc1e081bc85f326a41868a1d0a922822174c9a9033a284c1368a191d5a0b941868301143a282c50484e10ce6194c63a426d8a42154426e821584da286c17482152966283a10ac2e90c1227f445182150ffe0be43fa84e714390ba6505860913fa28241748215141e338c27c8a1c8c1309b450d9247141e085417282db0af628722a7c36b0e56146c35a88e303b650da136c26d143a1834290854f141e15ec4e8454f9ada09b450e89a9033e407440587c313fa526c27c8a0e84db26a40cf901d0ffe1fd4306852109ce282c1368a0f13a213c61738a0884db26a40cf901d0ffe1ec43fa84e71416200c3d58019035227dc198834b141228349548a17144619ec50a938d05d209b2273c67d231a0c1400c8a2d25da1b0435f8a13141a285c4ef884528ca285221fd0cd140d104622e862884db0c244fe41699352006428d887f06ca2dcc5038a0f073e153a072c6b71352039422e8a11086611a42788a1707be139c3fc875722fd039600c867b0e6603940be851b0da618ba00cc019143a05a427184db143218fc50a416984da286c2ff8a070bfa28444d48609003228742f88711087e286431f8a150ce20e8420884170fbe1f9450587f30f3a1d6c25f883f02d2072c8bf8cbf0cb701644fe463f84da494c50d443f84da286c2ff8a070bfa28444d48609003228742f887110e3e4b8c6d988030ffe0164419913f0fb627f441f924f248e072c1e08a0f197e1a42136c609003228742f88711277a208c3f189a904da10fc31f8e4080330064304c479142217f42258a1a88f311044d440198032286423c93e708c2006450c93e7011e11e438b8711083618246e686191c061eba304c6610c12281c4d48479143616448c2865a8cc3006450c89a90e22220c02c89fd061a244497544798032286444185fb0bf21c449f3861f1b9a11e4a044019935217c400c8a1b1a0616442ce8e9713f9006600c87270cb7338c5074019935217f4508809b0bfe281c0cf85f10e220064747863f99aa285231ec327142916d622989a884db28443048a07013217f450d85f104da16d450c426d8c12281c2fe8a1b0be21c449cf8a15277a09b440e81cb10661bc4172913d14160bac50445b5833e368a2bdc2f51411154625d8a1889f31cbc91489fd24d6282417b871f097626a40cf8529100a204c27c8a1b0b36185c37d90b089f31c7c25d819f0a521ffc3d88a090696283419884bb177652cc1728a0b255219cc50b87a70a06284a25dc4511351125624a872324b91256550871d15450c76837831d0aa20a3a1e9caa7172228fa1c5cac3126904e609c894286e316e42f685b50b021ca428d86cd0d5d0c8630f82178d962b8a04ec09d0642272204ec38b137e0dc44e2871f013a2704316843325e203fc95989c3042e26d41e9927503520cc48e68e8d01ae196c4d343d3886626ec74689a7068213e21c5c38b042f0b945dd821713750e2e4da8371138a137c31684330ca60e2ca5989b70ce61a6441c880709290e2e1b889c50c5a10cc97889bb0f36228c925833306821ffc4d889b9134e1f6c35a8eb30a0a17f44d989c31eba26f21b8c7370c56027418a89c0813b18b421983d325e24fcc25a83211392))) (q (q (ReplayFast.packedGroup 6 0x1e945324291936a29a45358e4514a9092e38082d111cd076e39a82ff0f8906ee0c48153243d04ce22887a681470dac2f085e7003a18742a78999014618944f4927d195634a46d681db02661bac125417d8bd60a642b782df0b4a186c310817d13221ff40dd86eb052106ee16f82990ade05f42d281bb040e186c31089910ffa1bac4c9429986f2157414c8623063632921bcc29905be0f0c2d285af02fa188c310861b10ee1a243fe88530dd609041748d530546272a174c2e9066b141c95c42998c36007416f85a502fa23c20ddc5eb0c46234416f85a50c46186c14c81bb0c060ebc2b78ba2837715bc31181bb17460eba0ddc17d003a15bc16f85a507761ae44cc85cd0376082214cc2df0b4a05f431186210c3615bc00e85cb053245dc4bf88f90d06028c1fc42998ade172c0be861b0c42007416f85a50ab2188c1dd868307a214140478853078616bc3758e3b126e0a641bc8921066a09044a2901487a322045478ce48787007430d82df0b4a25e21ddc5c907750b7e2f582de85d323440bf42df85be05f4369818e85bf05f4310888b28a21a84056418f8c4215bc00e86b9105a156c2db417d8c460b7c310817d21d6186c1748c4b031e10bc4f842df8c4618840be90eb18aa062c0c785af05be4cd46258bc907a22c24610933118690b7e2d286230c36007448683c3176631541e58c8d05be30ea1e1c01d0b4a2434311862102fa43ac0c7861b13e210bc16f8c55078630ea1e8d2b908ee2882174c6230bd60ba462a8b9907a2312a174c5830ade16dc056861b05d10b7e2c1856f105e486c0048c51075611dc0c4818b084a437a0ddc0a70c42186c2b785830a462d4466f8b9f040e130c26081bb05bd127e2d2821287b70f6c2dc448d8cfa1ab223cc15d021a042c4854447985e234c6ea443f9b6a006c444440b8122259c0bc410182020b0a1b8c6071add0b0e1ac82c304c50c4e86c8b3085870d641b8404186b20dc4020425381221ca42d385ad1251085e05288fe80830d64020826282d7039c84c404182d604141ac80910a1617b42f280410db21b3423389fb04a6197c49741018a1a486a020c101010e14348ed80408203142c082835913f6119c86b8d05055e04041ac816b0122179408281ed0a16119c4fd90d70d1624bc31a8239087d04061ac850b020a27ec86b8d0508ce0abca12858102062c3408081a50bca17b4048850d0a0a1b4c36f8877162230ec10b8c7328d212344a4410186b2435c682850b020a27ec233808504aa0abc8f5840b284a040c2c085850202033c1898f651e723de41618b0688170d6486b8d050bca17b4048840a887f3b2c7de917d0ca905ae1ac816b06e3021c0af8091010a261a0d8c701093d05ae1ac816b0ade098a0b5c16b020a142c0d88d0526ee119c4fd8c4b06e110de2a588fa842f06146cf416b8a1a476a087c6db0d9e214c71141058bd61414285821708be04142d5816b0a1a0e5c75088bc820b14348ed84370a16085c22f922d0bd60d642c290dd243a0414009810f15a630e434086bd23fd043e2f58359012215c42db88e3021e28b221bc359005e3374a099327042e17ac1ac850b08be0fce9f68c38842f17ac1ac826307e614342fe872b06b24c1c21b8217232d10de1f9930702b2053c04285fd0bd60d6404886c10d7a13d462081930862259c4aa442786b2057c13143f382be17ac0d842378ae20a2c2db410f821e321c1ac80910e2e43642fc85fb00220c3c07e81b102be487c4b6410f86b2043c38b85ff0bf608dc1318159029e079c017423786b2024486c85f90bf6004428685ff04b6400c11b8cf70c864c9c109410f8e560d64048810f02d618ac131891902be4c1c2868321232d043e598872b06b2068c1f9857115a630e4384870f084e48f407e88dd021d109e29d802f08273c1c08b43f38a1a2cc43958c8706b202441f988e3084e2c4420944278e560d640488b310a1a0fcc4948a6d26163072209c72b012224a40088ae3112a4d3401743f38b0a00ba1edd1a5005d0f6632f89268747245c9f940ab82de02ac0a043399396016451f40d1921e4fc2010c4670dda188c51385e1232e117c00e927500421c4c62a80d125720e8c4a040d186ce0ce461a402188ce1bb493a845f0bfa00742f08b110c46289c2819197011e1a0c655802119be00bc5a5830e8043140c3418cab16222f1437680d10042304421892b9128a23ac32c8cf081a31a0c5888bc50a0612cc68c80d117fe090c68b43a1831213121cac56f0aee50221c3c6b11bdd0be639585710d9a178430d89691c450ba600e8ba884db0e1c1f941cd812643c44f841bd88ba43c20b4c1f527b503960858178816f188c78a4019935206f40e68a1304da286400c8a1b0e6e0ba450e87dd0aa2284417c80b71d0a134c50a88850cf651945078169033a039205bc0b705f3006450d81cd142609b450c82e9143a1f74508839f074218f2174c2e914220734509826d143211e427081ab037a0e4c17c8e850742285407f88711aa90be617c83db011e0734509826d1432006450d82e9142213840d58883016e0e8450a80ff16e6513c43884ff1a1a0e5442f40b78f9a1d6c3e387db13520ba4508809b039a284c1368a190032286c23c81bd249e281c8a98a0f033a02da17cc1cd142609b450c839313520ba4508809b08f213840de839f07b2) (ReplayFast.packedGroup 6 0x12405443ad8e1e28ba1cfc5e91589078e0f48547036e14ec3c081e2871315c470340c58b8e0312096c3670259061e39585d682ef05dc0c34383803a20f21b2c54d0e190a8619882a0868f024449443238ae2224a174c6290bfa2b8a11fc5eb047d0b1e318817d0c5d08fe020815d8e56083a09ac5fd08bd01c6192823280bf28fc5258a530ce201c201dc05f07061fc42fd85fd035200ec08883ad013b0ef49e8403b826a0e0c02f9247035252cc93a8ce31776042c3f88cc70bfa17c439c91cb06ca02741a391ed0076097204eccfd013a4bc48e583230a6e41bc5298a41148e292c26d8416826b0e0c02f87f124a617f422f862c8267047456d405f99c6017c16692470e7252cc0d493f522b204cc51f89cb15560e2455c91530a0e04d41e98ab323b60e4c79b4133977649d49fa834b22b20e0c9238ce30e7206a4a28815d069645641b2861f026608c411a8baf06490576317911926fa04ce047906e80e326c45298a4f0266292202fc2e90c3e49d41a594b3058e4a945dd836527ea45649238ce328a2017ca1b815d12ba0e7c5b5823f079631e202fc07100bd0576671924728260ba430f843324ea0d2ca5982c7254a2eec1b293f508f2042c8ac859107060b9439c81a9026a21cc8378019077619bc2c08c4d0b6e4de42b98571078605749ed8119079608fa1e1c5071036453462843bb86ca267a174d275069652cc16392a517760d949fa8479021645641c18ce30e7206a43179119127243c446891ed20de0eec2658ad105d23eda1ddc95d073e1ecc3fb840318f10b1e9238ce3058e15c41b2873924ea1b4441685b6858f49d439c834b29660d940d48383058e187c44683dc858f18bc88c90f10f5a0f720aeca4f220e294a01dc03b02ba0b1a1cfc03f094e473a1c1c6eb24e90de670e801900fe26c21a6c45706c10cb61318d3f04b90a6e14d89b485ff1c6405642df8c461a32169c29b1edd0a6620c8cc084e315bc5868a6f0b6101360e5838326860124026896c804300842f3817d041a084c417800b00121cac2f594390dca1bac36985070eca364c1698631200a0a641388a97270d0b4e0e583830e5617ac30e845f0146255a14cc72b003a18c48028b55121100860be83c50dd6179c28685070da61b94395802084ff23bc2208457165909ee66f8e1327fe09fa12fd1e104f6127c0f542158996267438091c2834f45a4196418ba68648720b2cb492479019e09c803b00cd04e609c8c65031605140b28c3a8317300409c8c6500f205146188c2b028a30ec01c889b26a61dec408840882cb124c62a414582be12b44b141398272316c5cc83d518a904e609c86a7261504e609c930b06d2430c1c181cb0e260d945444139896231242588c3b027231541e583b103161c4c25484cb17563a344a341398e264d8c62a8cd10d4e257c5a3916f0225048e2ba82f9170904866c5856902c9036e0d18121022208540d1812102520d9c00e80ff024604540a286a10d520b4c12f817d11ca187c4aa81a7003a23942ff861f0cda17f406d81cd0272230212fc121028a045418582150d521a8407c80ff01f6062412f859103464b441b3818d05260f7417f8baf223a11241a6829905bd0d3610a812104be051408a81a325a203e40c6829307ba0b4c28488c900aa119c04942ff8afe2e2a16fca631672278c58f8aef00b2461214cc48523b63f0a12fc21502421a9c08a4215834604849688bd319ed048e07d81a3003a2d4ca36412181ce03ac0908305021621ec25c91eb02464a8c2a68a7719ed048e091812102160d9c075801d0346039c09491eb122a0c34182887b09722cbc1138cf70216502c182830d01da068c00e898b218614fc5b28cfd0d564f42091c121021621ec8f5806d01d6039c25c830b02520d9c00e86a702460d34113815f042a05f43648d5704bd08562158262824701b41398ceb0e31048681580e7003a0d9c67b90c305262e3c2a3853f0c8e1c12082d0c3119d036e1b3801d13e227ec87886c90d71015e37486ac80ab01542858a6880ab14345318055059a036c234946514ca11ac02b40db80aa0b345318393136a113414c819f0a4a200c3f787f30346127406b80db020a47345324105896a048c23f918d14b9036e5318393136a113414c819f0a4a200c3f7849d01ae015416687f303465194532812325a2297202aca63136a14843458055042a504c993868b0b72113414c819f0a4a20043eb8121020a297c51f912b22b2298202aca63136a113414c819f0a4a20043eb87ff0fea167c02a865101b6048452f92bb00ad0486226848b0d820d4451f8c390102176c20640db80aa164416f405580aa015e2828a6680ab26d42268299033e149440187ef14c60e4c24d84690e3e149c05f859f10661f2409b88b7116611ac2368a6500aa43547428a3f073e321c96b8a61090e297202ac0d70b2e164c226819f0a4a1ffc3fa88031066015402b811501b60b943ae8699101a1cf437b83e1024213b216fca63072601ec61d8299136a11340cf85250ffe1fd416f8521042a167c38f81a30ca21414533846b14ca03fc17f908f078a2a04210845e85ff0e7c1e084cf21aa1c246378a3e842b298c1c989b5089a29a414c819f0a4a1ffc3fa88030f9208541eb839f05be42b403d907e85bf11a42828a6713be4aec67b8a5e8533142c5348e7309ae)) (q (ReplayFast.packedGroup 6 0x2be432a823f0c362aa232ac9db15f2115ca3d8aee847f08fc31a8a1e8c9b0d0c31f42ef85de11d4581463f8a16287a177c2ef15f2496c30685b91c022c12177c9db08b22c14177863d85ea2bba31ac34115dd18861a78af68c370cfc57744ed898a13b230cccd7054b1cac2be41238dce024409141c1854a0702304cb130419181e58888e68633047418c43d195f22c0c57d876f13b504e609c83d085d304e4174423b827208ea0d7c139035d097e09c825e824704e40914271827209c2192c139064906ee09c81ba85f304e417c418f8272063a301c1391685060609c81808bdb04e44ab432182720c822f2c13919a5150e09c8542829304e40a445d7827230722b6c1390ad9174e09c85d28b8f04e460941e78272079a2e0c139191516d609c8b1c856b04e415a459f827229c22cbc13913cd164e09c87e08b0f04e446e45818272195a0f0c13903c115f609c8ae28af704e44b6402582720092115c1390455101609c8404871304e41c4456982722552191c1390645158609c865c8ab704e46da4551827237c21f5c13907d5033609c80cc8a9f04e45d4454b827226222a4c13915ad14de09c86828a4f04e46564523827232c228dc1390b0d142609c899e89f304e443543a982720ea2278c139165113b609c89a289cf04e435244e5827221b2267c13912a1132e09c896a898b04e4326439182720e4209dc1390275130e09c8890897f04e444644bb827220c224fc1391115127609c8888893704e44394493827221ba248c13910c1122609c8858890f04e442a447f8272214a23cc139109d11de09c884c88e304e4421446d827220b2234c1390f2d116e09c871888ab04e4382444982721b2a061c139018510fe09c851a832704e40c941778272519433d817712a10cce22d93b2865704e439586bf105904c61418dca819f29148fd8a4e8037361c09c81a7003a199432f9283087e1c2c30380cf172a08c49c7801b026228dc374832a819f069c32f83330dd2033c8d4433382724a0c18681a70e5210fc38586650cbe00743038c8f19fa18640d3932f06160c343748f53148a290c51f8a4106664a2a21fc13925064fbc352442580164e5a0d3c3050cfa4a0c182867d0e5210940d386af231a0c1421f41a78272507c2c28729231a0c1400e828d0d82212448390d9145619740d3443f9b2e0452212c6e9060a25ea210ced104923f2a17fc13905fd106e38486c4882f368c2cc8455193d100e005801b080509de005827687df08240ec82130b5617fc00e811513424784481822111fa044c33f83ee881f04e40d1891a84ef006c13b4409835623d2201c90512610fe68e8817d22310fbe09c85eb0e562494315426b8b5e09aa078c1390b4a05f400e872b0f2e03c21f1c6c10d8d0f4e2fe82c6874b10641d241b7827206dc58883d30a35016e02d8e5887c304e43d787e11a990f4e48983c380760c3a1dec1390d461a742d3888b00210e16569897486d715cc6fc4369a74e106c27f845e80e304e403843678bd60c4a1a3ca0300fa2942126c24d10ba0062158c5670ac23f2a136c1ed0e9633f209ac13508cd09662be826c82734c1c02281390b22312209cc2b1068e04e461d836706d62f3c1fe8c45177a09621a3c34718b60da41588bce86d330ec1fe8403188a44bc62543478562345461d4139a60e04e43758c60827330ec09c8b7c856304e498342ab8b0a37fa14bc4d9219102fe05f8c6a848f121444f8fc2847713bc9d3843e835f25fc4398c7126fa0e8428d41459ee2263476182ab0562365c725410f86d21a1c3cb40f18b56043c1a340dd81ba016c72c817d1c56339c0168be90dca396c8ed943904e2121472a868b0c6e4c54375844681bb38ac06e8d81007a1bac5f68e4b0476390a06ec2470dd6392a02dce5707aa339a027c3711931012e6ca84a1073a002c0068c0a808701bc4b983ee800b176c02190631f620fec1ff80431bf603742e08005008a3612002ce21000a380c7134005857a20641b887770efa386c3e791650942336c8778005017a374c4ef84e507ca103c1df824f1c09010e7d883fb1f36010c97d8fcc80873f141de8fc500b6125c06e82bd006a00f42b381af1f620e1487992570a76128407883ab0086004c025804f028a0f0c05f83e30e8620449b34145996e25b404540f1a4ae1284879853f00b63f1401e80dd1f6212d487f80f11ae6125c15e81450eee1df43c4916521de000405d80bd026e4024045808f052e01a411c831122d63d6a0a2c0351032445c11c90e520a103c624b82bd0ace02fc31b84710fce209c1e9405b828a3962001d31f0006016a06ec0dd01e10f5e286850513bd03c67d883fb1f3503766848fb107fe368401e80dd095a057c9b980f081bb3ec472c83ff1b424bec1eb853f1e563054792849707c23c4492b84a11e4202fc06e925521de1d741fc87e7096a37ca06ed2fb1e56495c2508f210c6e02fc7928497182a00ac1fc84b521fe11c43f5876301ba04dc9b9829287f300f4642804f009625b49a143e1877e3c921ebc3ff21e636821e9c48926cd0f4607f885910750f0e15e85630c6e12443a392f286e31df401a82bd0ec1061615e8035105620620bbc18502ed051e09c8146837306e41b843bb8e261bf20a9c13902a5092e0db893e837b1cdc0de416b8e22092a07cc0f902d50e8638883a08153) (q (ReplayFast.packedGroup 6 0x3740168c670a26009c03081c700c650e490d8555090a1d2405c86eb1189018e633802d01ba009c0c2806101ae4b040318c170c4602dca4485c908b60452031c2bd00c624d40f682df18b9018e031862318b9018e3bd88110eee1f3c90d84850aee0d543c785350d1652246538063184d071e30a8bdf0c4602dc8ed82df179a522424281ed057a1a2c1c5406180c236245e540618aee145c289839b101e2fec5f88be30c4602dc16f80610ad61e3c2de81ed17ce0f9411e86490fa5009e6c48beb18ce00b4a1e9439004e2f345ed8bd903f62e22013cc67004e071c1ea8cb4838f144c97987eb0ec61dfc39f81c70dd630220fdc371038d06163b885cb01ba02dc62e8c5707aa2e6a013c027176905cea338c8081bb00b46338c03003a2f4411c80dd187a0ff462385cb030a0af40b98bea830b1dc411c80dd187a2f441fe8c47030a09543118c5d0c1a1de43a0856b1a0a30cc34781fb0b420e4c29942558ee2118420c8c430762315a0b9c77105720acc1538c37186630b41cf8a73018e0eb40b941858eea1bac61b41738c3a189430340dd8aee0e6ca1c80dd18ae0614629402d98ce09540b982570ee2308c6018c37173600b440487770f9e018c6238299188615741da8c3c84071ccc122417382e633ec3b8417384aa319c3b8862318463174101808f0a1605ca101c55d04ae300c61e8c37007220243bb87cf00c6311c14c83b3188505ce0478173188e14149a241738ee209540478c67287e30dc943855d187a188c62e8c2300f20edc28981730dea144403187d110220a744fc8ae516d20e4c19f82030d1e14d214ec505011d095614e877104aa01a44ac8623187a2e6c1e68c5c853b1dc412a8cfa850f113c4f540cd89120a1c24e928f01990a1e28084f3268612ea135d21f085d04fe242850b027e476c90d88790dc609ac21989f10c5227ea135c485072e14f41cc800b027e01ec90d853f07e2003424088790a16068c135845f026a14241d0887084d742a484d83ff1c2901b607580e719ee47ac46a806d1a5d0986636847a847f14f42a685cd0a92249a0f0c49303c2108c23085ff0e2a4a6c23e4205806a3be40e44203833a43e2038c5e500e215344c541d1a3fa4b720dfc45b28a105de5e0825c828b1cdc315413f81da4fe207ac98509c210f206fd1c9238d025e11f89db027e0b941858af9033a025c1b783310289025e4ed823f027e0c3452b805915de0c1457a830b15f20b9448087c10eb21d4457d8261012e2c0c39880df08ea2c0422b88bb09ae2bf40bb8981143d025e3df88130f7a1eac3c2805908b2167439286132836185c10282030ace05c404b86fb0b7e06fc16480f5050e0742130c9db047e04fc1858af9061a295c3e087590ea22bec3df88130be217f458184590b3a0e320a2c23f027e2bbc1858af9028a036c50f834113b60c3452b80591a3505164ed823f027e0c2c57c819d15de0c1457a82e515ee2c6c141836f0f7a1eac9398afd28ca45847b0413f847e338c1358a57047e1ca409f928322e219f417b413f853a08fc39489db15f206741358a57027e010450f8aef04c20bcc1a08af506de1ef43e087ab0eb21d4457d82bf0d5e244422486c10da2051215fc23f0e521c2433d86790cee1a7457e892d271a188214ec0ad04d708fc4ed826b15520dd45818459053a142c047824d0bba0afc2c8861310461dac18c429d86ea2c0c11f872904d62aa41998af5027e2c041ab8af907a20a742d385ad09ae238c57e8aef048a101417383bd0ac2008a1abcb0113b60dd4581823f04d62aa44fb83570662482450f429d93b6504440587c3047e44ac75c829c86eb09ac554833315ea08fc2d7924715f20dd458083d193b6115c11f8cf315fa135c57782e724950dd64ed84ff08ea193457f882515f50afe3588e03113109ae11f813f057e09ac58142bf857e2c0431f823f19c62be439289db09fe2bfc03f811f0c6a248a15fc23f19c6276c57c833315ea0afc14282e715dd0afe57c84d715fa2bbc1ba82bf143d0dd60d1909c866708fc4578b0119c62be41ba833316050dd642d823e866708fc4ed8375143e036c58d8eeb0666135c57e437595de0afe1a082be85ef323c67e42ef8bce1784293429d943e036c57b423f960a08fc580829d00762be44ed84e30c350a765828b0109c6276c0cf829c847f0bdc582823f05de00ec230431993b6142c27f8a1f15de25bc57f42f7960a08fc57c872103562bec17b8afd09b618f44ed819d013611041ba941b0f7a01643f98f7b14ae49041808af485ef1c844ed819d15f6026c22080ff10e218f41ba87c10eb2473405a807f143e052c519940902763142177c53111a22be431e83d0847f2c1411f84e3160251f4582823f09b62bf407f84e3160206ac43882ef13b60bdc57c84751606166422c8ead05ca221c3df88130c26176c002850b291204e41f042f7960a08fc2718b0108ea136c57e80ff035614c443882ef05ee0c1c75642f7960a2c0c2cc89db08b2295c2dc8059000a4f944118759016601e49ee42ef81fe06ac20c841d1186064a11fcb0513b60bbc580819f047e0a765818655053a295c20b82f715dd0a765828b01060e4bbc198859913b61c7c97187ff0f62067c22b89eb282a105c37c834b034a2bbc57b8a1f053a0c6232ac9db15f2186e31e88ba847f0bbc5808b050076) (ReplayFast.packedGroup 6 0x764608812b11d628849dc40a1861a0152037c0eb081d017e6c48d0503120154285815300be1cac0be806f026a117c05180a5041a1b4c2f6406f8e5618c42fe875f07e9017e00e805f0ebe01bc10b405f8a16119c0c48d0502a60fd202ac18500aa037c0c4815300be015419e805500be037c00e850b028e028410b41478ebe117c1fa40bf8d0a02fc0d38abf148a0b9c52040df80aa051c06f41558f7608aa0a4c1550291051e085859e80bf01540b080df05ca01540af818522b2142c420805f028e04fa02fd0d90a1a061402a815f1082037c8ac850b07ae017c39489770d82161a02fc2e5061e0b3c07e821502d2017a0a3c0550296055c0d8850d030a057c42080df22b2142c0a3830f151222c407380eb11e60a8c2c78a90828f061402a815f108200742858977074625348ba89aa827f2abc4e582dd1571037e0c280ac80ab04540c280df027e01541a8801d22b2068c0ce850d2866487c8b68ba70ad2051c83788bf217e0e9a0a3cea7001601a496c8147074d067637086d50ade4f2c0df845b030246944cd4195833a008a06fd159032a1ca406f419da47a22520cac1ef038e06740ca813f00aa0d440c2850b034603f424d832505c607a471c927d0c56307c44b41ef833a015442b813e838f067409f805506a2061467e81c72156215a0e3c19519fa071c16a851883d309bc2a841c78a1201520cec16300a906560ca86eb00a906560ca870b027e0154198818522b2142c0ad816302a213b467e819d086627ec87884fa833b33f463b83dd20de174418e419580aa1b5c285805506a2456400e84bf032a10fc0ad8151033a163426281e8833b0cc467e89fb07ba31da0cac6310c5610cc2a585e10bce0f7415d8913112a0c3c28c81f8831f0e8c424413f831e0f7402a835122c2141409f818522b206542868aca832b142c8ac818500aa0cc41a882810a0a071c0c7819d03de1ee43d8850d032907be1b7879305e6293a0e3c9cf13aa27344e992c30f2504fe7e18163027d06868ac80de832b0d4456383310502448c2828ad4831f061402a833122b2023655789cb0a160d4c55c4055830a456402a8447011a02fe5578a3f0d0a0bb40d38aaa811b01540c291590a16111c55789cb1572068439391290f82201c2858ab908a214a202ac05505ca06140469159034602fc0e985050a1a1b7c5a291f9112a10dc1228dde80ab061404681a300aa02fe0bc8241238a1734192823480ab0614046844722b2142c0e985050a1a2d1402a88c906be301c2408fc280ab02342868b450a0a4d1436f86d3030a0c6c22391590a1617842f380bf00aa3e047248f7303de12643018195180d015600e830f00aa063c5888b3b19f9023643c81c70a0a4364286818522b2142c0ac8e9303a6023401e81fb04aa1a1411e8c39129a111c59588a714022ae211ec6ff0479095686c872912ee08f624e86bb0d820a541a48fc3156507ee046803d03a606c486c8f5303f61ca41f1897683f73d4c0fd8385062507ee22382cd119208f40fd8b27180e166c7e18b3f084216cc240423d967a37a40fdc2e523f222520e3c1b1030a4564285887900f20c6c22381c71ea601a431d887508d252441368290838f2abc4e58ab9154e1c9c22880990672110a0c2c18506b201041b39174830b0104080c101078905ce7658e530abe3ef20a3c50d073104ee1eb8fc2824724cc0b788e0821b042c086814681bb02fc3988665003a0f6205fc17d017e03744b040bf817e1cc434f849f0d4e15d400e865f11da149a06ec0bf01ba199c5a240dd8c3a02fc06e86cd09cd037605f84e5005d02fe398801d017e188c1ca85e116d902fe0be8c7e812315c423f8558804f315c5cd83cb004d018e37380630122241a031c1230d9a1122030c57100c22e943668449284900b609d83a880571b6c21f4027804e380c61e40298ae2189c224846d0b6d009e0148bd1004e00f40158485073100ae013803d0732009c250802d004e474c633851300c603745fd8cb9005602fc15e8c1681bb00b463383d517ee32d42e2846e80c72ed4633846f0fce209c6338637005a009c8e98bbf17722e3464e82bd172500b60228027987a1dc40168bb9004e0ed41e68c951986106415484f708be14bc09d402d87962e6a013c027198a0fec65140298052319c01385bb005a101c3b6402d805a155402583ff0aad00b6203876d0aa600b4256880f009e1d22016c40700f61db2014c029080e00b461e80630052012c25091db194e2ec41ea8172805b30f4031802d0052319c06e8ca108de1fac3bf804517e2326460640dd987a00a401881850a06476c03d8cb901ba2ed20c2c5170a261454288818517022dc422e8b8313ea177403f8add020228ea0c2c03126f1018e1ff8028805b12140148c6700c6101c0c2804501920ffc63e9339005a37643229292830b101c0b9849717de012c1ff8bf082e7320c02583ff1945018e031840702e5018e242804500f6018c24b8cb481bb0f04648406380f62fd2014c027198a009c0318c890052009c6338497008a2ff2014c0271786009c0318c89004e0f5466485730052319c2898397073630645fe84a1057a02fc65d40b9894e51ca031c027198a0f2c5e1402d88320f3c6f59338804f00b401340618c3a393a013c027030a31f465183cb176100b6016802717a20ff461e4027830a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab44e58aaf15722aec07182850037006c500406d804633dc03b80df0192028c020805522b2142c38087090e2201c431580dd00be141497d81d31192410403680e51ea602fc557884715710396991846724d903760b18076804733dc03b80df03460324051804100aa456428580e50c8203ac011801b061e4c9c07e80dd0dba1b440a680f10d0e0b549788cfd1492377421a88b881e3055454440dd80be3d4c559401b8d3e1a9c06e801a81d701543208041003a362c28285450a7a1744536847b01cf19ec22a402381be0324051804122b2039c21b8de300462aca073c0df12f90396020915919ee2d6403b80df0346028c07280e723f210da073c1631ee10396064804100aa0074073869f0d4e0392073c0f90082456467b8b5900ee01e40d180c901460154285830f01fa15ec04a818301ce0eec38087090e2201c43158cfd1bba26fc53f84952465039e0c1828b151223cc0f3803d04ea022430c8d4281cb2fe400d40778346015406f807701ca064c092887b1afe1ba406480a300824564285884100be02fc09f40e58dd22baa06fc1a30192028c0208055003a142c07380eb01be141437486db0d9e052c2cf93250fda210425c89730456039438880710c5633f452889b1149e28f45238a4d02ce3bea072c0c907d61eba06fc10b015903263728054814701543728042804f009c27540a1804e466a046c02702e9022636e86d1087d01de374817880db27c4231848e80af0c3418080ff189a1a242c6820c806f00e401b8ec4807300e401a8e4c8087015428686db0d9e015c044804300da01c4109406d8a1a010402a871100ee069c91e8a6d0c8601b46cb4077829603ac02a90c319ee1c4402a86cf0db6068c020801d041215b485580a100ee1eea021c089029603ac02a84b101ce015c374850d0db61b3c0d1801d06020c340728a6d0326010c25c897309e20834705857d0642182a044c05700aa1ba443c40578082133402b811480e311242be4057808213340e980550dd214340d191590a160c041868a6d146e33dc0908f5300ae0442037cb2b00bf0adc150829f1c55015e17280ff03ea237c28f4041858617ac285804108ce040202ac055011a015c02f805500de4d04109406f8192015c0af81610a1a01bc02a91590a1601c404b8ab313c62cdc58f80a3013202042288727011205f46e28dbb07920d82064c05702c2017c4c6407180ae057c0b0850500de142c03880df021a153407880c904620902078c0570296055c037805f01e20152086c15f1b2247ac73587af23d6173403640df8a1633dc0648c111081032655c8ab713962ab455a8451197901c606480570296055c037805f00aa037c03890ff14ed037e06480570296055c037805f00aa1aec33f864f01be03c6146856c81bf43fc95240c980ae052c0ab850d0a0a01bc02f805501920f5c23e8071a21215b202bc50d0a0a01bc02f80550a1601c402b86eb0da61b7c1af82ad0146037c1eb847b0902442400a8b130411037e90d8fc281472ce404b8ab313c62cdc0408e4480af015c02f894a80af028c0ad815102c601bc038805f00aa015c286917523b6353202bcded00ae123433c84770415028e02f83870a16015402f806f0a1a01c4156859104a60b340518f531082056431d8545195e0822051cab9154e272c5598abb033e137c2fa8286811343640d8808880e3017c02a82db0a1a01bc285807123b60e1a038c94b059a3ac404b8ab313c62cdc5f9843880df01c4037872b07f101be03880a1085a0614037850d0a0a017c285813713e20abc7d68f871d964cec49e8249214e074c7dd817306be1202050c5051cd627a4239408d80be0232038c05f00aa01c4046c041042501c603780550a1645d422f80a3115a30e2037d26100bf142c038835906a2017c037926d13e20232037c0df22e9017e06f807106a20d64050805f00aa45642858301034601bc21985050a1a1b8c2cb83dd174e1472037c0df00e20d64078835100de142c086808d81e201c41ac833100de017c8ac89431d96369c046410d929a08bc4f840f18dd601c206fc0710dd61cac038835106b201bc050805f05ca01548ac850b01be1c2438892f112720604286815b040e476c219845f24fa06bc83788a714420e4c7188b2a81bf01c41a8835900de017c172805522b2142c28485fd0bfe1414286937d20de2b4455888a707ba04ec5aa91db04190226078831280e301bc02f887880df058c037805f22b2142c286850502b201c403480890af60b9400e80ff119a124c01e8fc3088e219a044c18900be471a038c0710142017c17291590a16096c7a981bb0af6111c07f851e80e302840379159008e017c28581370a0a14340e9835f090233ec4fd817280df01bc02a8021168a17ac18d817d0bc2179c395801d0a161414369913100e20b1c29b8b1108be34a430440718c3a0f12037c72b00aa007403789191b1d01be0b1831280bf017c213805f00aa142c0b090d9036201bc04480f100e10226037805f02c20154285831300e3052c0ab801d0602039c075810b0b3e12e44b9807108c627c43258ff9011101be0a5815700aa00749a0839b041a14ec26283010216049c23b405f80be052402a830d00de36246828055041a02960be895a80df015402f8d890142341400e850b0602068c076810b10f601bc0868193254a) (ReplayFast.packedGroup 6 0x10fc18f8490813f1cdc208409185660b4a045cced290e446a042c5b7000e16c203ac03d011e022c2ae900280e3337c10440158e56001c0568115002a05f488c80310bfe00744d090ed23c248bc2c285f71dc2088408b81ab0346117c91a80751c1a3dec42f933f01723bfc038829a80eb16147708117034606aca28808511fa140c02881df00e902168a6817f25f250d200ac0070bfe0214473800d002a50d486b802e810b001c01885ff003a5144042827d005e06242b982e0810b001c056817d0bfe0b5c16c843f010a087c579825a810b161c08a4031810a17fc00e854f010a05f439885ff003a063c04285a90b46001c2ff801d157a0c8c41089ef044600c2042c5ff003a0212044c66300c5021e13b929c8053001c01440318e6216a42d182ff157a106c2ea8030810b0bbc5fc407598be0ee2015c6cf005501a623093e680bf001c10640578ae21cac17c881680ab078c67e405395d24ecc566404fa1ba00ba025c67d191d010e38f834c806735c4628862a8063027c11a402598f609aa003c5ab02fa169400e8043000e0e6c6a687af00be0094313803101124ce49bc403182fa16ac003839b00861ebc02a806924fa36946a6841d003a1694012804f006616bc08992b901de097403a88cd00a5001e021817d0b4a00740428007017e1eba003c0850c4e0454034805f243e013c01985ab0b5e169400e90d723b600240188431263a3c74261811521ae002490f805f00d200742d2817d0b5e16ac019804f0086491c042862723b600c4218931d174e2c3c25a8301001a239c005820703da17642608007044e12ac1ee82cd09c628a44f28b2505f62c62003c007090a3a9c18884ab07ba03045eb80bd17ba4c7a018c30121ae0034473800b0062021c048854d00ae1a2402584c881230aec0488242810f10fc361855a810b017c39582c680d3010c02780330b5e05f422f89f1127235341fb894321ae439c004825d18a2250202fc04302fa187c2fe8d4d07ee109486b40438086017c4b181150086017c4b193730066044c02785af0b5643cc0348301054a3ac45f983dd223605ac8b7405f8066010c08980ff0346057c08840438b5643cc03c804f006616bc0be85a5003a491c021808f26e6028c103830100ce45b490f90ed00be24841668f1d161e0a4c71993c709c610cc51889e5164a212c578405f82fa16ac879804301464dcc180806700be0cbc149405f80be1ba41ee404f8a0e00cc027817d0e6e16ac87980690c5e06f44b2852f0b4a044c09c801d029e058c0af81770816021c04283910af6160446580a9123e0332027c17d009e1ebc00e85a51a9a02fe0128a32809f05f40de80330b56435c1cd91db09561284004800b09fa31441f683e7009e0efc7d4404f9a260efc7638fab1b7a013c7d14033806602fc27e80c9006605f47e38d5d037a370c1ff90d7082a3eba064c0330b5605f48798707037a450a05fc03302fa476c3838d5d037a13fc8a140338b5605f401990f31a3e1c1c22f806f883228ca019c5ab02fa07b47e38dc31d9e35741ff80330736476c7d78e57090a012c2558fbf00de3f2205ccd3715be2f92012c3a5055210640048015020e117c27b852f0049028e08a85ab21e6015401740898a9a131a034c17d0e06187c2fe806880ef006c047406f857a306a036c50713e101a631790691179015602a85ab02fa01a496c839b1ac101a602a817d00d2183c03693c700de217a036c5af0b5650b44d0916900aa05f42d281131d5a133c510826304ba0fbc036914d03d501c66a9806f9a6628ca036d0ff114a4422034c0550b5605f42d2801d00d223f40368cdf28aa2c3c1f4839b0f5d01b6037806d003a01a447e80e901de015403884ad075d01c601d85af0b5650b44d091690b4a187c0388e9b00ed01c630f86270b5e16aca16817d0b4a0074044807118d208a448c8b1080e301c44a2408984ba097c038d2b9035622c2037c01d00d223f42d5805502fa1694038839b00dd01de634894480e3007466f9455161e180420c839b10bd01b62d785ab285a3dec00e806911fa16bc2d5942d13421694038806d021e2c3a036c5af0b5650b466f806c80e300740f5825f045a17fc2018b0f066901a62d785ab285a01440348f7b00db12b43a64069803a16bc2d5942d0026102402881dd03b200ec02a817d128a22844ee825d192e01a46a9862700da08fc196406f9ac63e642038b9680db4de405c8a3280d3138c26b82cd123a4de405c84a9168101560af934302be48d42d785ab285a0194034825f00aa01a403585ab02fa00745a485af285a16940b2872b0b8101562d5817d00d6187c1cd88bc80830c0c1044023803a23b200dc0550036199c07680a30341006e03b804100aa006c01191eb03a635fa011c07701be068c020805500d2008c5368d8b0d8204a436d81d3146e22c48fc827305a210fa011c0550c861ca433281a701b606e425f401b80ee010402a801d19ee01b400d8d8b0a8a14f42e8845514d9006e0118cf700ee037c06480a3008201548ac850b00e2017c7a98aad157202fc037801b01c501c6036807108d21cac03b80df034603240518055003a456409b86d1029a02242ff85fb04560044544913d032a22547bf8f5f1d8239246f18567017a0812038c02319ee01dc06f80c90146010402a91590a16058c02f8f53017e)) (q (ReplayFast.packedGroup 6 0x2ba44eb801b00322aec075809106620cec4fb8ac9294a12dc178808980320204044409181d62aec0748ae901762b8426b80b10e3633a40d3830b13ee04145608f7b0696199c0488ac905063b92058cae901762b8426b801b0032035c4eb92e310021d9c05840eb80362aec566810f15d22b344a69258817703ac57480bb0a0e2b6205dc0eb15d202eca0b80eb15d206ac8e680eb15d202ec55d8aed06fe0c1c52882fd0ca6142c242914d22ba1ba45c39435113902ee28589d7159a02ec57693e7034e10cc5608abb0032065c08782e706de1f04040913681772b3405d850b0032275c27f8ae70102047c6bd89228257194c34c40eb8a42253407540b18102050a045cd7b15990226290808b15b2140c573894d0d2e2b3405883311996499c04440b18a42253434b926b1599022e09b852101b2023c4a68697159a022c5768ce909be447c0b783608117069c18585411582045456492a502610226374834b1592047485286ef19d202e40ed8ac0809f140c250850d094a128c00e872b009e05f42f585e70bc20084369808f19c20e1c1878b110c3a17f475083f4809f141c395820f0a0e1cac02790f101b5013e28184a10a1a141c00e84330c3e013c2a782cd011604d40448a310652096c27181b50e0d0226058825b036a0222058c08f285e36e2045c61f0d8204ac35a404f8942005402780070a06022c395861f090e10cc28684a3008e04ec0d88135091604b404780b1112a440209dc007055600ba09ac72b0c3e121c00391610946129425083dd0a06143428383310dae1424095801518ee04d4027c0072556013a09ac047025a37f40b6412d89060df49b982c482571cac30f8487000e00740df854f061e1a1c241837d26e61eba02ac1ed00a904a600d80668193032405641278d2603ba092c4d925aa467c14b412188ce044a08bc45f01b5044e4fd8034821f0d0419f801881730cec05c410d8bd62c5a083c239063903fe2f386028157065c05540f18bae4c9a062c5cd0189020e0418653285d020e04089d9010626ba077c10d14a603c455285dd089603fc502808301de2a8c2838a95059a041c206834521b6050a078c10d14a603fc50289c9032e020c22680ef154603c48a98a5b24e21d543b382cd020e43ea086c0ef154651240784107859a03bc551850b140a03642838a9481e3041c54380f1154a1c940778aa30a1628140cc810f06e604343e0410f81de2a8c2858a0526662a1a086c9831391041e0788aa508a6272207fc0ef0a162a8a078c0ef154603c42858a0481e303c45298137150e27240778aa316ce03fc0838a8d0136141c27f8a95153e0e4c10e4107939203fc09b8b670bd603bc551845d013e48b452d8f190eaa1d9c0778aa30a0e326c53e8237091503fe2f589c901de2a8c21d81bd151903c654389c901de2a8c22680f1151a117401a40f1868603bc551882509fe2a7a077c01b140a14840788aa511ae03bc543933324b103be4e480ff01de294c0788aa50036281462784e881df03c4552801b140a2724077920881ff29f429080f11392006c502811d092a429419d82cc81e303c401d8a870e4e272400d8a05059a140c1a08a9f023e4292078c0f100762a1c2f589c90e56006c502810701fe29f424582cd068247ec219844505d22a3207fc01b140a1c9c07f89c8820f03c401d8521020e10d4172889525f243fca439109069e254a083c01b140a00ec54382cd02030d048c840ff866e047485240f98e560fcc31786630cd503c64e4845114a6006c502897100762a1a077c345059903b6a04824f013903ae233803481cf27c42fe89a1085d039625785f281c71b04588812c81ab006c1ad402d8832117c27b80d50a5e14b401640298c3e00a206fc46501b50376234832c81b727c401a40a5814a00ba069cec519f20f3476840cd8ea602446fb8ed48193001c10940c18b4e0e2205fc5ff0bfa4a6a05dc7210e3a2b3205cc11d254d024e2b88084806b3edc06080b91ca600d48f98f78806b4f1c69180351f7a1a9c2bc8fb7077e02142c18fa0808335340be8542806b00d47ca80bf1f6d00d605c81151f6e02e47298ecb1a460f547dc85730ad60af424b803501260efc49a931f1f420dc405d80bd0b063ed47b280852236458440f816b0d5201043368da8806b3edc05c8e531d960f547dc80350b0a081c064868b1c3e05f406682c1059e2c8a066c1e5111e0c3a064cfb70172394c765856b057a00d424b8b9d1f6a034c7b280bd102a4c3a05cc0b91f6e03067dc83d51a4502fe1e58d2281734d049e3405180a218e203bc23900ed020603f8081003102de2b7808481534f9c4f8406380c6197c08140a5802a487204ac45116f502267c28f8307f63e32023c5450a7a0212021c46d0109003e2578573105e003c00480430b064f3c98e80e70109010e2b98397105e003c0528089010a50b405485070ae620bc00580850a8a0fc400d8047001e474c233845f00be189c8708431065a08cc04a906f0a464f6c52983791362010c52740a9865613fc23340a58ae602a41cb40898a9e265a023c573072e188c04484af016e522405284672892011a05bc573105e003c05c89070c46002c8e987290d42116c24f854b08aa1b0435f80b70b0611845ad9358817315cc1cb8623105e003c2a3854d0206132c054c5070269011e0238f148147) (ReplayFast.packedGroup 6 0x2444578b4d05ce2ce2030c36d13e601845ba806916fe19c405a87bd0f821eac4038095011a02640318096812b2dec26c809a811b01a45bf80b50f7a1eac3e0806116ea0d744f9801b1472065c9248b4d01ee49cc04682810236047405c8b5e80d3006c51c8b39068201845ba89f300d22dec22b84d721ed01a600d8a3916720d0403089f327ce13fc062843300d21da403f88290161018600e80bf13e6006c51c819716fe1c8405a87c1100e01840d5809516f501865bf80b50f8201845bf8721100e2dec4f9801b1472065c04ac0950a5101868e680d716fe02d43e0876b003628e44f984ff00c22de2062c01b147227cc27f944516f102d6390801b14724d5c59c4095812a27ca059c01916720d144f9807d032e02cc5bd8451018a05bc08e80b516be1d5c2a08805293a2dfa062c9f30352429438f830916fd02ce59c83450e5e27cc03f84ff16f2047c90b89f3032e05043b4875701660164914805681631d5c78c809681372dec97389f281232dfc17a8b3880c727cc0b8809b00c62dbc5a68985059501de1a08b3880c7026404d809703ae2dba030c11f0279008600d8077004201840cd811280c30e5403185ef0a161cb4375808f22ba02c40628365065236e4a17885100c20242058c0630bde172c285808f0a0e486c1fa406380ee036c298842b00c602c206dca73001e02c603b86eb14e6486c8ae820d049610aa03bc0770a0e0434058921b0d1a5022041ce2b03fa396203bc0b108ce00d44fd807713f605f44fd8433010503661448d0081831ca41298744817f1ca4186832728ca006c1228cf30c82199406086051ae2453408a40bb84f62d6a05cc34f2301017e058862d003a117c05881450bf217ec5d08737239606ac01d8045022240fc02f81d0810718b4058862d0bd22e8c31685e90bc600bc05c8631011226842178082817300bc2c48d4e816317ac03b40838e6e036a03bc17d00ee179c39580350c6217f44f88507072e0f1203bc01b010600ec00e861d0c4601dc058845f0a0e03b2058c6230c3a17842f3872b01220ca436080e3036e19a407f4083803600863728021243617ac0478007061a33d444c80830499024668d8f8b07aa3e2203bc0770b6a0f0a045d16909f102268fa874f19be2a6c87f407b919200d2031c00700c501de2f385e11226152a028c051097d015e02b801b1405015e03b8a93138e065c02b80ef00f629ec0448aa11dda20043b388b514d5022602b809080f7022454c805701de19c403b8a9309aa271c0cb8a6b0ca6022c03d8a8506820bd48db408b80ae03bc03b8a9314d6194c0448a9909aa271c0cb8aa1092a422c0928a8505d612dc53a405794d6015c03b8a9301122a640588aa109a21504045405780ee2a4c0448a9901622a842688a7b14d6036402b8ce3150902c6058807b150a1f6478140b181122a6403b8a930162134c7bd40b180f62a140448a9900ee2a4c4e3830514d629d407b84d309fe2a7403f811f097a1e0a044c077152602c404484e101dd022604484ff153a01ec5428077152651944ef918d14d629d417382688163271c04481ab00fe13fc54e8137027251f43968077152602c4a32867b064e08ec7078a6b07be03645458d83273e0ad2058c089012313fc54e811f138e01fc03d8a8501de29ac39082f50f0502264e3819700ee2a4c5508a6b0112024407784951dda194c845880310022a1441987670e5e06a48b18a7b069612dc1bd8a7505ca440a048caa1011229ac442808b82022a12044caa100ee1374549407780ee199c2838aa1138e143428189fb14062a7408f808b01220cc41a590a5130629ac53d86ef0f6a076c04440918a1a141c55080770cce27ec5018503153a047c4fb808b9406271c00e8a850e4e25c48528a51066236c436089770a8610ac4c74089817229d203bc0ef0a0e2a84271849514d60224172807705d62a1453a81a5294612dc50189a500310226535850701de2a8427189fb092a006c5018697150a140c54e819127ea294203dc5072892006403d834514d501ee09b9449011e2a4c67180ef138e0d1c0d6873b09fe14c454e8433023e2b6c04c809b14b22a2c0fb85b909c2226403d8e1880ef0b9417a82e701de4aac53a40758cee193a02bd1af22763a0a028c28f017e174a027c04f000e0f0c0be804101fa06ac285900310c6098a027c04119ba001ca098051009e117a028c5eb003a015c1f9404f803601042f58263200601d491a825b19ba011c39580770ae2122c6888633178e12cc870927d00a20d2401d804e80ef011c021942d0d8249f45e340418112141c00d808f02fa01dc020800f00a61ebc0168d5d0c3e00742a781b11281022600d808f02fa010400780530c4e344422e81870f5d010600d808f000e02248ed8040811305f400e80f881032b4401a407780ee2102029c5710d4e1cac36780428033022456c80190866014c57493e715da02ec57084d50a16275c040808f1b85014e4d6801980a6006c00c405380a602ec044813713ae0204047872d09fe2b645708ae708d606ac2698e1903c209841c7405393ae065c0448ad901762b8457484d10a4a200c40088330ece014c0d48abb22c62b2425b834b06ee150433a82e502562bb2029c0bb15c22ba426881370116014a044c5071576024408a8ae90112143400c408985ca275c09b80888123))) (q (q (ReplayFast.packedGroup 6 0x34b41b88d2480c73f2479e8fc71e9e3f1412c8fbe80bb0f547e683711f81015e05391f480630274016d1d31466007c04782390052019c01b937326860214010802d1a56347420083fb006200d2016c02100222f740e287770fce00b46878fc8805b4c7425a8021002200b402b84c11d624f1c0e081c3279e028c7b140579f2e3f0c9aa402d87960f1c01a802d0e0d00a601491d300ab3b1467c83cb1d9d00a667c8ed107aa3b3a00fc02919f2007c76a92fb1d9e0f2c762401f80ce00a471594472686007c02a812f01a501567688cfd00ca015416082cf1d7e30a4767401f811e00840148ed300ce38aca238eb504724d0c02e806300d63b2402b91d3003d015e02b83fb1d89018e0478029268608e4a238eb500ce38ac02e80211da604bc762801f00c60fec7644063a67a13d42e781be803f3b141c0865119f2022475780211da6158c2e181b31c5608e47668637003e1e343b981cf106a3b2404384b3012d007e76287e9003e0fec25a8eff19fe0e94764405d8b22008476985c305ca072c90e8639286a08041328ebf05821e1c14487b70f461e843f4878b106a086c10c8ec90f2201740ea92f309de3b32014c067011e511c9b9934300c600a40978091011a339c71f80750105024644e8b8700eb015c03a408d80ca08e440c87770f3e023402b807527b60dc479d81f11a4901d62b9803d243a18e4a1a8e930bbe0e0c38580751c3d023667e805505820b3c06c4029a686023c11c806700c600a2044ce3f023212645c34029804200a46938d2b1a3a4f5c51983fb006300b469040299d6202140108bdd03fa00c4014877d22ca022468f8707005a28ca044c03707962d5c08c80e10c7202f47b1408599ce39341e58e5680c7004497d93c5279100c603188650c720f7200ec01d0061004e00e801281030074068407d803a244a03dc01d0c0900c648890d8802f00ac51a8031005624ec0078007005e079c05290dd0cfa005a025c731005633348b891cb009500ce004803280c72e1c30882bd1c7d00ce031850724ae006c9a1802b013e1cac0198ef280ef00ac978406d80562cc2034c02b1809018e015815c80af128485f40458b220b943498ccd01dd00fe316802b804200fc219802b01ce236401fc0210bd602b401a8623007d00ae0be802b004232a2015c17d007e178c2f48021005500fe0108212805702240178d8900420452006c02b007e487c072802b00c60c14006886911b50036006842927ce044c006c045001a1fb4031873101ca008463140458e6200ac03180e5060a239c2fe805e807f00fc00d859480570394034802b008a1cc401080630c5500ae34f802a808b01dc022846707ba03941728021061a0c2c03193f100ee10cc02b8305008a06ac399916d09da33f202bc05700da26d4530850b110e27fc3e08983066230fa03bc04527ce01ec4fd8e6680db2b3c534406980c6380c85a406381ca0c3418280210d5200442b9800f22ce474c1cd8063118e15fc2fc85ff00d200d41ee827e80d3041c0408c9704ba08949b7406381ca116c031800f00424fb2031c0e50ae60e6c90f800f061a00740c6836b1b3a00d4029c4330151013e0168ef2809b1a3c07740439de645c423c404199fa00e618b80ee805300e40e440258042098c020401580220452009c91108a900462b886a700a600740428b4725ca160c28380df08ce0092004c011000e00540be8009245a47d400991a50ae60eba009c007002200540be8009245a487400990dd0cfa013406e4009800e004400a872b001246942b980290c5d00260038011002a00742d4891705fe17fc8df8029006a00241ce85fd00d900a60038589075d0046008801523a64f1a008c0290042005400e872b0c5e17e42fd801107e60cc449c911921e20b9400393c723b6435c283806d001607344a180dd0076033a014c17d002a0074395862f127217e42fd80110d5e4fb40218573005d00460088092802b018c003861f003601a400a8029011e4d0c90e8e93246a013c1288b20805301a400d808f002a018c03b80290da2013a03bc01500c6013c2458069002a474c031801b0c3e001c1288279078604249a18b8a802b01a48e9802f00d2005400d8007031501a603180470c46001c034801500ee48740568013065901de007802f00d301a403b848b0c46018c02780070786003c30f850905aa097429587ae80ef003c3118d5d001e188c6b0800700c6013c1e1861f00ee1a1c2844077866a4552034c06300521b440278063000e15c400783da80c7188c30f801d0e56001c0c780310a9e4374007802e8033006403493f5003101860cb836f0f821d643b5807f130202ac057401993e6006c51c819716c6006459c834100ae0bcc1b787c10ed603145b18b7b0032015c4f98b3905e60b7200cc07700c6006c51c89f300c2006403e819716720d149f38433226e1f040468b6301220dba03bc06100322dec0468b630e4e006c51c834313e61e543e0880700c6007405f807716e9024603182e7034e2d32046c06100d3006c0598a3880c7018400c806316f601a492d8b6280d351fc5bf801b147227cc390812280c727cc2288b7f003628e459c8d6d16c60bd434b406180c24fd45b14061803a01840488063017e2dd2031c9f300c62dec39380690f82201c03bc4d725c501a600d8a3913e601dc3ca406380c2) (ReplayFast.packedGroup 5 0xa40078004805300cc01587ae804b16440178033000e00ac42f804b024d005e019800700563524358804c801b007c00d802b006629e400780770066006c015801f14f2003c00681f3006600ac00b8d0a801b00cc00d802b003e29e40078d69000e0114019802b0019007e00d803300560fda00dc01b003e00862fe806c803f007c007806f0035007e39583d30037439c00d803300560974064401b8036439c01d801f27ee3a84039806d005600cc12e8007004a116c06a88ab07861cac2e3401f89fe045a00bc539199d00467bf8db707fe3dda003c007041a00fc04e917b002100160028fca801b359c6bb8cd88007141c9fc800328fa042c0d5800d0046005c9fc801e801b141c9fc800328fa042c01081ab000200343d78017809e011c00b401f825200843d740179c76164c5d681928007007c00187370356142c00b93e6800706ac4d089ed22d251f42308ead0a16007c39980290a0e13fc00184710d622e3c0058431036a0fc46d480bb0ad9007e00f850727f1007e0d589a10186004c4f68ead0a161cb428384ff217a11c4005802d10be007c6eb86e925de03d2016c55b132a0fc2014c08b0b06162c359400d8006008c36b8029001a141c00d914d171500a6a0e831508b5008e0018029004206c401182531b0d00a6011800300260302011c003002625dc35d86bd0102008c283812080471ca4001801312ee1b0435d882127e21af404089f705ca253c00d8023229a183c8c494651715008e00d91db1d6200642238a2513c62c7c5318b1500b21c9419b80608007197c3328003004601ec029802880071b3c27381150cce006c8a6800d0d9e1ca421f867b0cf2112427386e50cce000c021401f80260b1200ec0510b2d004e009801f005609c4372801d0042033400f80210dca080c01592eb0cf24f3403882090ade01f42e58677132219f43998b8f104205ec589804908622784014c4610069007e37280210d62084c28c8038803b007400f82930c8e151c51b802100264bac05b802904220102014c013003a007c14985470042191c51b92eb016e06ac1098412803f031c0658021232a004a00ec02113da004e0158120802300ac0048b308007197c33286e9003a004c07887fb1de5000600d9447003e00048e9820d013a0c045cf4001a812019c047801f0472511c9a1833100f200840088207146607b42b2803700aa07143be91650eee1e2475893c708660aa40148f931e9639347cf8d5f1e6e3474612916b04ce000c099800080531c1c1e58d2b07f6348200fc02d28120084014802d0562007c033808f0472511c01e87ed0062015c92b84a100b6484c3bb806300ba)) (q (ReplayFast.packedGroup 3 0x16011947d002613fc29785070e5a142c00880150dda32cc8e681110d6e091c07e8005012e17d41b1801d06920b3458588e9144a278c5998b350e3a065c04c80f7023e0282008c02328fa13fc29785070866142c90f91cd022245b4458849301e600442a3828b13163f0c1a48a2513c62cd404b807f032e047c0134011a8fa14bc08880fb239a0eac7794005800a0062006c005020500260028460800f0484002c009000a001c010805e800f00ac019801b0f5d001600d8005006600ac00840058036003400281ff004a00142c88069000e003400281ff01de1a4c00d80050b2200340ff850f002d001600f801b0056) (q (ReplayFast.packedGroup 2 0x24350800d18990026a3e80050a5e1b5c8b691cd0e5a146c04e4001a8fa0da400280130012045400087ae801351f4297800f239a044407d809d083e2d72002c00528fa13fc2978009239a32aa002c0051c0651f42978005239a487c8b680130e5a1bb486c947d0a5e141c0048397073214ec00584f91b55) (ReplayFast.packedGroup 0 0x38003000a0004284947d0a5e04548e6811101fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29862 : (runProg 6 (evenMask 217) (s29862,get4 s29862 0) p29862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h110 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29862 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7613 u108 108),(R u1 Z5 1)⟩,⟨(R Z992 u24 24),Z5062,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u38 Z1936 38),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2846 127),Z7001,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4124,(R Z7761 u108 108),(R u38 Z263 38)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2134,Z6547,Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4343,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),Z5490,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u110 Z2378 110),(R (R Z6755 u68 68) u82 82),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3249 127),(R Z7249 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4658,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R (R Z7511 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7650,(R u65 Z31 65)⟩,⟨Z1052,(R Z5103 u90 90),Z1052,Z1052⟩,⟨Z2010,(R (R Z6294 u24 24) u88 88),Z2010,Z2010⟩,⟨Z2896,(R Z7028 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),Z4170,Z7807,(R u79 Z341 79)⟩,⟨Z1294,Z5307,Z1294,Z1294⟩,⟨(R u110 Z2167 110),Z6607,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3106,Z7162,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z633 15),(R Z4410 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1481,(R Z5536 u90 90),Z1481,Z1481⟩,⟨Z2454,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R Z7280 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4714,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1770 36),(R Z5982 u68 68),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,(R Z6914 u82 82),Z2669,Z2669⟩,⟨Z3557,(R (R Z7532 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,Z7696,(R (R Z87 u68 68) u82 82)⟩,⟨Z1084,Z5195,Z1084,Z1084⟩,⟨(R u36 Z2037 36),(R (R Z6366 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z7066,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4232,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5349,Z1341,Z1341⟩,⟨Z2229,(R Z6678 u108 108),Z2229,Z2229⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4482,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1512,(R Z5581 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6828 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R (R Z7319 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z885,(R Z4778 u72 72),Z885,Z885⟩,⟨(R u36 Z1828 36),(R Z6022 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R Z7554 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4006 u72 72),(R Z7736 u108 108),(R u1 Z201 1)⟩,⟨(R Z1127 u82 82),(R Z5224 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z6394 u24 24) u88 88),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2994,Z7097,Z2994,Z2994⟩⟩,⟨⟨(R Z483 u12 12),Z4288,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,Z5405,Z1392,Z1392⟩,⟨(R u36 Z2256 36),(R (R Z6731 u68 68) u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3218 126),(R Z7220 u82 82),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u110 Z716 110),Z4534,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5732,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6853 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R (R Z7490 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z961,(R (R Z4818 u72 72) u90 90),Z961,Z961⟩,⟨(R u38 Z1879 38),Z6094,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2781 126),Z6981,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3684,Z7588,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7620,(R u65 Z19 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5074 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6191 u82 82),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u127 Z2852 127),Z7008,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,Z7775,(R Z294 u72 72)⟩,⟨Z1259,Z5288,Z1259,Z1259⟩,⟨Z2139,Z6563,Z2139,Z2139⟩,⟨Z3068,(R Z7140 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4354,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1438,(R Z5510 u90 90),Z1438,Z1438⟩,⟨(R u110 Z2387 110),(R (R Z6761 u68 68) u82 82),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3253 127),(R Z7255 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5955 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6901 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7661,(R u1 Z36 1)⟩,⟨Z1059,(R Z5111 u90 90),Z1059,Z1059⟩,⟨Z2024,Z6344,Z2024,Z2024⟩,⟨Z2906,Z7036,Z2906,Z2906⟩⟩,⟨⟨(R Z349 u72 72),Z4178,Z7821,(R Z349 u72 72)⟩,⟨Z1298,Z5320,Z1298,Z1298⟩,⟨Z2172,Z6630,Z2172,Z2172⟩,⟨Z3115,Z7171,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4424,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R Z5540 u90 90),Z1495,Z1495⟩,⟨(R Z2478 u46 46),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7286 u82 82) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4752 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),(R Z5992 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,Z6921,Z2684,Z2684⟩,⟨Z3572,(R (R Z7537 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u72 72),Z7702,(R u65 Z126 65)⟩,⟨Z1094,Z5201,Z1094,Z1094⟩,⟨(R u38 (R u36 Z2041 36) 38),(R (R Z6372 u24 24) u88 88),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u113 Z2955 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z5360,Z1364,Z1364⟩,⟨(R Z2237 u108 108),Z6703,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z4492,Z703,Z703⟩,⟨Z1529,Z5604,Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R (R Z7400 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z889,(R Z4782 u72 72),Z889,Z889⟩,⟨(R u36 Z1832 36),(R Z6028 u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2731 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3654,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4022 u72 72),Z7741,(R u65 Z226 65)⟩,⟨Z1142,(R Z5231 u90 90),Z1142,Z1142⟩,⟨Z2083,(R (R Z6400 u24 24) u88 88),Z2083,Z2083⟩,⟨Z3005,Z7101,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z489 76),Z4296,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1396,Z5412,Z1396,Z1396⟩,⟨(R Z2317 u46 46),(R Z6735 u68 68),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u126 (R u110 Z3222 110) 126),(R Z7225 u82 82),(R u126 (R u110 Z3222 110) 126),(R u126 (R u110 Z3222 110) 126)⟩⟩,⟨⟨(R u15 Z727 15),Z4542,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5743,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6860 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z967,(R (R Z4824 u72 72) u90 90),Z967,Z967⟩,⟨Z1913,(R (R Z6114 u24 24) u88 88),Z1913,Z1913⟩,⟨Z2792,Z6986,Z2792,Z2792⟩,⟨Z3704,Z7596,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7632,(R u65 Z23 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5080,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1998,(R (R Z6215 u82 82) u108 108),Z1998,Z1998⟩,⟨Z2880,Z7014,Z2880,Z2880⟩⟩,⟨⟨(R Z298 u102 102),Z4142,(R Z7788 u108 108),(R Z298 u102 102)⟩,⟨(R Z1283 u90 90),Z5294,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2146,Z6579,Z2146,Z2146⟩,⟨Z3087,Z7146,Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4364,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1447,(R Z5519 u90 90),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6768 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7262 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4688,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R (R Z5962 u68 68) u82 82),Z1712,Z1712⟩,⟨Z2647,(R Z6905 u82 82),Z2647,Z2647⟩,⟨Z3527,(R (R Z7522 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7679 u108 108),(R u1 Z40 1)⟩,⟨Z1071,Z5134,Z1071,Z1071⟩,⟨Z2029,(R (R Z6354 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2910 u88 88),(R Z7043 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z375,Z4194,(R Z7847 u108 108),Z375⟩,⟨Z1302,(R Z5332 u90 90),Z1302,Z1302⟩,⟨Z2182,Z6647,Z2182,Z2182⟩,⟨(R Z3121 u108 108),(R Z7177 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R Z5564 u90 90),Z1500,Z1500⟩,⟨(R Z2505 u108 108),(R Z6809 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3295 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4768 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1820 36),(R Z5999 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2694 u100 100),Z6939,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3589,(R (R Z7543 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u72 72),Z7720,(R u65 Z130 65)⟩,⟨Z1110,Z5205,Z1110,Z1110⟩,⟨(R u38 Z2045 38),(R (R Z6378 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,(R (R Z7087 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4260 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5393,Z1371,Z1371⟩,⟨Z2243,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2243,Z2243⟩,⟨(R u126 Z3210 126),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u110 Z707 110),Z4502,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u126 Z1536 126),Z5640,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2536 113),(R Z6840 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R (R Z7408 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z925,(R Z4792 u72 72),Z925,Z925⟩,⟨(R u36 Z1836 36),(R (R Z6047 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2739 113),Z6965,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7567,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4032 u72 72),Z7747,(R u65 Z237 65)⟩,⟨Z1168,Z5240,Z1168,Z1168⟩,⟨Z2107,Z6444,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z7106,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4306,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1403,(R Z5427 u90 90),Z1403,Z1403⟩,⟨(R u110 Z2327 110),(R Z6745 u68 68),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3233 63),(R Z7236 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4624,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z5823,Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R Z6866 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R (R Z7501 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z973,(R Z4879 u72 72),Z973,Z973⟩,⟨(R Z1922 u102 102),Z6139,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6992,Z2806,Z2806⟩,⟨Z3718,Z7602,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7642,(R u65 Z27 65)⟩,⟨Z1045,Z5084,Z1045,Z1045⟩,⟨Z2004,(R Z6227 u82 82),Z2004,Z2004⟩,⟨(R Z2885 u24 24),(R Z7022 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,Z7795,(R u15 Z308 15)⟩,⟨Z1289,Z5300,Z1289,Z1289⟩,⟨Z2156,Z6590,Z2156,Z2156⟩,⟨Z3094,(R Z7153 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4396 u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1470,(R Z5528 u90 90),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4700,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5974 u24 24) u68 68) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u36 Z2664 36),(R Z6909 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3540,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7689,(R u1 Z45 1)⟩,⟨Z1076,Z5175,Z1076,Z1076⟩,⟨(R u38 Z2033 38),(R (R Z6360 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2921 49),(R Z7050 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z379 u24 24),Z4202,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1306,(R Z5336 u90 90),Z1306,Z1306⟩,⟨Z2193,Z6663,Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R Z7190 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4462,Z688,Z688⟩,⟨Z1505,(R Z5569 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R Z6817 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4772 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),(R (R Z6011 u68 68) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2698 u100 100),(R (R Z6948 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3614,(R (R Z7549 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3998 u72 72),Z7731,(R u36 Z160 36)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5219,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2049 36),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2989,(R (R Z7092 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z478,Z4272,Z478,Z478⟩,⟨Z1382,Z5400,Z1382,Z1382⟩,⟨Z2248,(R (R Z6726 u68 68) u108 108),Z2248,Z2248⟩,⟨(R u126 Z3214 126),(R Z7216 u82 82),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u110 Z712 110),Z4524,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u126 Z1546 126),Z5656,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2540 113),(R Z6846 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7442,Z3397,Z3397⟩⟩,⟨⟨Z949,(R Z4797 u72 72),Z949,Z949⟩,⟨(R u36 Z1840 36),Z6079,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2750,Z6973,Z2750,Z2750⟩,⟨Z3675,Z7577,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,(R Z4040 u72 72),(R Z7754 u108 108),Z247⟩,⟨(R Z1177 u88 88),Z5251,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,(R Z6516 u108 108),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7122,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4322,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5457,Z1412,Z1412⟩,⟨Z2340,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z7245 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z5844,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2575 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R (R Z7505 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z984,(R Z4894 u72 72),Z984,Z984⟩,⟨(R u38 Z1928 38),(R Z6152 u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2834 127),(R Z6996 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3738,(R Z7607 u108 108),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,Z7615,(R u1 Z9 1)⟩,⟨(R Z995 u24 24),Z5070,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1937 38),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2847 127),(R Z7004 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4126,(R Z7762 u108 108),(R u38 Z267 38)⟩,⟨Z1236,Z5264,Z1236,Z1236⟩,⟨Z2135,(R Z6551 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7132 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4344,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1429,Z5491,Z1429,Z1429⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z6756 u68 68) u82 82),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨(R u127 Z3250 127),(R Z7250 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4660,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5854,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6896 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R (R Z7512 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7651,(R u65 Z32 65)⟩,⟨Z1053,(R Z5104 u90 90),Z1053,Z1053⟩,⟨Z2013,(R (R Z6295 u24 24) u88 88),Z2013,Z2013⟩,⟨Z2897,(R Z7029 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R Z7810 u108 108),(R u79 Z343 79)⟩,⟨Z1295,Z5308,Z1295,Z1295⟩,⟨(R u110 Z2168 110),(R Z6611 u108 108),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3108,(R Z7164 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),(R Z4414 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R Z5537 u90 90),Z1482,Z1482⟩,⟨(R Z2475 u46 46),(R (R (R Z6799 u24 24) u68 68) u88 88),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3272 63),(R Z7281 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z5988 u68 68),Z1808,Z1808⟩,⟨Z2678,(R Z6915 u82 82),Z2678,Z2678⟩,⟨Z3560,(R (R Z7533 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7697,Z88⟩,⟨Z1085,Z5196,Z1085,Z1085⟩,⟨Z2038,(R (R Z6367 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5350,Z1343,Z1343⟩,⟨Z2230,(R Z6679 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4486,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1514,(R Z5582 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2529 113),(R Z6829 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7350,Z3323,Z3323⟩⟩,⟨⟨Z886,(R Z4779 u72 72),Z886,Z886⟩,⟨(R u36 Z1829 36),(R Z6023 u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R (R Z7556 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4008 u72 72),Z7738,(R u1 Z213 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5228 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z6396 u24 24) u88 88),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u126 Z2997 126),Z7098,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z484,Z4290,Z484,Z484⟩,⟨Z1393,Z5406,Z1393,Z1393⟩,⟨(R u36 Z2259 36),(R Z6732 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 (R u110 Z3219 110) 126),(R Z7221 u82 82),(R u126 (R u110 Z3219 110) 126),(R u126 (R u110 Z3219 110) 126)⟩⟩,⟨⟨(R u110 Z717 110),Z4536,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6854 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z7491 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z964,(R (R Z4819 u72 72) u90 90),Z964,Z964⟩,⟨(R u38 Z1880 38),(R Z6103 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2783,Z6982,Z2783,Z2783⟩,⟨Z3686,Z7591,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7622,(R u65 Z20 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5075,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6198 u82 82),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2855,Z7009,Z2855,Z2855⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4134 u90 90),(R Z7777 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1260,Z5289,Z1260,Z1260⟩,⟨Z2140,Z6566,Z2140,Z2140⟩,⟨Z3071,Z7142,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z594 76),Z4356,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),(R Z5514 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z6762 u68 68) u82 82),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨(R u127 Z3254 127),(R Z7256 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4678,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5956 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6902 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R Z7519 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,Z7665,(R u1 Z37 1)⟩,⟨Z1064,(R Z5112 u90 90),Z1064,Z1064⟩,⟨Z2025,(R (R Z6350 u24 24) u88 88),Z2025,Z2025⟩,⟨(R Z2907 u88 88),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z357,Z4180,(R Z7826 u108 108),Z357⟩,⟨Z1299,(R Z5327 u90 90),Z1299,Z1299⟩,⟨(R u110 Z2179 110),Z6631,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z3118 u108 108),Z7172,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4426,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z5559 u90 90),Z1496,Z1496⟩,⟨Z2479,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2479,Z2479⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7291 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4754 u72 72) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),(R Z5994 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2686,Z6931,Z2686,Z2686⟩,⟨Z3575,(R (R Z7538 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3980 u72 72),Z7706,(R u65 Z127 65)⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨(R u38 (R u36 Z2042 36) 38),(R (R Z6374 u24 24) u88 88),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u113 Z2956 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,Z5366,Z1366,Z1366⟩,⟨(R Z2238 u108 108),Z6712,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4494,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u126 Z1530 126),Z5606,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2533 113),(R Z6836 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R (R Z7401 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z917,(R (R Z4785 u72 72) u90 90),Z917,Z917⟩,⟨(R u36 Z1833 36),Z6031,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2732 113),Z6959,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3656,(R (R Z7564 u24 24) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4024 u72 72),Z7742,(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z5232 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z6410,Z2084,Z2084⟩,⟨(R u126 Z3008 126),(R Z7102 u108 108),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u76 Z496 76),Z4298,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1398,Z5413,Z1398,Z1398⟩,⟨(R Z2318 u46 46),(R Z6736 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u110 Z3223 110) 126),(R Z7226 u82 82),(R u126 (R u110 Z3223 110) 126),(R u126 (R u110 Z3223 110) 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4544,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5747,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6861 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7498 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z969,(R Z4827 u72 72),Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z6115 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u126 Z2794 126),(R Z6987 u108 108),(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3706,Z7597,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7636,(R u65 Z24 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5081,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1999,(R (R Z6216 u82 82) u108 108),Z1999,Z1999⟩,⟨(R Z2882 u24 24),Z7015,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4144,(R Z7789 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),Z5295,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2150,(R Z6582 u108 108),Z2150,Z2150⟩,⟨Z3091,(R Z7147 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4374 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1452,(R Z5521 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6778 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7263 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4694,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z5963 u68 68) u82 82),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u36 Z2655 36),(R Z6906 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3531,(R (R Z7523 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7680 u108 108),(R u1 Z41 1)⟩,⟨Z1072,Z5135,Z1072,Z1072⟩,⟨Z2030,(R (R Z6355 u24 24) u88 88),Z2030,Z2030⟩,⟨(R Z2911 u88 88),(R Z7044 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4197 u90 90),(R Z7848 u108 108),(R Z376 u24 24)⟩,⟨Z1303,(R Z5333 u90 90),Z1303,Z1303⟩,⟨(R Z2186 u108 108),Z6650,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7186 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z5566 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z6810 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R Z6002 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2695,Z6945,Z2695,Z2695⟩,⟨Z3591,(R (R Z7544 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3990 u72 72),(R Z7724 u108 108),(R Z139 u68 68)⟩,⟨Z1111,Z5206,Z1111,Z1111⟩,⟨(R u38 Z2046 38),(R (R Z6379 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2981,(R (R Z7088 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),Z4262,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z5397,Z1375,Z1375⟩,⟨(R u36 Z2244 36),(R Z6721 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 (R u110 Z3211 110) 126),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u126 (R u110 Z3211 110) 126),(R u126 (R u110 Z3211 110) 126)⟩⟩,⟨⟨Z708,Z4506,Z708,Z708⟩,⟨Z1540,Z5641,Z1540,Z1540⟩,⟨(R u113 Z2537 113),(R Z6841 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7409 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z926,(R Z4794 u72 72),Z926,Z926⟩,⟨(R u36 Z1837 36),(R (R Z6048 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2743 113),Z6968,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,Z7568,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4034 u72 72),(R Z7749 u108 108),(R u65 Z238 65)⟩,⟨Z1171,Z5243,Z1171,Z1171⟩,⟨Z2108,Z6466,Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z7116,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4314 u90 90),Z512,Z512⟩,⟨Z1405,(R Z5429 u90 90),Z1405,Z1405⟩,⟨(R u110 Z2328 110),(R Z6746 u68 68),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3234 63),(R Z7237 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4628,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z5839,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6871 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R (R Z7502 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z974,(R Z4886 u72 72),Z974,Z974⟩,⟨Z1923,Z6143,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6993,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,Z7643,(R u65 Z28 65)⟩,⟨Z1046,Z5085,Z1046,Z1046⟩,⟨Z2006,(R Z6228 u82 82),Z2006,Z2006⟩,⟨Z2886,Z7024,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z4160,Z7797,(R u15 Z309 15)⟩,⟨Z1290,Z5301,Z1290,Z1290⟩,⟨(R Z2157 u46 46),Z6596,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3096,Z7156,Z3096,Z3096⟩⟩,⟨⟨Z618,(R Z4400 u90 90),Z618,Z618⟩,⟨Z1471,(R Z5529 u90 90),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7270 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5975 u24 24) u68 68) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,(R Z6910 u82 82),Z2665,Z2665⟩,⟨Z3542,(R (R Z7528 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7691,(R u65 Z66 65)⟩,⟨Z1081,Z5178,Z1081,Z1081⟩,⟨(R u38 Z2034 38),(R (R Z6362 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2932 49),(R Z7051 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨Z1307,(R Z5337 u90 90),Z1307,Z1307⟩,⟨Z2210,Z6667,Z2210,Z2210⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7191 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨Z1506,(R Z5573 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R Z6819 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4773 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1825 36),(R (R Z6012 u68 68) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2699 u100 100),(R (R Z6949 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3615,(R (R Z7550 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4000 u72 72),Z7732,(R Z162 u12 12)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5220,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2050,(R (R Z6390 u24 24) u88 88),Z2050,Z2050⟩,⟨(R Z2990 u62 62),(R (R Z7094 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z480 u12 12),Z4282,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,Z5401,Z1388,Z1388⟩,⟨(R u36 Z2250 36),(R Z6728 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 (R u110 Z3215 110) 126),(R Z7217 u82 82),(R u126 (R u110 Z3215 110) 126),(R u126 (R u110 Z3215 110) 126)⟩⟩,⟨⟨(R u110 Z713 110),Z4526,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1547 u90 90),Z5659,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2541,(R Z6847 u68 68),Z2541,Z2541⟩,⟨Z3399,Z7476,Z3399,Z3399⟩⟩,⟨⟨Z950,(R Z4806 u72 72),Z950,Z950⟩,⟨(R u36 Z1844 36),(R Z6083 u108 108),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2753,Z6974,Z2753,Z2753⟩,⟨Z3680,(R Z7583 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4042 u72 72),Z7757,(R u38 Z256 38)⟩,⟨(R Z1179 u88 88),Z5255,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2130,Z6536,Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z7123 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4326,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1425,Z5481,Z1425,Z1425⟩,⟨Z2347,(R (R Z6751 u68 68) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z7246 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4650,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,Z5847,Z1655,Z1655⟩,⟨(R u49 Z2597 49),(R Z6881 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z985,(R Z4898 u72 72),Z985,Z985⟩,⟨(R u38 Z1930 38),Z6159,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),Z6998,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,Z7609,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,Z7617,(R u1 Z12 1)⟩,⟨(R Z996 u24 24),Z5071,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u38 Z1940 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),Z7006,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z281,Z4128,Z7768,Z281⟩,⟨Z1238,Z5265,Z1238,Z1238⟩,⟨Z2136,(R Z6552 u108 108),Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z7136,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),Z5492,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z6757 u68 68) u82 82),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨(R u127 Z3251 127),(R Z7251 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4664,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5858,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6898,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R (R Z7514 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7652,(R u65 Z34 65)⟩,⟨Z1057,(R Z5108 u90 90),Z1057,Z1057⟩,⟨Z2015,(R (R Z6296 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2899,(R Z7030 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z344 79),Z4174,(R Z7811 u108 108),(R u79 Z344 79)⟩,⟨Z1296,Z5310,Z1296,Z1296⟩,⟨(R u110 Z2169 110),(R Z6612 u108 108),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3110,(R Z7165 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),(R Z4416 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5538 u90 90),Z1491,Z1491⟩,⟨(R Z2476 u46 46),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3273 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4722,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),(R Z5990 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,(R Z6916 u82 82),Z2680,Z2680⟩,⟨Z3563,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7698,(R u1 Z91 1)⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨Z2039,(R (R Z6370 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z7080,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4240,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z5352,Z1355,Z1355⟩,⟨Z2235,(R Z6683 u108 108),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4488,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1517,(R Z5584 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2530 113),(R Z6830 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7397,Z3324,Z3324⟩⟩,⟨⟨Z887,(R Z4780 u72 72),Z887,Z887⟩,⟨(R u36 Z1830 36),(R Z6024 u68 68),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2719 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4018 u72 72),Z7739,(R u65 Z221 65)⟩,⟨Z1129,(R Z5229 u90 90),Z1129,Z1129⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z6398 u24 24) u88 88),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u126 Z3002 126),Z7099,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z485 u12 12),Z4292,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨Z2295,(R Z6733 u68 68),Z2295,Z2295⟩,⟨(R u126 (R u110 Z3220 110) 126),(R (R Z7222 u82 82) u108 108),(R u126 (R u110 Z3220 110) 126),(R u126 (R u110 Z3220 110) 126)⟩⟩,⟨⟨Z718,Z4538,Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5736,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6855 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R (R Z7494 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z965,(R (R Z4822 u72 72) u90 90),Z965,Z965⟩,⟨Z1897,(R Z6104 u82 82),Z1897,Z1897⟩,⟨(R u126 Z2788 126),Z6983,(R u126 Z2788 126),(R u126 Z2788 126)⟩,⟨Z3688,(R Z7592 u108 108),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7626 u108 108),(R u65 Z21 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5076,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6203 u82 82),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2859,Z7010,Z2859,Z2859⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4136 u90 90),Z7779,(R (R Z296 u72 72) u102 102)⟩,⟨Z1274,Z5290,Z1274,Z1274⟩,⟨Z2144,Z6574,Z2144,Z2144⟩,⟨Z3085,Z7143,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z603 76),Z4358,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1440 76),(R Z5515 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z6763 u68 68) u82 82),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨(R u127 Z3255 127),(R Z7257 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5959 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R (R Z7520 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,Z7672,(R u1 Z38 1)⟩,⟨Z1065,(R Z5113 u90 90),Z1065,Z1065⟩,⟨Z2027,(R (R Z6351 u24 24) u88 88),Z2027,Z2027⟩,⟨(R Z2908 u88 88),(R Z7040 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z366,Z4184,(R Z7834 u108 108),Z366⟩,⟨Z1300,(R Z5328 u90 90),Z1300,Z1300⟩,⟨(R u110 Z2180 110),(R Z6634 u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3119,(R Z7173 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),Z4428,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z5562 u90 90),Z1497,Z1497⟩,⟨(R u110 Z2494 110),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7292 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4761 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5995 u68 68),Z1817,Z1817⟩,⟨Z2688,(R (R Z6932 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3577,(R (R Z7539 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u72 72),Z7715,(R u65 Z128 65)⟩,⟨Z1096,Z5203,Z1096,Z1096⟩,⟨(R u38 (R u36 Z2043 36) 38),(R (R Z6375 u24 24) u88 88),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u113 Z2958 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,Z5370,Z1367,Z1367⟩,⟨(R Z2240 u108 108),(R Z6713 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3208 126),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨Z1534,Z5635,Z1534,Z1534⟩,⟨(R u113 Z2534 113),(R Z6838 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3335,(R (R Z7404 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z922,(R Z4787 u72 72),Z922,Z922⟩,⟨(R u36 Z1834 36),(R Z6035 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),Z6960,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3660,(R (R Z7565 u24 24) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4028 u72 72),(R Z7743 u108 108),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5233 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z6414,Z2089,Z2089⟩,⟨(R Z3015 u90 90),Z7104,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z498 76),Z4300,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1399,Z5415,Z1399,Z1399⟩,⟨(R Z2319 u46 46),(R Z6737 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3225 126),(R Z7227 u82 82),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u15 Z731 15),Z4546,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6862 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R (R Z7499 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z970,(R Z4836 u72 72),Z970,Z970⟩,⟨(R Z1919 u102 102),(R (R Z6116 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2797 126),Z6990,(R u126 Z2797 126),(R u126 Z2797 126)⟩,⟨Z3708,Z7599,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7638 u108 108),(R u65 Z25 65)⟩,⟨Z1023,Z5082,Z1023,Z1023⟩,⟨Z2001,(R Z6222 u82 82),Z2001,Z2001⟩,⟨(R Z2883 u24 24),Z7016,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z300,Z4146,(R Z7790 u108 108),Z300⟩,⟨(R Z1286 u90 90),Z5296,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2151,(R Z6583 u108 108),Z2151,Z2151⟩,⟨Z3092,Z7150,Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4378 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1464,(R Z5525 u90 90),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6792 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7264 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨Z1758,(R (R Z5964 u68 68) u82 82),Z1758,Z1758⟩,⟨(R u36 Z2657 36),(R Z6907 u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3536,(R (R Z7524 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7687,(R u1 Z43 1)⟩,⟨Z1074,Z5144,Z1074,Z1074⟩,⟨(R u38 (R u36 Z2031 36) 38),(R (R Z6358 u24 24) u88 88),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2912,(R Z7045 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z377 u24 24),(R Z4198 u90 90),Z7852,(R Z377 u24 24)⟩,⟨Z1304,(R Z5334 u90 90),Z1304,Z1304⟩,⟨Z2189,(R Z6655 u108 108),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z669,Z4454,Z669,Z669⟩,⟨Z1502,(R Z5567 u90 90),Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R Z6812 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4770 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),(R Z6007 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2696 u100 100),(R (R Z6946 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3595,(R (R Z7546 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z3994 u72 72) u90 90),(R Z7725 u108 108),(R u36 Z148 36)⟩,⟨Z1112,(R Z5208 u90 90),Z1112,Z1112⟩,⟨(R u36 Z2047 36),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2987 u62 62),(R (R Z7089 u24 24) u88 88),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z455,Z4266,Z455,Z455⟩,⟨Z1376,Z5398,Z1376,Z1376⟩,⟨Z2245,(R Z6722 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3212 126),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z709,Z4508,Z709,Z709⟩,⟨(R u126 Z1541 126),Z5648,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2538 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7411,Z3393,Z3393⟩⟩,⟨⟨Z941,(R Z4795 u72 72),Z941,Z941⟩,⟨(R u36 Z1838 36),Z6070,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2744 113),Z6970,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3671,Z7570,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4036 u72 72),Z7751,(R u65 Z239 65)⟩,⟨Z1174,Z5244,Z1174,Z1174⟩,⟨Z2110,Z6490,Z2110,Z2110⟩,⟨(R u63 Z3037 63),Z7118,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4318,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1407,Z5436,Z1407,Z1407⟩,⟨(R u110 Z2329 110),(R Z6747 u68 68),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3235 63),(R Z7241 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z5840,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R (R Z7503 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z978,(R Z4889 u72 72),Z978,Z978⟩,⟨(R u38 Z1925 38),Z6147,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2815 63),Z6994,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,Z7605,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,Z7644,(R u65 Z29 65)⟩,⟨Z1048,Z5086,Z1048,Z1048⟩,⟨Z2007,(R (R Z6238 u24 24) u88 88),Z2007,Z2007⟩,⟨Z2888,Z7025,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),Z4164,Z7801,(R u15 Z320 15)⟩,⟨Z1292,Z5304,Z1292,Z1292⟩,⟨(R Z2158 u46 46),Z6598,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3099,Z7157,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R Z4406 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z5530 u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7273 u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4710,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),(R Z5978 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u36 Z2666 36),(R Z6911 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3543,(R (R Z7529 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7692 u108 108),(R u65 Z68 65)⟩,⟨Z1082,Z5193,Z1082,Z1082⟩,⟨(R u36 Z2035 36),(R (R Z6363 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R Z7052 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4210,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R Z5338 u90 90),Z1308,Z1308⟩,⟨Z2212,Z6668,Z2212,Z2212⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7195 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4470,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1508,(R Z5577 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z6820 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z875,(R Z4776 u72 72),Z875,Z875⟩,⟨(R u36 Z1826 36),(R Z6018 u68 68),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2700,(R (R Z6950 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3616,(R (R Z7551 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,(R Z4002 u72 72),Z7733,Z194⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5222 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2064,(R (R Z6391 u24 24) u88 88),Z2064,Z2064⟩,⟨(R Z2991 u62 62),Z7095,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z481 u12 12),Z4284,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,Z5403,Z1389,Z1389⟩,⟨(R u36 Z2253 36),(R Z6729 u68 68),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 Z3216 126),(R Z7218 u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z714,Z4528,Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5660,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6849 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7488,Z3412,Z3412⟩⟩,⟨⟨Z951,(R (R Z4813 u72 72) u90 90),Z951,Z951⟩,⟨Z1871,(R Z6084 u108 108),Z1871,Z1871⟩,⟨(R u38 Z2769 38),Z6976,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3682,Z7585,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z261,(R Z4044 u72 72),Z7758,Z261⟩,⟨(R Z1180 u88 88),Z5256,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2131,Z6539,Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z7126,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4328,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),Z5488,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u110 Z2375 110),(R (R Z6753 u68 68) u82 82),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3247 63),(R Z7247 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4652,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z5848,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6882 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R (R Z7509 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z986,Z5057,Z986,Z986⟩,⟨(R u38 Z1931 38),Z6163,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),Z6999,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z7611,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7618 u108 108),(R u1 Z18 1)⟩,⟨Z1005,Z5073,Z1005,Z1005⟩,⟨(R u38 Z1943 38),(R Z6186 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2850 127),Z7007,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z290,Z4130,Z7774,Z290⟩,⟨Z1239,Z5266,Z1239,Z1239⟩,⟨Z2138,Z6559,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z7137,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4350,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1437 76),(R Z5509 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨(R u127 Z3252 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4668,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5860,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6900,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3514,(R (R Z7515 u24 24) u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7655 u108 108),Z35⟩,⟨Z1058,(R Z5109 u90 90),Z1058,Z1058⟩,⟨Z2016,Z6339,Z2016,Z2016⟩,⟨Z2902,Z7035,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z346 79),Z4176,Z7817,(R u79 Z346 79)⟩,⟨Z1297,(R Z5313 u90 90),Z1297,Z1297⟩,⟨Z2171,Z6619,Z2171,Z2171⟩,⟨Z3112,Z7170,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R Z5539 u90 90),Z1494,Z1494⟩,⟨(R Z2477 u46 46),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3274 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4751 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R Z5991 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6919,Z2682,Z2682⟩,⟨Z3564,(R (R Z7536 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R Z7700 u108 108),(R u1 Z92 1)⟩,⟨Z1093,Z5200,Z1093,Z1093⟩,⟨Z2040,(R (R Z6371 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4242,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5356,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R Z6688 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,Z4490,Z702,Z702⟩,⟨Z1528,Z5601,Z1528,Z1528⟩,⟨(R u113 Z2531 113),(R Z6832 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7399 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z888,(R Z4781 u72 72),Z888,Z888⟩,⟨(R u36 Z1831 36),(R Z6026 u68 68),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2727 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3652,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4020 u72 72),Z7740,(R u65 Z225 65)⟩,⟨Z1141,(R Z5230 u90 90),Z1141,Z1141⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z6399 u24 24) u88 88),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u126 Z3003 126),Z7100,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u76 Z486 76),Z4294,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,Z5409,Z1395,Z1395⟩,⟨(R Z2316 u46 46),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3221 126),(R Z7224 u82 82),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4540,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5741,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6858 u68 68) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z7495 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z966,(R (R Z4823 u72 72) u90 90),Z966,Z966⟩,⟨Z1911,Z6111,Z1911,Z1911⟩,⟨(R u126 Z2790 126),Z6984,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3697,Z7595,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,Z7631,(R u65 Z22 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z5077,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1977,(R Z6207 u82 82),Z1977,Z1977⟩,⟨Z2871,(R Z7011 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4140,(R Z7782 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1282 u90 90),Z5292,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,Z6576,Z2145,Z2145⟩,⟨Z3086,Z7144,Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4362,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1442 u90 90),(R Z5517 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u110 (R Z2396 u102 102) 110),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u127 Z3256 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5960 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6904 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R (R Z7521 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7677,(R u1 Z39 1)⟩,⟨Z1070,Z5127,Z1070,Z1070⟩,⟨Z2028,(R (R Z6352 u24 24) u88 88),Z2028,Z2028⟩,⟨(R Z2909 u88 88),(R Z7042 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z374 u24 24),Z4190,(R Z7846 u108 108),(R Z374 u24 24)⟩,⟨Z1301,(R Z5329 u90 90),Z1301,Z1301⟩,⟨(R u110 Z2181 110),(R Z6635 u108 108),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R Z3120 u108 108),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4444,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R Z5563 u90 90),Z1499,Z1499⟩,⟨(R u110 Z2495 110),(R Z6808 u68 68),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7293 u24 24) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4766 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5996 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2691,Z6935,Z2691,Z2691⟩,⟨Z3578,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u72 72),Z7717,(R u65 Z129 65)⟩,⟨(R Z1100 u24 24),Z5204,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2044 38),(R (R Z6376 u24 24) u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,(R (R Z7086 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R Z4258 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5371,Z1369,Z1369⟩,⟨Z2241,(R (R Z6714 u68 68) u82 82),Z2241,Z2241⟩,⟨(R u126 (R u110 Z3209 110) 126),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u126 (R u110 Z3209 110) 126),(R u126 (R u110 Z3209 110) 126)⟩⟩,⟨⟨(R u110 Z706 110),Z4500,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u126 Z1535 126),Z5636,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2535 113),(R Z6839 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3341,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z924,(R Z4788 u72 72),Z924,Z924⟩,⟨(R u36 Z1835 36),(R (R Z6046 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2738 113),Z6962,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z7566 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4030 u72 72),Z7746,(R u65 Z233 65)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z2104,(R Z6432 u108 108),Z2104,Z2104⟩,⟨Z3018,Z7105,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),Z4302,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,(R Z5424 u90 90),Z1401,Z1401⟩,⟨(R u110 Z2326 110),(R (R Z6743 u68 68) u108 108),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3232 63),(R Z7231 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),Z5820,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,(R (R Z7500 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z972,(R Z4857 u72 72),Z972,Z972⟩,⟨(R Z1920 u102 102),Z6131,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2802 u102 102),Z6991,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3710,(R Z7600 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,Z7640,(R u65 Z26 65)⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨Z2002,(R Z6223 u82 82),Z2002,Z2002⟩,⟨(R Z2884 u24 24),Z7020,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z4148,Z7794,(R u15 Z302 15)⟩,⟨Z1287,Z5299,Z1287,Z1287⟩,⟨Z2152,(R Z6584 u108 108),Z2152,Z2152⟩,⟨Z3093,Z7151,Z3093,Z3093⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4380 u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1465,(R Z5526 u90 90),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7266 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4698,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5970 u68 68),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u36 Z2661 36),(R Z6908 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3538,(R (R Z7525 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7688,(R u1 Z44 1)⟩,⟨Z1075,Z5145,Z1075,Z1075⟩,⟨(R u38 Z2032 38),(R (R Z6359 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2920 49),(R Z7046 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4199 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1305,(R Z5335 u90 90),Z1305,Z1305⟩,⟨Z2191,Z6662,Z2191,Z2191⟩,⟨Z3124,(R Z7189 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨Z1503,(R Z5568 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R (R Z6813 u68 68) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4771 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1823 36),(R Z6008 u68 68),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2697 u100 100),(R (R Z6947 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3613,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z3996 u72 72) u90 90),(R Z7726 u108 108),(R u36 Z154 36)⟩,⟨Z1122,Z5215,Z1122,Z1122⟩,⟨(R u36 Z2048 36),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2988 u62 62),(R (R (R Z7090 u24 24) u88 88) u108 108),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1381,Z5399,Z1381,Z1381⟩,⟨(R u36 Z2247 36),(R Z6723 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 (R u110 Z3213 110) 126),(R Z7215 u82 82),(R u126 (R u110 Z3213 110) 126),(R u126 (R u110 Z3213 110) 126)⟩⟩,⟨⟨(R u110 Z710 110),Z4522,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u126 Z1542 126),Z5650,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2539 113),(R Z6845 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,Z7433,Z3395,Z3395⟩⟩,⟨⟨Z948,(R Z4796 u72 72),Z948,Z948⟩,⟨(R u36 Z1839 36),Z6075,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2745 113),Z6972,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3672,Z7576,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z244,(R Z4038 u72 72),Z7752,Z244⟩,⟨(R Z1176 u88 88),Z5245,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,Z6507,Z2112,Z2112⟩,⟨(R u127 Z3045 127),Z7121,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4320,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z5447,Z1409,Z1409⟩,⟨(R u110 Z2330 110),(R (R Z6749 u68 68) u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3237 63),(R (R Z7243 u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4638,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5841,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2573 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R (R Z7504 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z980,(R Z4890 u72 72),Z980,Z980⟩,⟨(R u38 Z1927 38),(R Z6151 u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,Z7606,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,Z7646,(R u65 Z30 65)⟩,⟨Z1051,Z5095,Z1051,Z1051⟩,⟨Z2009,Z6288,Z2009,Z2009⟩,⟨Z2891,Z7026,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z340 79),Z4168,Z7806,(R u79 Z340 79)⟩,⟨Z1293,Z5305,Z1293,Z1293⟩,⟨(R Z2162 u46 46),Z6603,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3101,(R Z7158 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),(R Z4408 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R Z5535 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7277 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4712,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5980 u68 68),Z1765,Z1765⟩,⟨(R u36 Z2667 36),(R (R Z6912 u82 82) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3553,(R (R Z7530 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7694,(R u65 Z70 65)⟩,⟨Z1083,(R Z5194 u90 90),Z1083,Z1083⟩,⟨(R u36 Z2036 36),(R (R Z6364 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4212,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1310,Z5341,Z1310,Z1310⟩,⟨Z2214,Z6670,Z2214,Z2214⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4472,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1511,(R Z5579 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2527 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R (R Z7317 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z878,(R Z4777 u72 72),Z878,Z878⟩,⟨(R u36 Z1827 36),(R Z6019 u68 68),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2701 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4004 u72 72),Z7734,(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),(R Z5223 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z6392 u24 24) u88 88),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u126 Z2992 126),Z7096,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z482 u12 12),Z4286,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1390,Z5404,Z1390,Z1390⟩,⟨Z2254,(R Z6730 u68 68),Z2254,Z2254⟩,⟨(R u126 (R u110 Z3217 110) 126),(R Z7219 u82 82),(R u126 (R u110 Z3217 110) 126),(R u126 (R u110 Z3217 110) 126)⟩⟩,⟨⟨(R u110 Z715 110),Z4532,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5690,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R (R Z7489 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z960,(R (R Z4815 u72 72) u90 90),Z960,Z960⟩,⟨(R u38 Z1873 38),Z6091,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2775 u62 62),Z6980,(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3683,Z7587,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4122,(R Z7760 u108 108),(R u38 Z262 38)⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨Z2133,Z6543,Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z7127,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4342,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z6754 u68 68) u82 82),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨(R u127 Z3248 127),(R Z7248 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4656,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z5850,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),(R Z6883 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R (R Z7510 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z990,(R Z5059 u90 90),Z990,Z990⟩,⟨(R u38 Z1934 38),Z6164,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),Z7000,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,Z7612,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29862 ok29862)
