import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 8707773031077955321912) (lf 57349)) (node (lf 4362346521) (lf 117657408552976) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 963886874261880908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957302051044) (lf 103363220307976) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 92918464454791) (lf 107212047581200) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 981897974504865816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 936825694683004940) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461781422292) (lf 8560117989505461846028) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10035389081661512712200) (lf 837761900606865448) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 1116985074618302504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 882798991828877354) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513899808129212) (lf 11408850980) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361555) (lf 14631067738) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 963870381587398710) (lf 12685107357) (lf 12685107357)) (node (lf 1941733) (lf 1062957277017636932) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 8707755008982864412714) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3211609) (lf 8707800059272789360708) (lf 1204363)) (node (lf 10773096719422698307588) (lf 819747494782369816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 9150566958536455831630) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 666609713080860684) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 116558702215196) (lf 59927477723173) (lf 59927477723173)) (node (lf 5704933397) (lf 846758100181942292) (lf 5704933397) (lf 5704933397)) (node (lf 66528440295481) (lf 8707773006888699510796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422773267) (lf 117660831105068) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 12482723884) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 13960208464) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 15570108452) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 954876381639639118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1044946171204460618) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 129754720993336) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 136347495268376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 860285394489851912) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014928) (lf 936825693676011532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86321394720901) (lf 1597464) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 819747494782402600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 1062930883168428052) (lf 14295802005) (lf 14295802005)) (node (lf 8255135803) (lf 101165002326036) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187346) (lf 1135014320159031342) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1116998273120780456) (lf 116553870311468) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 17181573280) (lf 990896933328093234) (lf 17181573280) (lf 17181573280)) (node (lf 2105593) (lf 1062963868517138468) (lf 2105593) (lf 2105593))) (node (node (lf 121506572181645) (lf 1135024766928781398) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 13825065036) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 630578717038575624) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 114362497499206) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 622616) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434573) (lf 1062954524547579912) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 101164465455116) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 9731956871) (lf 9731956871)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 8120868889) (lf 120952655151140) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672121417788) (lf 7748479269057321205780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 12886237248) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 891817742196850748) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 1080943082922508304) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 9127100424) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 129757942218856) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 7305793462074738245692) (lf 155655)) (node (lf 1319069) (lf 138548129792016) (lf 1319069) (lf 1319069)) (node (lf 129207314768011) (lf 981902372551442508) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 89619861700624) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 1135039055815114776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092925651) (lf 1062954524816015372) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896983) (lf 7748479264659274694668) (lf 7986896983) (lf 7986896983))) (node (node (lf 88520417976457) (lf 1080956277062393896) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418967) (lf 9298239969427482083368) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126020317460381850) (lf 909820589593149482) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 936842186350477348) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (node (lf 16980123837) (lf 9150449853951027707962) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 936857580520210502) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 114361155321906) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8707908145663846449220) (lf 1597587)) (node (lf 10773348923200854310916) (lf 92364077334552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132727140421) (lf 9150666041026793046100) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 1116999919636250640) (lf 13624369291) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 136349911810076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241820693) (lf 891794096455729172) (lf 6241820693) (lf 6241820693)) (node (lf 16712130745) (lf 8707854071681992327180) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 131954482479148) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 927847081589604396) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 14765514844) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 846777889042399268) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663780156267462668) (lf 981897979403911246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 138551351017536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 990906273606893648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 114361826410556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 100060658843672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 882810539452432392) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731804368) (lf 6272640659568023879692) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85771571798154) (lf 113262784528408) (lf 85771571798154) (lf 85771571798154)) (node (lf 63225878470707) (lf 1080956277062205480) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151127) (lf 101161445556260) (lf 5839151127) (lf 5839151127)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 138546787221548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942183) (lf 882806688410271800) (lf 942183) (lf 942183)) (node (lf 2105537) (lf 6567806593440074252326) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 1135026965952036954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 16107044940) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 6789032397843495747592) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 114362765934666) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 14630469656) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271052884099148) (lf 860280996711710732) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2040051) (lf 111060070252556) (lf 2040051) (lf 2040051))) (node (node (lf 13892706443) (lf 13087506460) (lf 13892706443) (lf 13892706443)) (node (lf 12685090965) (lf 8855301938875533361192) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 129749620613156) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 8117450179329202356244) (lf 16980599005) (lf 16980599005))) (node (node (lf 1677910025) (lf 927847087293972544) (lf 1677910025) (lf 1677910025)) (node (lf 33539064438813) (lf 837769591349788726) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1044940129527726140) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 101166478721066) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 92368640737296) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 136353804124246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712141) (lf 1044909887320260616) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293509) (lf 7748515314347014651954) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 7748542341442337062972) (lf 1138821)) (node (lf 1335331) (lf 8855401004873196158992) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 1135039055815114828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 8560117987306438590472) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 878301992559493136) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 102265050841116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 747678908379611156) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 8117450174931155845132) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 1335340) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 95662612267052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 12819333180) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 12348489764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 113262784528460) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 990900776048754758) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 103366441533496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3244381) (lf 8707908148962381332554) (lf 1409359877)) (node (lf 56628540203047) (lf 1080956277062172696) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 860264503768612872) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323209296) (lf 765688905285795852) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559947) (lf 107212852920344) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 963856087936237596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832804051) (lf 936830092729516052) (lf 14832804051) (lf 14832804051)) (node (lf 16712016057) (lf 801722100888141844) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013756563) (lf 138551552344108) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 13825065004) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 860288695843356722) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 1044938474622779428) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 1135020368882270286) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 1116998268757835840) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803303) (lf 1044950575089516626) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 129754989428796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 12482723864) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 93467883945996) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 119859854393368) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 7084369471799921393704) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135254360342726) (lf 108864469516324) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846250171) (lf 129752305074196) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474325) (lf 102265520750650) (lf 14295474325) (lf 14295474325)) (node (lf 138001394393267) (lf 1080983764853276716) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 936849883938816056) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 103365233573926) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 1135043458626453624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940561512599404548) (lf 117661569302606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 8707493781512778776584) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 115462680232016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554691580040) (lf 113254932774936) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948559) (lf 860285394758287372) (lf 16174948559) (lf 16174948559)) (node (lf 16980582629) (lf 127552744914956) (lf 16980582629) (lf 16980582629))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366442500244) (lf 113260972589096) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510733439179) (lf 945847187588923430) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050861) (lf 8117513229723985657876) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214797321) (lf 1135012670153392192) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311917) (lf 7822284278442500816950) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 909834889686761540) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 111062083518506) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 981863889644126224) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 138553095848026) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792233005) (lf 6567788562548890320904) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 8117414170323392626744) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 7674755369545411149892) (lf 1138823)) (node (lf 417827) (lf 10469212184) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 8855401038958056620110) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943823) (lf 7453367386077380771848) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 864776895462899740) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 860285395295158292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 8707754992490189996044) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155217544) (lf 113260637044780) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558553) (lf 100060658843692) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 13288333382) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 13556596772) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 131952334995532) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 9298276008120105762874) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 936859785985917002) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 114361557975096) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 105557411594264) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 74773166325768) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 846753699786424332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740957888517) (lf 102265520603160) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 8855364982673246896156) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 990873288258060308) (lf 14295916693) (lf 14295916693)) (node (lf 8389615731) (lf 945837291111481364) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 927848737299611694) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 16107044908) (lf 12953526441) (lf 12953526441)) (node (lf 17181671632) (lf 891810589130145842) (lf 17181671632) (lf 17181671632)) (node (lf 17249050865) (lf 1044942872669356068) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682645) (lf 1117009268907638868) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 8043708263219759530048) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1044956066809110620) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277107) (lf 115461874925636) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 105558217064472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416656526) (lf 945830694914506760) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1990867) (lf 7453250294686092181516) (lf 1990867) (lf 1990867))) (node (node (lf 3154239495) (lf 138551552344088) (lf 3154239495) (lf 3154239495)) (node (lf 12282388627) (lf 9150404808059149271080) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 114355585286180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492541) (lf 7231952420594004721684) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838675991) (lf 1080966176089964602) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 9298023799943902789678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1044936275599810616) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 9663873040) (lf 221199) (lf 221199)) (node (lf 116561454579844) (lf 138552290541646) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726059) (lf 7674512142180183867400) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 127557442535506) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 136347495530520) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 882810539720867852) (lf 50033618231379) (lf 50033618231379)) (node (lf 2040021) (lf 7231952416195958210572) (lf 2040021) (lf 2040021))) (node (node (lf 10035172900632860393480) (lf 1116999920441557020) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 801734198536060970) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980484317) (lf 11140382756) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959660571) (lf 13826023502) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767532) (lf 116560447045686) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 129753781469226) (lf 3277083) (lf 3277083))) (node (node (lf 2214830105) (lf 7822284257551779889168) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 954876376337989708) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 93467615510536) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 8117450199120411656248) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 8707800052675719594040) (lf 90117)) (node (lf 4362346513) (lf 119856431841296) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 981901273039798348) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573168874) (lf 107761266884616) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 92918464454789) (lf 734172510832263184) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 1080977167783411736) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 945860934504169484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 1134999473396219944) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 891817740988891178) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056891) (lf 828755793682972708) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 14631329882) (lf 10537361547) (lf 10537361547)) (node (lf 16980091067) (lf 1116992771199696950) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8707800044979138199594) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3277145) (lf 8117513256112264724548) (lf 1335435)) (node (lf 10773348923201055662114) (lf 837761893560287256) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59929625469003) (lf 9298140911126400680014) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 882810540257738772) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 8117504218126684389388) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 102259682132012) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 13959422032) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 15838576676) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 954876383787122766) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 119859653066816) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 107764756545596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 11677319192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 801715506838388744) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 945832893064970252) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 702640716170477700) (lf 10939367448) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 837761893560320040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 105014769303588) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 103364025614356) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981044251920580612) (lf 837769597188259894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 119852807847980) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1044940128856637490) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 1062964968028782628) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 14227767372) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 6124949611188743929864) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506487) (lf 120959567364166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 13825064984) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523155985) (lf 1062924286098661384) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 103363488743436) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 11745239183) (lf 11745239183)) (node (lf 12685041813) (lf 105564391079976) (lf 12685041813) (lf 12685041813)) (node (lf 189124053745748) (lf 127556167467044) (lf 189124053745748) (lf 189124053745748)) (node (lf 14020088513050138345532) (lf 8707709960891962720276) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 131953073193006) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 891816086688284732) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 8560136018197622521894) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 7084252365015470014480) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 138552693194836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 828737101985251336) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 6936804531906789441586) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 7748515319844572790844) (lf 155659)) (node (lf 12953329809) (lf 7896134284241535614992) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 1080981565829988428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 127552476479496) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368171745412) (lf 107212047745040) (lf 92368171745412) (lf 92368171745412)) (node (lf 1053944579064422562) (lf 92369446043676) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211795902611) (lf 1062926485121916940) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130803) (lf 8707709956493916209164) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697043081) (lf 100066497314860) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 837765192095219756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 936842187357421610) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 945849385739436068) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 16912769148) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 113262180548666) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 945864786217418822) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 115460666966066) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 8707773038774536716358) (lf 7158066364012550996100)) (node (lf 1368103) (lf 927833887449874456) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 9298239994716249522262) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991999184976) (lf 7453151215494289850380) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 909832138022010900) (lf 5704818709) (lf 5704818709)) (node (lf 136905775456441) (lf 8707908114877520871436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 136350381572140) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750265880) (lf 981890277923356716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135028616763703452) (lf 15570821224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 882806686598234148) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736230924) (lf 1080977171206242382) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 927847081589702720) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820840) (lf 1044949469739343952) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 115461338054716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 954863182198259736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 882780300131205128) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011597586640) (lf 91268860657676) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 85771370446980) (lf 116561319460888) (lf 85771370446980) (lf 85771370446980)) (node (lf 63225610002451) (lf 1134999473395957800) (lf 63225610002451) (lf 63225610002451)) (node (lf 135804116164807) (lf 103360468844580) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 115458653700116) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670547) (lf 1116999922186387510) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 954876376337989676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 891813887665029176) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 6789167522324991524902) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 1117024662070427760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 16643981388) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 120959835799626) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 16107044888) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513254010252525584) (lf 765688908842614796) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16980533461) (lf 114358605185036) (lf 16980533461) (lf 16980533461))) (node (node (lf 11745222791) (lf 89620667269148) (lf 11745222791) (lf 11745222791)) (node (lf 1548473) (lf 9150449844055423057960) (lf 1548473) (lf 1548473)) (node (lf 104575551798932480008470554) (lf 765703202493775910) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598973) (lf 8707745989688981749780) (lf 16980598973) (lf 16980598973))) (node (node (lf 31337759285257) (lf 981890282822516800) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 7822257256844736544822) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 1062952873400983612) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 103365502009386) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 7822176171160722800656) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 138552827412566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930637) (lf 1062924286098178056) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 7231970454783723536440) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8707854098070271393852) (lf 1204357)) (node (lf 303139) (lf 9298122862643030704144) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 7896161339924160348238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 8707691939896383438856) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 837755297698627612) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056162730178) (lf 860280997248581652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880279) (lf 8560172032700990390284) (lf 16577880279) (lf 16577880279))) (node (node (lf 936828446616682632) (lf 1597484) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 1135002771930857516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 13154902084) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 12616957988) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 116561319460940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 136351925076026) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 1044943978019749958) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 107764488110136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 8707854109065387671632) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1116985074618007576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 860268901815189512) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107241) (lf 9395535884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 10939105304) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 981870486714155036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330785941) (lf 945860935041040404) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956185273) (lf 828743699055018004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 14227767340) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248788689) (lf 882810542271004722) (lf 17248788689) (lf 17248788689)) (node (lf 8658034753) (lf 1062952873400696868) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595545760) (lf 1135012667535753280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404841) (lf 1044950569250971730) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522863) (lf 108864805060676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 1116994970222805016) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 909801897895477256) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 6567806579146423091212) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 131954482479128) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 100066832859176) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211594469526) (lf 108858027065380) (lf 118211594469526) (lf 118211594469526)) (node (lf 16846119099) (lf 7231925398996240449556) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 927843788759089210) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 1135026961187029036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 945857083193573432) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 107763280150566) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 702640708586242064) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 119860592590926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 666607514057605128) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 120960238452816) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 116553870311448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448465) (lf 860288693293219852) (lf 14027448465) (lf 14027448465)) (node (lf 16980582613) (lf 129751768203276) (lf 16980582613) (lf 16980582613))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 990883183862710310) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 8707809040083765051412) (lf 17249050845) (lf 17249050845))) (node (node (lf 3825410057) (lf 1335372) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311901) (lf 9150449851752004452406) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 909834883244310596) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 114360618450986) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 95667175669776) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 136355548954736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630956) (lf 6789149491433807593480) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260743) (lf 7453367412465659838520) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 7748542345840383574084) (lf 1204359)) (node (lf 1368227) (lf 1116978477548142616) (lf 1368227) (lf 1368227)) (node (lf 44535388921869) (lf 9150548944137946316878) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 7748515291257270468616) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 89619861962768) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 9150449837458353291292) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 801722103908155412) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7674755338759085572108) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 113262784528428) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 954863182198259756) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839352759550854397980) (lf 13557555274) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056439) (lf 13959299108) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 131954482479180) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 12885524544) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 936859779543466058) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 115461069619256) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 360472) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625468941) (lf 860280996443275272) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057856721) (lf 882782497342259212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42334217805837) (lf 107214866432024) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 8855401011470265925660) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804037) (lf 1044940126843371540) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 1062930883167944724) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 963877534318641198) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 16643981356) (lf 16711688377) (lf 16711688377)) (node (lf 14765654176) (lf 909832140035276850) (lf 14765654176) (lf 14765654176)) (node (lf 2105597) (lf 1062957271447273508) (lf 2105597) (lf 2105597))) (node (node (lf 103914654638221) (lf 981902379597906006) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 8855401031261475225664) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 1062970465587028060) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 120959433146436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 1080969471201902616) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071971074416623758) (lf 990896930509520904) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1990835) (lf 7674611223571009454092) (lf 1990835) (lf 1990835))) (node (node (lf 5301723143) (lf 756694358065217564) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 9297978760649094119464) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885333) (lf 115461539381284) (lf 8120885333) (lf 8120885333)) (node (lf 14020102025499227553884) (lf 7748461254658811691028) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 11677564974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1062954527768805432) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 120957419880486) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 79169937670160) (lf 778267) (lf 778267)) (node (lf 125357547602052) (lf 117661971955796) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 7748299118475156291592) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 129756465823826) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 138546787221528) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227757764691) (lf 882782499154460684) (lf 63227757764691) (lf 63227757764691)) (node (lf 2072805) (lf 7453313345080875483148) (lf 2072805) (lf 2072805))) (node (node (lf 10035389073414974177288) (lf 1134996726765027356) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 136350717116456) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 828755796300333098) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980484285) (lf 828753594659684388) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107144219) (lf 14228414548) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734477227884572) (lf 131953610063926) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906709733) (lf 990899676537126980) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 6789203553321033809962) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 9664299024) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 963883575726948428) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091621) (lf 8707628889501600137224) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195211) (lf 8560172056890246201400) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 8707854095871248138296) (lf 155653)) (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1080980466318344268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 111059801817096) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 1080980466318344216) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 990896930777956364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7305757406889440149516) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059469) (lf 927833893154439208) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241050) (lf 891806191083634730) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056879) (lf 846770192460890148) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 105565599039546) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 909835989198389318) (lf 1876165) (lf 1876165)) (node (lf 3473695) (lf 101167015591986) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3342681) (lf 8707809066472044118084) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 864783491727163416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688525) (lf 8043744303011894837332) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 119857237147676) (lf 59927477723149) (lf 59927477723149)) (node (lf 46734814781461) (lf 882786897200971796) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 8707800028486463782924) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 119859854393388) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 12885426220) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 14094426194) (lf 16980353237) (lf 16980353237)) (node (lf 1958079) (lf 828760191729549348) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 963883580894396494) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 131954281152576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454243881) (lf 1062960569982378058) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375405) (lf 108864268189756) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 864791188308672536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 860288693024784392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587536) (lf 1044912086343516172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 702640716170477700) (lf 13086851096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 864783491727196200) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1564708) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 107762072190996) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 864791194952532022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 131948912148524) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1062954527366152242) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 1062977062656868388) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730829) (lf 1080983770423492698) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 14362001484) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 6272523563778688778248) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277113) (lf 127556637229126) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 14227767320) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434513) (lf 860268902083624972) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 864780749122306076) (lf 13892722831) (lf 13892722831)) (node (lf 1548467) (lf 864783492532666408) (lf 1548467) (lf 1548467)) (node (lf 189121772027928) (lf 127550328922148) (lf 189121772027928) (lf 189121772027928)) (node (lf 14020102025498287898684) (lf 7453367392674450538516) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870385950048390) (lf 105564055633984) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 136351119769646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 909830485197799484) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8707709970787567370278) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 85771570872336) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 119861129461846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 846751500763168776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 7231970451485188653106) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 8707746011679214305340) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 7896161305839299887120) (lf 1319057) (lf 1319057)) (node (lf 981897982089117834) (lf 1117010363385823308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 129751499767816) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532038) (lf 878297594512916496) (lf 92368641532038) (lf 92368641532038)) (node (lf 1053937981793255562) (lf 10469343260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 105013292859412) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 7453367388276404027404) (lf 16712130791) (lf 16712130791))) (node (node (lf 114909770817677) (lf 102265520603180) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 864786790262095916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 12819251250) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 1062942977795899428) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 116560715481146) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 127555295051826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8707800062571324244042) (lf 1089541)) (node (lf 30239724216359) (lf 954855485616750616) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 105012756471820) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323242088) (lf 8707529812508821061644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 927827290380402716) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 909808494965243924) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018089) (lf 765693303332306964) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013723795) (lf 136352529055788) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 1116998268757737516) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 15839256684) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 1044936275599491108) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 1080977173353726030) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 963875879145537600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 1062963868517261392) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 120958896275516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 1116992771199516696) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 891817738707189768) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798148) (lf 117658683621400) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225878437907) (lf 95668786282536) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 107764957872164) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 120956211920916) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 1135007172595253302) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 981897974504865836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 909832140437930040) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 8707628905994274553894) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565911115702338) (lf 16912449612) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742795) (lf 7453115184498247565320) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 127556905664586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 16643981336) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716465226540220432) (lf 12818939916) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2072819) (lf 115458116829196) (lf 2072819) (lf 2072819))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 13892706439) (lf 13892706439)) (node (lf 1515669) (lf 9298023796645367906344) (lf 1515669) (lf 1515669)) (node (lf 104576584825608357357961242) (lf 12819152934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 7748542319452104507412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677893641) (lf 1080969474624847936) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860061) (lf 105565330604086) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 891820491177246788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 107763548586026) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 9150341744470226436112) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 6272640657369000624136) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 7453331383668640809016) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 8707908141265799938108) (lf 1335429)) (node (lf 319523) (lf 837755296490422296) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 8043735292514105196622) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 8560136001704948105224) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 864780748316999696) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 12819005460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 8707745985290935238668) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 10939367468) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 864791188308672556) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 13154115652) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105591) (lf 13153894436) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 117660831105100) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 1044943972181205062) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 108863999754296) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1134999473395925016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468997) (lf 666607518017028104) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192107217) (lf 801717702841630732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42333143965709) (lf 13086588952) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 7896134290838605381660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 945837291984273428) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315186360) (lf 882786895388770324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161436819) (lf 13087653934) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 14362001452) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832771233) (lf 882803389875388466) (lf 14832771233) (lf 14832771233)) (node (lf 8657969217) (lf 909834881834975268) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 981901280086278228) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 7822347334334842257472) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835915945) (lf 1062964973599031378) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 111063828348996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 1135009369000722456) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071971074416656582) (lf 936823495659749384) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023667) (lf 6936741460621285212172) (lf 2023667) (lf 2023667))) (node (node (lf 3154239499) (lf 136352529055768) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 7822239234749645635624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135254360342678) (lf 111063492804644) (lf 135254360342678) (lf 135254360342678)) (node (lf 2072701) (lf 7748434233061047418900) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 963872585778118714) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 7822239238048180518958) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 990896933730746424) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 756683904919994384) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 131955220676686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 81372987424776) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 127557308317776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468488) (lf 117653516156952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16174948497) (lf 860290892316508172) (lf 16174948497) (lf 16174948497)) (node (lf 2072825) (lf 6936777489418304241676) (lf 2072825) (lf 2072825))) (node (node (lf 44531361898509) (lf 1080953531236483100) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796967) (lf 117659019165736) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1044926379995160614) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050813) (lf 8707854076080038838292) (lf 17249050813) (lf 17249050813))) (node (node (lf 84626873552489231146975240) (lf 1597516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570745373) (lf 9298023804341949300790) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 936856481008582724) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 120957688315946) (lf 3326229) (lf 3326229))) (node (node (lf 855771900466610318) (lf 102264245534736) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016382146554406048989228) (lf 6936723444023752441864) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293511) (lf 7674728341350577111096) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 8707773037675025088580) (lf 1335431)) (node (lf 1400995) (lf 1134992876326060056) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 9298122896727891165262) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 8707745983091911983112) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 927831143100301328) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 10469605404) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820755) (lf 860288693830090772) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 7748542315054057996300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 116561319460908) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 1116992771199516716) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853205) (lf 13556768842) (lf 14832853205) (lf 14832853205)) (node (lf 2056431) (lf 14093533220) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 136352529055820) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 113262583201856) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 945866978798223434) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 120958627840056) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 5100634136) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947084) (lf 12818907144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347153) (lf 891789696731217932) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81000834017453136196747268) (lf 107215269134360) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 855780147877691534) (lf 9298275991627431346204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 1044916484390510612) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 8707628896098669903892) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 981891932828155950) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 16912449580) (lf 16711622825) (lf 16711622825)) (node (lf 17181671584) (lf 909824987639660594) (lf 17181671584) (lf 17181671584)) (node (lf 17249050817) (lf 1062958370958917668) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682637) (lf 1080981571400237142) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 9150666030031676768320) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 1062977068226936936) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326259) (lf 127556503011396) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 1116998268757737496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071970524325265550) (lf 990866691188293640) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880275) (lf 8707628891700623392780) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 878294296783290396) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 7084387486198430908456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839167513) (lf 115455096930340) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227553852) (lf 8117396136133673811988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 113261375242286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 882810542942093372) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 927820693310210064) (lf 778255) (lf 778255)) (node (lf 1026937276495052932) (lf 119860995244116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 747672307484622856) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 127558113624156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061028098951421958) (lf 89619861889040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532267570048622626) (lf 954876376337989656) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438020456222141603906) (lf 891817738975625228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072789) (lf 7674674273965792755724) (lf 2072789) (lf 2072789))) (node (node (lf 10035389081661512728588) (lf 1135014318951071772) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 138549740404776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 846770194809847850) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980353213) (lf 846767993437601828) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107389979) (lf 14228676692) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 136351656640566) (lf 12953559227) (lf 12953559227)) (node (lf 1908965) (lf 1044942878508122180) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 8707691958588081111082) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 113259361976336) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 981897974504865868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416036) (lf 97865662087176) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244363) (lf 8707746009480191049784) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 8707908139066776682552) (lf 90119)) (node (lf 12953329821) (lf 136349106503696) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 1135023662652096588) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 114358336749576) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79174032212100) (lf 756694357259911184) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167022219) (lf 1117024657037197336) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 1044940126306500620) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 7453331359479384997900) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059465) (lf 1080956280485314600) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 9150666016837537234984) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820175514) (lf 909832139498405930) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056863) (lf 891806189405683748) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 12953559197) (lf 864793388137316410) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 909835982755938374) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 107764085456946) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3359067) (lf 8707854102468317904964) (lf 1335443)) (node (lf 10773348921001831055364) (lf 11274616856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 9298122900026426048596) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946281) (lf 6789068428839538032652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 1116982327450206224) (lf 11476885643) (lf 11476885643)) (node (lf 11068316684945203691532) (lf 131951865233436) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6241820741) (lf 891817739512496148) (lf 6241820741) (lf 6241820741)) (node (lf 16712130793) (lf 8707809035685718540300) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 131952334995500) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 105558217064492) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 14093639762) (lf 14832803997) (lf 14832803997)) (node (lf 1153058960071049406) (lf 909824986230177828) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 136352327729216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454227497) (lf 945870277333106768) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391789) (lf 111063291478076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 12214255640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 860290892048072712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 1062926485121433612) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 79174300680324) (lf 113260637044760) (lf 79174300680324) (lf 79174300680324)) (node (lf 32439284424723) (lf 11274649640) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839151175) (lf 105015708942372) (lf 5839151175) (lf 5839151175)) (node (lf 16980599003) (lf 108861583835156) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046451145187332) (lf 878307492667850806) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 32439015923739) (lf 136347495530540) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 882810542673657912) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 93469628776486) (lf 17248952513) (lf 17248952513))) (node (node (lf 6936696433977169445004) (lf 1135026963804553306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 14630469708) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 76974940848136) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 129755660517446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 14362001432) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843418129) (lf 105012755988492) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980582643) (lf 108861046964236) (lf 16980582643) (lf 16980582643))) (node (node (lf 11745222795) (lf 10940022812) (lf 11745222795) (lf 11745222795)) (node (lf 1466517) (lf 7822284270745919422504) (lf 1466517) (lf 1466517)) (node (lf 1794139) (lf 129755190755364) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 7748515297854340235284) (lf 16980599021) (lf 16980599021))) (node (node (lf 13745439023113) (lf 107215269232704) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 990895278490615868) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 97867943788586) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 7600761199080276983824) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 131955757547606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 936823494652755976) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 7748479285549995622450) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7453376421863937851452) (lf 1106053)) (node (lf 1581217) (lf 9150539902853831098384) (lf 1581217) (lf 1581217)) (node (lf 1053955576127045770) (lf 1135024762163740748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119))) (node (node (lf 92368641532036) (lf 819744752043212816) (lf 92368641532036) (lf 92368641532036)) (node (lf 1053944578863022218) (lf 85767007600668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 81370236092436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 7674728317161321299980) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817673) (lf 105564055535660) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 11677319212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 12819300408) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 11945787428) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 113260637044812) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730652) (lf 117660227125306) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 990900782491205702) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 129754318340146) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3539291) (lf 8707809069770579001418) (lf 872488965)) (node (lf 30239724199943) (lf 981877083783626776) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625501773) (lf 107764958093380) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323242064) (lf 747674506507878412) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155085) (lf 89620666875928) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 954848888547278876) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785989) (lf 936853735786283028) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018041) (lf 9932406804) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 138549404860460) (lf 14161207443) (lf 14161207443)) (node (lf 12416639145) (lf 622636) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 15838576735) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 1062950674377408548) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230805) (lf 1135020366734786638) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 1080969471202000960) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196222757368004648) (lf 990907373118521426) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457327) (lf 127555966140476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3375473) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31338833174565) (lf 864793387331960856) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 891787499385962504) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 8560036924712169029644) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 117660831105048) (lf 1171471) (lf 1171471)) (node (lf 11289668611578869858322) (lf 8855220874082240544808) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164759) (lf 107758515421220) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250203) (lf 127553281785876) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670533) (lf 864793393975787578) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 1117005965339246636) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 909828286174543928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868503918561476612) (lf 116562057658446) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 129755928952906) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 127555698237606) (lf 16912449560) (lf 127555698237606) (lf 127555698237606)) (node (lf 1513271052884082704) (lf 9396019212) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1990869) (lf 120955675049996) (lf 1990869) (lf 1990869))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 13892968591) (lf 13892968591)) (node (lf 1548437) (lf 11274911784) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357895706) (lf 882796792805621798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 8707773011286746021908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3825410069) (lf 1116999922857476160) (lf 3825410069) (lf 3825410069)) (node (lf 35738221912093) (lf 864791189114060854) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 891820484734795844) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 108863060230186) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 9664036880) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 136354072559706) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 7748479288848530505784) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 7453376426261984362564) (lf 1597573)) (node (lf 352291) (lf 864776894657298456) (lf 352291) (lf 352291)) (node (lf 51132727140427) (lf 9150539936938691559502) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194287) (lf 8707709954294892953608) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 10939924496) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 105563585773596) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 9932890132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 7453376395475658784780) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233928) (lf 13086851116) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558569) (lf 12214255660) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 13289119814) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 13288128548) (lf 2105583) (lf 2105583))) (node (node (lf 33537319477269) (lf 119859854393420) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 1135009369000869946) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1062958376529264710) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 111063023042616) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 100059182366744) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 105012487553032) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192074449) (lf 828739301008506892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217707533) (lf 107214597963800) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 8043708243428550230044) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 990896931314827284) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 936830091722522644) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 107214061273134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 14630469676) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248788641) (lf 891817741525762098) (lf 17248788641) (lf 17248788641)) (node (lf 17249050873) (lf 945863679390810148) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 1080980471888609364) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 7896134310629814681664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803301) (lf 1062964968028889170) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 114362363281476) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 12885426200) (lf 57728185999399) (lf 57728185999399)) (node (lf 936862535504150670) (lf 945860934235734024) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056435) (lf 7305676342096147333132) (lf 2056435) (lf 2056435))) (node (node (lf 5301723147) (lf 138549404860440) (lf 5301723147) (lf 5301723147)) (node (lf 12550856883) (lf 8855256902879259574312) (lf 12550856883) (lf 12550856883)) (node (lf 135254360244374) (lf 111057050353700) (lf 135254360244374) (lf 135254360244374)) (node (lf 68727732019261) (lf 6936804515414115024916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 981886984287633466) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 105564793733166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 990893079467360312) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 111061815083046) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 864770297587499024) (lf 778273) (lf 778273)) (node (lf 125358554259650) (lf 136353267253326) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906726091) (lf 7231790284410349322248) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 129756331606096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698237576) (lf 131948912148504) (lf 127555698237576) (lf 127555698237576)) (node (lf 131955422773392) (lf 846753702135431180) (lf 131955422773392) (lf 131955422773392)) (node (lf 2040037) (lf 6936804511016068513804) (lf 2040037) (lf 2040037))) (node (node (lf 44531361882121) (lf 1080971123422527516) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796951) (lf 119858042454056) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 12819185706) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 765703198936973348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 11658630518499585654812) (lf 12214435894) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7315693605) (lf 945863686705791044) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 127554758180906) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 105562780467216) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 138555109113976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824868412175078228012) (lf 8560036922513145774088) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342663) (lf 7748515317645549535288) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 8117504248913009967172) (lf 1597575)) (node (lf 1466531) (lf 92361929850904) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 8855419053356566134862) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 8707773004689676255240) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 963859940119330832) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 113260167282716) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933445) (lf 828743701672427540) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 8117477196528920117260) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 864793387331960876) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 13959299135) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 14764703780) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 138549404860492) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 116561118134336) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 127555697705016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 113254932512792) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 9127583752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419314385) (lf 909804095509135372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86321394720907) (lf 1335320) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 783718697226567720) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 1062954525352886292) (lf 14832803989) (lf 14832803989)) (node (lf 8255332411) (lf 97866467393556) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980732527781374738436) (lf 1116999921649516590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184553) (lf 113254932774956) (lf 136902151184553) (lf 136902151184553)) (node (lf 140752254009504) (lf 945860937054306354) (lf 140752254009504) (lf 140752254009504)) (node (lf 17249018097) (lf 1062960569982205988) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 1117010368419266646) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 9298276011418640646208) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1062977062656868447) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 129755526299716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 1135012667535654936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1044909887320743944) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 97865930522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 89620667007004) (lf 9731956875) (lf 9731956875)) (node (lf 12685090995) (lf 102265856147496) (lf 12685090995) (lf 12685090995)) (node (lf 8120885273) (lf 120959097602084) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227422780) (lf 7231970434992514236436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 116559910174766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 882808887433527356) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 129753513033766) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 954842291477086224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 131955623329876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 765686706262540296) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 129757136912476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098951421956) (lf 89619861536784) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884478223274941366282) (lf 963883575726948376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 909832137485139980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1876181) (lf 8117396131735627300876) (lf 1876181) (lf 1876181))) (node (node (lf 10035389081661512728584) (lf 92369915838504) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1080956277062467624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 882810541734133802) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 1044926379994693668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85232590957988797898440714) (lf 14362894422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472891) (lf 138550679928886) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 1044942872669577284) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 8707709972986590625834) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 116557896908816) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 1135020364117164108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 101164197019656) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293515) (lf 7674755362948341383224) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p27556 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40ea575c21d15d543e61ce90f8a2070f2488150d38ba2434a856c3c7215940ce1e39032a0ef15dc83b50978412425a810c3c7204142461de909087b70f0c1ed50618786418282ec3a120b941661ce9058857f0e8415f4289843a0a22146c21d05190a2e10e828a87b30f0c1ec43df87860f7a1ebc3c307ad104e1e38412881b0f1c206440b878e102a186c39f06190c461cf831086270e7c18944938792124a1afc39d06bd0d661ce835886af0e741ab424984360922122c21b0489092e10d824a851f0874147449987921262121c21b04850fd61e283f486170e7c185430f873e0c3a16ec21f05b90a4610e829087ef0f141fb43f3878a0fca1f7c3c507dd0fc61e283f0881f0f1c2074411878e104224bc3c9092d0ec61cd83b087670e6c1d943af87360eba875c21d21d541d61cf9074a243012c3ff430384360c0a826c04d2099447e30b864890bf045c03282468eef217c3bb511d84f63c02160c2430492166c160511b807e0f4a88cd0cf07a51e6e42f879a8f83217c3e0511780ca07d288ac6170c85444e08e8ad8a223081c1da510f8b060f7a886c5f90bf615b2885c18f20b50aee39382bb03e9442607580e700550f4e1dd83d2a20f149429e50f59d9a3eb40cc8e6e95a7441c87a8a2706322b4a87ac32321e9441e52b8b6d063a2b8a24ac3c909291e063ef8780a20b1b241ac43dd808e0f72568c5970b89291630986110ad9217642f885c863f0c7c5228a2506362882522c32706422b4218fc329063e0c945224b738b2e170256cc3bb007e050c86783d2892b199424a4a4d95b2293224ac135092929765368073140d294e52e836514a52bae1e385e30ad90d6e1ce835a8f471f443d14ad995d60c8c18c8ad895d72bac18e8b72949b2934519831714b9440e0958496a203018412450ff8b3e166c39342d384320b4a87ec2a51c6543ee1e4812b092943e6364835aa1ef0f2424a50f5948e0c5c52b50f38b1601642d7807b21e3211c3aec8350eb9413e10d859704891eae82787aaa1df034415a435d873a0d72876c39d0d920d72875c5e301560a3a161c3a1058543a61cd8207075d0a6e7288e63053639ca873c5710b5d439615f90e38c3e186c2b643cf87760f3a870c9fb153a02cc59750dda1ba43845e28a01016e2cd2870c4df15522cec05d8bcaa1bb29844ec80b714750ede3a483b69d3f3a7c86e8e91083e3aa286ece9f21ba107474a50df8ae20f4a86ec4231d3f3a8474f84351d19436e760816d1bfd436638d87130d69435e39686de8eab0efc2e8875521a5435601d90d0a1a7085c04c8280a1a315d41ea47e9906a1fa23b9c8350ee5433e3f587758fa21dd280cc5a12031433623990cb81ca1162864c39b0e92083c1d950c78e92083c1da50c58c1a0e6406882b290a321ac4368850a187038c08a50c18e7a0ed285fc60d0bda18ba85ec72f075142ee10583b4a1730eec215857507a142de08c876ea16b1b1439b8726a08f083482350b38e9242ca359c6ab0d661c9a3dac09904fd046643287b4822704640f28112a167083c2a050b18ada199c2fe42fd872e0bf23adc75b0fc542be01a83d0a15b028420650ab8c0e00ac0c081f4a1531f4c853c8750f551df6436877ca14b18c482788048d8b1b14361856ca08f038c08b502d9e363d641288e06819b176c31140c98192004406642478436091a810c0a1081d406610d90469d373f5c20f8fc89d1f3a6c8108e8f20313a6e74d8421083e3a9274dd02d08723a6a851c5df081e102c01186cb0ad942861cd83b6a13f076407e509d82f613ba747c427083e3a3a829c0ef20a540ce0508410a03f407c81084371d49407e21a843b1d1d3a8e75190330872407a84dc57b0bae180284cc04920ae00aa84bc5270a7942561ce86d30e4d0f6e02683daa127083c1db41d181c6082c08841cf839e07840e842278ae6089a848c58f00b60fa2847c079211b1e343adc8670eb5422e0858088a113185c323508782160312842c213044d420e425878ea103097c112507f8e9a1f8283ec6ff0c0541de109803920ed41ee0e1852aa0f3030c0d681b503e9212e42d884aa0ef0a8c11450758d36058c18747f98ff221943f050738c4a11da838c7f910ca1e2a837c019002241b60858086a0d718e43198726a0d31a6c0b184d4a0cf0514832c7910ee321343b850638d4e1ab4393506180960f6a82fc6150c8d417630b82c2a0b71b1c282408f813e030a046c08f001e0232325c3c720b50c0e2cb8267060601a412446458c8a1c5c325505b8bc602ac20750598da20d6282bc127024a07d282ac3c30b060f6a829c62108b141461d082c08feb20d43fa504f90ea213a3f6c8650ff11d363a687eca09b0f0c826479d90ca1e72422c7a10ff5206e2118fba8ea31d4440d47ef8b160f9a3a7c74f10891ee63a887b88f431d3c3f7475588021d543d0504d8b0a13041ef47ff878615fc1ed42bd87420af23dbc3c307b51d563aa87fe8f2f21943cb479f8f6e216c3cf476990aa1da2303c15d02c200aa301c6070aa6180a825c15f02b600aa1dac39b07694126323857b0c91411e036824887570e4c1d550458102020c0155043816603e2820ce5105463de281fce331e460a7478042258426089281ec06500d207d281dc04b07bd3bc624f84a71de140e61dd84ab079d40de152829b1ca140d614d82a11e01) (q (ReplayFast.packedGroup 6 0x485685482b2a42709ec1b182a90f4a1ea485387d905661c141d55211816638ca907c6c123dd213e0fd872d016a469a2e4c83b109d171e2e385510b91427e0fd876b0efe427a8e5d1cb01f9483602180c2a417121c26a520980ae08d28fdc62123f5481e3a4853ca40b1aec3705203808a021a900c15903bd47fe0b184d6a3fb0f241e38502a3f703bc16151ef84f643148f7834ca3f3414c8759126a3ef1cb40fd85ed01664272406c779101947d63a4853ea3e71c4c38b850703d611628f8c781034d47be3e487aca2e705e435e9173034d47b6024808ea3d71e0436f512781de449a8f4c74f0fc5479e11585a304e9479638f8700a33b08248ce510f8096443a8f1c1eb022d13b602383d889931f440bd86bb03be132427651e1830e14840e64e9b9d363eda8efc20d0e7615028d1d1a30889477609d81a2a3b71f4427751d98756069c3bf87daa3af034c07e51d5a3160f4a8e9cfd705423c6a8d3c5eb234d458e39d9162a3a31d142a051cf8e8e42ea8a2c73b2289060e0c08183208942ae06090aaa39b06040c1802aa183082c86051cb8ed21e0a403c829100d213e427862ea3931c5438d8700a38f1cbc1b89192a38b1cec3648700a38739bc732841d1cd147064028444a37f10847df51bd8d261c9a8ddc3fb2373183c222465f8cbe1c9a103c207236f1d1c1da51b58c1e0aca8d9c5af23631d3c3c651af807602f28d6c063010d46ae8d58437084a3ed28d5cfbb08423f2a8d4c6c70a3e1c028d3c0d10c1a42728d2c3730e5e0eaa8d1d12b01f9468606880fca33f1c741ae519d8e8a14fa8cdc5d905154666397919787561b848cac8410fa9464e10180b722f5464613d834ca31f012c1ec518d857a0b0c30d828ea3171e543f5518981a209ec07e90c5214e1d8a8c3c51f0a79461636083fb09dd111e06e8446a307117c29c476d8eda03f28c0c6d30a11450e3059142a2ff03448bd517d809203128bdc3ab229203f216dc6cd05b545e6070811685b7062416d835ea2ef18348a6917590b218ba8abc5eb0e5a14640bd86bb07f61b848ab84eea2e71b843c0c78110e145c61518e5aa2df05f4360834ca2db094407c516b80c2091a8b4c2971e8d427e84f81a6a2cf165c12351658b060f5a8b1c2090a5214fa8b0c2090a81457e0c38506a2bb182c222515b8b420fd28acc17b0a221aec27751578fa221ba8aad0830bed454e35e88790c1a09ec896c84f214e1f1c89682b2a2a306443698506a29f04ec0d2514d83fa452e39a83aaa2931dac3ed514781c641428a2c529225d450e0698444a2832134318513f9f7610b4737513d808644ee05080caa27310ac73251378e060eaa42cc7dd10b144d6106853ca2670c8c1d25131841a1502897c2090a7944b60ec834ca25720143b151298c2e4142893c62120a1449630782b4a24716542e250fd8afe0f5a877c0ff0eda18c2872c7510fcd437e35d84eca1ab214437050d184b23c8285fc39b076d42f63d18786a163081c85050af80ba017c0fa50a383be20f284ec0fd0c5e1db63b68858a1271854320508b8d76214a83cc0d301fd410e7388fe1053a3dda81cc0e70579407e30b82be85770e8415d4ea3809241e2526c58121610b0610d82c090f70e8487248798e5a42fa43bd01f1d4521d60fd904290e710e486a486d806a437a3aac0990ea921ae15090fc90cf0e64877431f863e2932432c3932179216e1dd90d090ab0eec85747b58ba21ed2429c52d213920de3a290928fdf0ef43f742278426089a41ac3c7214520b6021908a859f08641674221842608821d6c39307590ace1cc82b284fb085c13e4281842e0a0213fc21704fd10161df840487c70ef41f143e9877a0fa217fc39705fd08d610a82348467085411942b587320ad2200c3bf08010ac61cc82b08447084c1114229842608a216ac21905a90b4610c82d087530e4c1d443a787260e9a1d2c39307490f461dd83d08fbf00fc81c43cd87760f321eac3bb07a912061e0848087cb0ef41f243e7877a0f9a1f5c3bd07d511f61e0847c890b0f04242447f878211fa275c52d09d513be29684ee888b14c422247798fbe1de23eec7df0fb91ece3ef87b28edb1f7c3b641df906e077a3bfc8370efd202e41b880a8fa320dc416476b906e1daa006c7d100191e563e887948ebf1f443af47bd8fa21ef23a9c8350ea5204e41a88128ec320d43b0484d90aa214a404c85510111ebe42a87ae8f5321543d4484190da21aa414c86d1051200e43688028f9321b43e447a790da1e9a41dc87510751d5e43a8756904f21d4413480590ea20123e3c8750f8d1efe43a87be82ff21340bf4833909a20ca411c84d10451f3e42687ce8f8b21343e2483190b620c2408c85b10211ff642d87fc9043219c410480f90ce203a3c4c8650f111d2e432874a902b219440a471190f61c4241fc8770e2120f643c8710907721cc388454f907a153a41cc83b0a9d1e2641c854e8f0f21042a74785907e153a0efc78703bd1e0e3c281de8ef31e240ef47578f06077a0bfc77902fd00363ab800c8ea71d4c006474b8e96003225ec04d097a0f7a1a4c39506910d2e1ca834a869b0e541a644ed8a5a13b2223c531088d0ffe1df83fe88070efc20143fd877e0ff2241c3c109053bc62558ef0a21f0f0c8875105873a44121eec3c307b90ede10783b6a203086c880503b8786) (ReplayFast.packedGroup 6 0x1f8441c88550ca6337c66d42cb8b9e0eec10c839d073e107c04c83d10fc21e243a582cd05962da23c2c785259e345a3c2d1a3199a339c6c9878519a9364e01a858b00b2107c1e887e10fd61f8c3a6875f1b251e1601a858b00b20ef410c92d91986173c85c88470f0a16bc326865319b6337c1e887e10fd61d343af83e909be01ea66fc39f074210d421c8cdf18ce12c496dc4f10142125c208801b2367156c12550b9806a162c02c87f50eba1fa41f4807b09ba0f4a313c0350f261fa442a90b90872107c31351a38b16016401991b3044d189e2c580590f161e4c3c6874d0eba1d3c3f7807b00f216b40ff80d30c4e468a96cc39d07424b562f180ab052146ce3c587930f1a1d343ae8d938e9e0fa403d84df0b5d05c62c28170996746c42d6417182e21edc0238c3c98fb15cc12e91b2981b1744200417198fa33b4606817094f329e45d8cbb1170532be3ca8226981b4b3c1ce839f07420f6c3db83d7001e004c016849b0486092c126855d0b2e0b746068d93194e334469b816d191930360f38719098e29840b68cb3095e14f2600c55b081d2ec618c832117612e0600787b694eb157416e4171873e31f43918ced259e07c426b83a114ea05c40b6817325aa2e041ef8c01001e1384606824297031c8c67692cf03e2135c96a8a75195e2e04606c33d18192e061cf872319da4b3c0f884d717020e6c5d6871903ce1ccc92087bf0fa6441c84b83a9181e0dcc55852d5a09a327263ecced25aa0f5c63e87b6a5af0fa42a48480a5a31d443f952958ae646ce8d98226a0e700cc1134d85a11a01ea69fd08d044932be1cf839b195d341e29880dd03bd32be33c8340992705b403d4c8d823a4a5263ec49b259e0e741cf83a1001e0044009802d009a011c0258243049609342ad855d0b0e165c14882dd18fa32346c98d03189a329c6688d370ae60a5408e82250f261dcc0b68142991b0e741d082911a0e32ec6578c33191a324c2b98059052a08943c587930f1a1d343ae874f07ce01e42d6844101e641ca683c39d073e0b741d082910936341c61b8c3b18820a5408e82210f261dcc0a2819b0976316a683c39d073e0b741d0829125a210446838425012a4b5c1098059077a0e741cf82dd1b0a1d343a583e9023e047426284991a7d4b5e25d8cde98fb0e741d08291190e31f46188c6725b20164207822708821e2c3a687ee9b0b1d643c58079016e49c2683ccab1b0a341c6288cd51a760ef410b82950126016408e92d724e14b666438c6518fa31c463f8c3118ce31a41de8219023a016404c822725af1d4c3c952d588be1c64969c1e70a814b4638f81ed096a12ec28252cf873e0e84966c5a100da092a965c55b0032092a964c57f07b54b1e2c183daa58b021c961c01901894b060b9807aa57f01042bc92bc897b15fc25e40bd812a1e4c3b080bca57b475411452bb8b160f8a95cc04d07b140ce2789032a56f018c1fa52b58b0a0f5a959c7930ee64aba958c58525054abe0b78142a55b07141ce839b0dfa0e3a952c58525494aae1b68b1ea55312ec1eb52a78cb21a02952c4bb20754a8e1ce839f026a199416e52a18bae17f294fc57f25054a762bf903a8f67000c00282810f3e0b52388c7b30e212cb61ce83a125312c76596831916394a6e1ce83a123354a6604f8288a52f00f494ac14320ca089a949c58b252301641f4528f807a050c946d06521094a2e38c87230d694a262c590e6a50f16541fa52858ca6048c2405283808e1eda940c57f07b949fe32c9102a4fb0e7c1d080610485474623891d0872b0e5435e883aa4f71efc3e952798e6a45ee101917a879b01041e69277a316089293ac21d04360afa331c73f0b7a190a32fc6630cbd49ce35e86e0a4e300f4110526f816a07ec0d3526d8b0a4182935c745041a11d429f52698e2a135a933c7170a814996106847523a1498e2ec85fca37303748dc52618e2a1c84321525f80f6495e8469084a49f037c070802aa497149c8fac741225d45268a483ac876f083c8fa433f88ee1502160c33f24ad0746105839b01c607441db9051057a1c5c1da90a1070e0ce416043b78416038c0e8809f249e490c1cd83b6a2e714648b943b7a18e0edc1c3837d065a492a92ec25b1e41496e2bc83d2a4b30cec92bc743214145ce1b69172a4ab3c8c12e8fe0a4a737fc7cf825f1e214946825802b05b20c3a927c2c30e2e0ed41be918ca49b181c26b524b851e156c124800f0195426604f821d2131492604f80caa48f154c2df52458d0e0c843525243867242fa0e8c39b03a20ce41db52418642055c34382fe83a31d240e8523f9cc20a8c788523d817639ca91dc16309b148e60c081c6a46f04cc09781f4a46b011c0455231890e1342544c151038d29ee9188a890bde29ea918c5f10bda29da0e8c20b01c6074491883b521420df4196923505860184880855b051e00440454e9fa3563a7a91ac0e305724634919c0110032022a918d051057a1c5c30f90a106720cb488050c187124302160c32d058248be0078019019548b610485270a750cce1cf8333106d48ae39786bb0a1a465a914c39d030a07d2913c5210a7d48960c2835ca4471884077845aa4430a54662521f9e26398c14a8f6aa43b0d8c90dc27b22dd48661a683ab0f921f5290bc5d905191ea6306836304f60aa43d287a9214e1f6415981d52295))) (q (q (ReplayFast.packedGroup 6 0x244148419785260a84634929b191104866628d8b1a25025e3e78315023a04a41c883450b9e065c16a82cf04fa0a0436c86d70c9e0bec15782ad012e20f46c081df03f204820cbc11d02520e441a285cf04fa0a0416a837906f60b3c2f982af055a025c32786510e6a065c17d90a29b1735dc2558c9486ef16040bfc5d70c0904861a287cf06ee080439783ad0fb61f4c0ef883b0242025c35d817e9b030e741cd813d06e6293a6bbcd771afb2cb467b4d778af2010414992bc9ae308a420f8d5d8f261fa41ea48638fba218a6a3c54507a533fe39983ac9947154c2b18680859b1524169411b998a4a8c09482cd0af215dc63c8d771b020b8417282e71072351c6ae8ca319fe093c01e811b052649c43c987731adb12849574d25808234948424d698086021c6b0c019018d350e02192c49a67004c01080c49a4b349409442cd85ce32546998d130956046c0948041049e4acc842411b82360b3269bc5630aaa1bfc3024c3b8af630ea699c2e11a1d34961278d0e9a2f17ac84e4d03a3aa089a676c4ab07a520e61ce83a10bb220e2673c2a30449338e27484028beb420c2fa4cd580b2335266fc6290b59336e03c90f10b59335622183e6999b31a496c8c7e9987162c2d64845908a1002620d08d24e11e1632c90f682e31e14842412999da0e7c1d081710252413c1348c411a26330c0208035186d330e6628579073e0e842cb824b00a2413c1268269210a1e4c3ae92c1187932fe0df80ca96db2db41908ba6986305cc61842cd873a0e7c1664c4d83820312624c5d70af618ec3004c47806a0f4c3ad807888f7010423d4c41873e0e8482782671a1d30ee31d85be9093174485e90d28fdf1d7c03d462786420c9c58a45e98ab618122d5c39d073e0e8414592cb05110b2e3ae8c30825305c409482cb0ae615c466642cb9afa15e467141299a5633b40b88cc502521fbc34f82cb0b0219d431388490c4e0e7c1d08041210a17a43c6874f0b5601bc65f858704ee09122d5d2cf073e0e8466a8c4d0b560184312824b1867156c2fe4627849a097412f927d18890b2e676869f073a0e7c1d08627067a090c12282cb0032156c2c38291189232fc12f8c41187619e417682eb1866311c2558345171932fe0208cbe98930e84676839f067a09142a8862702e2312433a825f109132fe842878d0e9e439a653c1c302a51fbe6768171198a04a41cf83a10fde126c653804107a61fac3ca9085049a09142a8855b0cfa1812653c17119da160433e8849049a097c93e8c48909333b496781711ada162c424878d0e9e16b4312860290930e7c1d0908500663124302806123651fbe6768171198a04a465387ef10921e548428223008200f4651929b05de33fc1498d5c994f0e7c1cd824d04ba097c93e834118891fbe6768171259e1fbc6b6858b0b5a33b40b88cc5025216043128c610cda1be437d8d5d0c024b3c6b683bd04261c7c1ce81ed073e0e842ad85d70bb2092c6b8850719fe014400d806101320a4c24b82dd1892088c6bb8d3300661e2c091874a98c3160434085630bf91fbe6768171198a04a49678041210a1e4c3c887e90f9e0f4c1e887ef2536340c6308ca705ce0bbc65f8d371ac2363c1a282930a2a144c1bd4c618b0212942568d8b1b1e196463047ef998a010484287930fd20f4c2c585ad095633b40b88129198a17a42c58041210a1e4c3f483d107a61d743c5874d19861fbc61986270d4632723f7c2ed0c4a0e7c1d087ef00c2092c668c55118b7156c30047ef997e316c20e82770fdd330e02c8c3109ba0fa265fc581073e0e8417686f90d021574122824b00c209da65dc58118c31be43404c5789e2124a2f4c0410bd24212618c05900f52da601e816b04b6497a53ac659025612e487b462784ca49f22f4c78d0e9e4a2223dd1d521090b2e1ce839f0742090c122801b14e904a61ce839f0596315c686812900360b3632d82dc82533434689839d073e0e84125855d05ba04a4121824d25464b3c2f482cd19a2362c23d8ca68bd3339c6da8cbf08f7010411384a523a90b361ce839f0742092c2ae82dd0042161c2ad8243049a33141dd82130082089c3c587930f1a189c3a687e90e9e0b345b483d307a216b468d85e9081e30c43c4844108f60f8a62bcd7d19c636f46a1804125460b9c6d882e5197635a425282a125790b2e1658d2a9073027c14842cb8596331468992cf008220e46308d9724fa09941268d5b044e1e343a786a3251120e66618d1b25b220e42e78cf69073330c68d88390c9a194c020839f074230c41268243048a49f43f780190ab6315c3a684110fc213c41e8843518b530c696c8041073e0e8466d8c3b18ae0a5c11287930fd20f441e984350872126c62d92db1861336e020839f07420184125855b059a08943c987e91a4a0f4421a84391a5240cc6364839998601041dd8cd5043220e43c387a10f2a1fbc12682268fdf4b3c1cf83a10486091493e80510032156c6268c51081e11043f74cc387f2330c5b44cd5a59e0e7c1d085870b16092c0308c4c99871c7c1ce8725073e0e84166855b0bca092c00c828896d3107c02082290f0b1e4c3f483d0859b0e741d08297051633da165c219259e0e741cf83a10f0a093412f8243048a33346688ce700a200642ad855d0b0e0eec01a82911986173c1658cd5081e11043f7874d0f42) (ReplayFast.packedGroup 6 0xea2951c31b146d4a363cc87f521210d4e1a9828ea073112c3259038a4e349c493fc1ef022143c68788078a143082c850527d838a0322938c5530aa21c9490a8111119e038c311525b806a496a92fc0630f1d497659c8b3d0bd62cba92dc0790eb6215291dc0e305792b2e15c862295872b145658367158538ee91d8f35084e38ea91dc439083e38fa913c019010d48560f081eb022140e63119039081d481e08591ff8086031a584c205038d2b265648aff0be22c2256ecaed06d62b72841c06307e51f3e3e783d09b63029c14648498e5e36c23b8c0390ee10efe1df88488237080c84140978236025a681c5711a05349601d8d2499bf15bc66f46d780721b5a646c03d1919213e233884ea2ef1cd48bb515386d6454a8bfc20322fd42e62c890b884fb15e413e4ce78072339a8f6c03d2109446e2b8911a8b5f16342d74d078732341a8ddc0dd237546160be9184a3d3080c8d0513383fe44ca8eac57923a942760af909ca3c30dbc8a64d41806635028edc209244d46960fe91a4a20f08248f048738e76441a1ddc3bb10e521b61dd886c8f6b085c3da4837873620da8ecc4b924fd475602083d0a38707840f58114a31b463414451b38d3647fa8d5c5910b261c9a343c68705f9468e290919ca32f027c04d9050a2b70084009810d037a03128a0c2090a75440603583f0a17b07a40f181c8a173174c2bd856ca15316641f950a380ce07d284ec23d0621421e130925ca1070e94854886698f3081407081f4812f025c63c50818252094461e48cf81ca07d2466c8cd119e15b24e9c1fd040608044e950738c3215b2833c71d08b137ee10792069b7b196c340427d808209f26dac09f051d36c628686bb240a48ac43781d323b5368e40a84809b33131c9424d97837e47b224cc65909311ee6030808689d300f48339084890713a424187b89b2700041e94d8f8fea1e4a6c5c5730956340a6c0c1bf22f935f6021809f210d35b608f8d6c9aef00f40a14d038082340a6b8c265220135762b185550c09356e04f828c9aab1d7c3fb4d4d80ae497a6a2c8430e9a4242655c443195535062b990809a7715cc1124d318bb20a3a692c42107a12036406844499c701840454cd5807208a2666c4e9024132de3b781449957016c2c783e68bd315442f44c9d8b06418264cd1950db9322606e91b4990f433c09f482189ca20843f14c8581ba183c90a4c8398ea0eb263fc735074d31d68a087d898e7465436f4c719a7e01fa634c5d70815319603183f098a31b4c0c8835c949f0dcc1b68a4e985b150c1e94b6b8e5e1aec8cb4b59a356470a5aac21b04dd2c6e036915a90970e0c87c483d8e7e1ad23e7d1e90b5916be2b886a304ae16ba3dcc095084a338a3d9c2951bf5120e2a584828f1f16541f946d7853e1b5a3c3c34f21d51dc683390768e3f176430246d98bb2180236bc19920ce08a2328c5d7081d193e146855b048d19362f184108bef097c83945f38b1633522c3c58b0b5d0e462f58bde86f710e41e843798d3648ea168c5530aa211241f982818032103a110c2210a8a088c3c5879d02320a02110c2d10f661ee43c88220859300840654097812e31c20cbd0e507a9025e04b82ef18e9025e1768197008215e4114878b0f3a04643c987e9012e0b241bc8c6925b2087466687ed0f2e04a438f871903da1c8c63982f5049e0dec169854b0a92193432982351906001c1e4910309ce141c201841f191216042ec86f9197615b42fe85b10d690dee10e81290016002409182351906151c2c3858d079219648818c8709ce15f4201856d083e17646444379868a434c63f84a7093e3214641865906ef13c4881428185a20b3c2a5800b05010b260208579032e4af2117c04124b5025e24d84b9097e0f546418c850ca6048c20e82d5068a3332048ccc50236025c24d8d13008215e411782c918e2319463a8197023a08a43c587930f1e1e5408c8773109605140ce8091190a0b54258865319050b26688849b1aed08be6898097198a0bac11785791a4908be2bc80410936475204bcd13012e331408d822f18d90abe8d282ad8eae1f4a117c22f094e08bc25592ad196d0a460fe91d8845f35f41178291193204a415782f505d63272148c579008204a41ce839b05220ab408e82af05ea0bac6ad86fb071e06540e281451aaa1dc420e87e707a90abe1ce839f07422dac5aa827b16350ab62bc804102520e741cd8d450df60e3c17581c51a623504127841d1aba4212148c57900820a5c6b8427d87aa1fac3ca8228845f08bc2bc80411a7632ac08e827d1b460a5c11487930ee61fa4175814502860f546a6819502d610ac6288d990216350a13ec579008204a41ce839b0df60e3c175819505223532117c22f04fa34b2148c145049e4a3213ec6fb06ed04860918120846315e40208228845f0a5c95f41218ca6120a04bcd11198a046c094812118f231c463280410af204740cb82290f161e4c3c8878f0f1a1e5408c87730fd21f3c425874f05e208bc16a85490c9a025c64482310d3e1ac4643825321cd08c62c08cbb0d02321436a819d06f5025e08c879d185a025c666841f09560f52117c11d012212ac0a24091868a3334634811d07760e7c1d0839b033a0db41b28c85045e322437c8b7516b20b24048422f883e17342fb4091825208541ce83a1046208bc3c3874b0b96)) (q (ReplayFast.packedGroup 6 0x37166e282971b811ece6e887b31bd54b6e02b908f8066423c842515590aa00d496d4131843e04c2332c2a322a904d63328134a77315dc84253878dfa0bc2119d2650cea08ca13acf1b054639aa119c67d277e4e1c13a90710216043c9dc8be90106188430f908301c64cbc155824d0e42131426b924d03d202b415c933f04664c5c2f793d197864f3e53084e117954c5e98b8bf284673f1c1198f5ea71f4e0c9c4c62917913de67bc93cea70f09d4071932f277e14a497d9343157b19ec55e4f779e423ddc14b8fe084eb19d413a5383883210ac7da50359eda0a5c78a4f6f9e2e0a5c7b7427584ea020438b87210cfa19b489a91310a3e11cc81a52a3a5462a5c5928369170940d6854938284eb19d49df852904e93de681a8f7905263c8a88bc299206e3de213ad0710cfa11cc38b91350a3e4e1c8c2820d0e42445c13a938f27074c4c5f45117865e4e241389383222e48bc90a53cf9ed63ec414b8f128c4f189c51c53cd966211845974c758e6a31d48a653cba14e3222951d2a306de0d9459052a3951a0d8c5484a418c4e4a8c52053c988c246ea9e3c38306b93dfe7458f7f052a3cca9e2c36506de2c8a5c3c369170d4e5e00a802301954e5613d8c8897d34e549cb8be109ba2fa2294c71d0e2e14a29c8c7210b324cec9c852afa55e28ea4a5c20103fa286245bc8b71295499e39a83ac949315e493348bd86360c9c52448b7916e0c9c45e53bfa77e185c2e9867b0c014c5e98b8a6aa7871cd431753c186de0e929dfd26520e2174c30084730c454ef613d82b0a6a721648a54b99a20a4d4c87c4abd8cda438a4a5c94b11a92a5655e836706e62a5255ecabd06ca2e629ddc4211ffd4ee638b85410a7a147c9dbc5db0896102a9dac521225d0c061808276a76705440e7514f8a2e453a9d8c1e30a794e6e290915e93c708040fc89e2826304c401551178e4a4e6c88b824aa75f420c1364135826a125a984c05b26114eb60218086a757078429f4d3f9a7e01ea9d4c015004603129b0c22b26c125be1b991f0916f22f418d88b6929725bc18c894aa74f1be489a53a58df231827fdc5810bf904c6392812d825a04c2740d0071d0210e47fd52ed831a4bb29d1c20d01ca11cc08a43a98e660ea29d0c12b02a54e7e1b38a909dd71084775539d81ca115a3aac3450ea94e6e0349382a7332e945f9832714d54e5e27084df17b54e565328a6709b629b29a3c57d268d4e4e2bf9346a72316641f7527f83c649fa311c5510c454e3e03690a8a71b0c9c5eb524d963a49329a8c1e326a14e2e399873517e54e262c8859b04e14e1e392871d0e2e46ac9a386238aa6188a9c2c57524b54e0e392871d0e2e4dda9c0c5db081d4dfe04e809b03e94df602580c280cf019c1f95333813a4cca9bdc5dd05194de605381f4a6ef43fc12553758ad6125a8f1c1e123c54dce16b884b03d20c3a9b8c5db20414dbe02480cb26db00840a9536b86fa431a9b4c52524d54d3e0f1934ea6cf177414553658a3e37ea9b1c389218d251e19690be917b22f41908946a6c3168c138489191220c844404913922624442b6535f867642fa9aed1bb10161f6a95ec59925794d6e2c885c2a6b300741f953578df21812380c21b04d905de0bb835e8a5314a41c68700a30b15742b18622905314c48c286c110514d560f184d49b630d646d8835aa6a70634146535183de045a9a7c1ef0229069628b81a4a69b174c2ff534b830a0e0416b835aa69317746ad4829905220fa9a3c5910b7d4d162e98600a0e718748394ef39de6127c7755343802e00940655341a0ae054a99fcb3b14761384599533d8092054a244c48926771354268816107e54ce65928319162d2c761e483c509a1189e3138b1ca66f0ce41c483b0916b22cc45a856c925b24ac496856ca66b003c00c93338366032a998c04301154cbe10e821b24754cb60c38496a65703c40fa531389ae4c4c268480781460a323c0d185100e46ea0d2c6df0f020692994c22b04dd45ae08f84e890bf45ac42f530b8e564c2a993c13b0351148e291915ea64b0ce441b53238ed61f32990c0b515194c7e16b907482c7058c189531d870e081a98dc1e10a094c665f9931789c22f7a98ad1450c054c4e0ae8496a4af08dc197826e8d0f055c34352058a3e141a432c865232a481203ad25700e94c462c59294a61f01041ea50f180b243c4661530d88e644c2985c5130dc931c60198c70826304c40fa53098b1e0faa42dc41f10b54c1e0b18310a60b010484253038036021a933c04124cd4c060f18540a5ff40c4755842120514bf60fe837310c94bee1068110a5f320a43ea52f7a46e125a933d27723a947c60bd91f1240941c61069266835741c420141a98352074c0d552f588be1502888c38722214bce1f980eb05794bc600083d0a51b29845cd8327179508ce2c7805b251a08ca977cba516f60c6453552ed8312411252dc32914b54bae034824895af28c4574831915ad4ba628e8dfaa5cf028406352e5808e021a79fcf3b1c8e108479f52e38bda17bc5e652e183220d7a96fcbf50be22f2296ec06d048d4b6e3ad807e960717b42f78b02a5b349f489780c8a4f71ccc100927aa59f1d6403c52cb8e2e1c8435a52c3801e4b0a962c47321654af6227806d07e5489e0089226a567016462352af96760c9c59252ad89be424293dd24124f6) (ReplayFast.packedGroup 6 0x1d14849544580b20f923f2c5310fc9510e32982d28e7b1cf41d844a3894609f29fac0dd27e94d9e9b392d508b151061cf86910e4d50fe341872105fe08ac16153f18c2e4fc2326c0ab0c9950b6036942ca87b16dc2d8856ca86f1d1430a853f03ca116a063c0150046031aa1ad03d04954c8605b9320a85b16841f943358e8e185c19a9115218e42fc196833907120df42f494331a6250d282ec69709ad0cd6863837d217e185c19d8339287650dc2a88597066a50b482e543b8ab6154c2e25439951601cc50c5437a18e42fc30b832d06fa50cc1479435857e41440758248a8670064073824920b950c67ef8fcb084e39ba330c6610cba1c9aa17c4af22c950b6073828e8fcb47543f28468866b0afc828806504ce165c5688335049150ae53089fb00e62bba408c46f0fcb20443f251098cae19543934ad184ce2b420a7c3710755052e0a5814f221150a60a4814d2211509e10183630755449606e9124a84b15ec2df468b8d1a1a2c2b654238e860cec858541d84065072a10c5250a71507e1018073283b452407f541b88e218543a28648a833008c2085417899a505603583f4a78b12d41ef407f8d1e135a03ec07f000201f2854d3c52152097412b8ef8a827182c8ba54118b3a1c9aa07d1ab0b7d4ffe9ff85c6a81b165c136540b8e8214f2a04c015003a0222a03c2031c9d126624c84c2a80b080c1d547ab8c1a18bc3d582b4a7eb183c8dc93f505691c4629883990c1e1c4415a5403a29203f2832c03d210a04f6832813ca803196424953ff84da165c2df53fd8aba16fa9acc56126b1019e2ae8066a7f71af40e94c338aa230ca9e2cf9f278a3c429fcc5df0815486638e87130c85452e38e87130c8d074e1b1827b0e6a18340e982b303aa076490c41d38f5a429c3e487d3069a074c8a553f7991246e49fac80b0f614fce3a08540a2eb1cd48ba83a6a7e316f439f8648828f15e4252811f251d05060a38005028118ae2bd855b0baa1acc2e044ef87f6182c39685eb0a1a1aec31588570fa2202c27781d908894fbe08f811d1fd14fb60cd819f1d8541061e29040a7d73ef473884211f9933b60188cec9a4b15c46924acb8bba2b2a6e7c6351b9d3d162bc8f449ec707047b14deb8e7637aa9e3c6c9278d278e0ff89e2a40b1b1c90253378e7a4cda343c3210d0d111e307844699cf15dc67345238d8e148a983c69b260d4b762d092dc899314b4264480d8a6220328d3c467234d4f9e33a85910cf61712119c67504661c5c390867d226a4c3428f927117d219b498952958086042c94a53e38cf64f9a854cf5d049e3c82227c44f21514f6637d82f0a7ab18cc9f153c584a63d3a94ad163019541de7d08f9308723982820c5990ad940de7d08f931cc23c442ba9037231641da572d3d915c940fe81f9041085610cc73c50419cfa10e47fa503fa0063ff42168e82a06f0f448ea803b1c6d407620c8ff29eff083429f4f418026006c0454f059c723dfa747c0dd0176484a20bc429082e3ed272ace8f2706395277fd03f211a410414a8e729d4b45a47af42bb85763bfc75282951e8138e681b8e38951f2c9c9e28a8e9cab395420d842d2039395674a84151d4138e67828e39052e3952782c2a31e0949c603190a8a2e315ec3004f838b064a0a7b0c1e90a0920c641887e482e315e402081709e073c0c7d74f09886210dc7db4f039e26094c7a84233a4ca08ca294c5291ef93bfe15d8f8294a7038c088459b8b36091250dca53143539065718afb064e289a42cc85924cd384616b91049597166c56545299e060a7471b42338cea08ca15dc2bb052e45c215dce41053a3c22119ce110466171c294871d0e2e1c8490a927f1bea083408882bb01c24a52708c23327aa19d47088eff0a5208cc2e38f6124e14f0e14f8e5ca4e303cc7918e0d1fc2442c7e38599089e019c97d510b8ae601648474f7d9e5e3a0c14a8f7ca11b40fc14b90409ec33bfc796cddf1fc13c1614e82a51e09377e706825f1e4537166e2829d0546377a77fc529041a49c49a24efb95c62b1c1b78a8a9c9f452c42cc8592785303604c8c0c9c5f442c3284e118a52044a6fbce4504a2393a6e7c5832689370e6e182531b9d2c0672282591c5d2b965148b01064e2b926f9c25b1bdd08c6118918b23a937a60198077211a08a26eecefb1be637a46ee82571bc537ce6f9825d049e37da6f9cdf31c213bee77d826104aa096c77f4efb9ec23bec12c8f2c9ec3097c1288f609e8b15d42b88f44a70b15cc2bb857920514ace18282f0a52b166c1234df384a637ca929c58d04a64a52868c25125b5421e21593849ec7012425993a09beb3d8c7058df51bc13d8e7b190d11df13d8e12f82511eb93cc692990871c1609746f04efd9e2e4acc78a4e1582da3b32164c013059137d612f82531bdd379677e8e151bca094c6fa4efd9ec63cc412c8efc9ec7094412f8f62a7d338346f082971bf14f9e33a85c4a77f37bc6f0824f1bfd4d2623980e5041a045a55ecfd7052e3dca294d3bf0a524d0c9cb8abd26914f968d98be8a6934d249df86750cfa1c5c99f8f790dfa44d29f1c5910af6170a9f0cfc508863f329efc25f211d4f769a891e3022e233c03353db95de2be42308af0a7b32f2c1928b9aa7af19ec3368a44a7ab2bbc57c85ef158d4f4e5cd832314c12e2e5c58b3104f62d726f5c5250a7d)))) (q (q (q (ReplayFast.packedGroup 6 0x7847fd8505096a1862229c6e107fe088c3a4873b0e8a1d04229852f0d0231842c2857d2912186429087e5184e322c61547e598c21864278870b03b6075c383852f290a1f942f5842b15762eec6bc837309420692370c3ff04461cec3a2874108a61c5422f94870d024ad463086e117c22fcc5e5898b17ed1b8622982230e761d0422f83ff0e2a521c340874518c24ad43a4870b03b6075c383886f0dc2450430c8a128dc315f4630870b03b6075c383850b0a42284ca4486e117c62e7c5068aa094272a745cd8bcd14c21fec5e14a0d86e62832437c45304461cec3a0845f07fe1c54a4386810e921d142be8c61256a4a34a44861909e241a43708b7906362e7a1ffc22307fe284c296874914d20c9c5d143af84160eba1ffd48104461d142968bed04461d2450984530a5a2e8c1ff85850b0215f44318d8319d221bc6df85a91a05218e38681d70e0e18a443143ff88a6088c39d8a130d3e1a0424d852d08be2fc43a28717178e4eaca3c85eb07fe116410685bf254214ec6df84bb0b52360c6818ce89427088c296874117dd2846106853a941b1b7c8ca83a888a7088c3a084530cde51ea29bd34f09a9114e111845f0e26196422984d98a0a078429d44538cde136411186f30a1619642aa85630e2e076c383852f08be1d143a485210bfa114c22a845b01ca14dc5068bbb18162aeca3e8a10941b1c2c0eb87070a5e28345588bad06e60eac8ca90d6941b14bc23385eb1b42283229bca131856119c6074453844614dc26c86590aba1c6438b871308be114c22c84f9282a07d26d0c7e51b6e41342508cc089b3088c379850b0cb215542ae87170e261c5438581d708be13642298459256a1d043a287490a424a842df86e117862f7c5508be3173e3684a3546e1a56a1f949e78da1262d136626c845a8447410407991830a16117c859916104461474a10947e8447117c8b090b32082460c28582230a5a2a845ee8b9f0a3e2f0c5f184670dc141068c1852d08be410428e913114054106111845f226227fa645cda10fc930be19690c8931752242f587e493030644369835a8447088c4c0845f23b61c2c0ed81d70e0e14bc85985390a3e2e845518a6717d61fee1b987fa93035204111c22303ca4bd24b9c42d1915218e1d688630d4925862ac856b0d01186630c8d7b085636ea3fdc51723d6453a30cc429085e360a228c57d0d010ffe30e83ed08b5088e22f822312c21c841ff8659260213521ffc721163a186424d931308a20ffc2c283df002a41021ffc6150a5a25cc83985810afa522443783ff0ff62fb24b0c22308be116422d854f07da126c95a89610bce14b422f913120be51e24b9c52d130125861e3886f0b02175ca0c486f8936360c255849f1982440c6db4469878e1604a3442238936117c234845908b60f1c20383ed20ce0f5c43782230a9e15b468a870b03ae117c21490b30a72458428f896111ce51ac4c5454fa21219642a7422388d2117c22c906710de10ac111486f88be116c1f68459080e0f1c93789730ada21bc2a7c65503e21352111c45908b6126c1eb83ed078e30bc884886f15d6086c108821f1a0233bc6678d35052e173c2bb82231af2132c27e8726844730bc884849b0a5a14bc1e0849d0ca6048c6bd848509ee20743a887270f2a153c347858d0d0235fc11193e2a0cf126c22f85850b0215f432087e520ce35fc314853909e229ac9aa9318a0cf16142c087e50afa117c21594490c5214e4278849f1b651f966c1849f094e36dc2788dba88d3117c83387e508d249be27885389b4310ac3fdc6291afd1f9622f90670cb21c8458e86190c3a49bc2b644698b0a15f4a44948b07fe35cc6bf862908d10ffe1ff83fd1b42335c31487e487ff1fb43f087fb101e0ffc8ea8ce4a917160469754898b021614a41d4891b4a10546c150678e42520c26a845120cd49be30a87210936117c00a897307be14e489891610a82147c9d481e3269a135c2288e5490df1b2c39384590d26101c2b646e18e16076c383837324de1dfc43786e10bce417c5ef5489883210ac6b954878a3a482c0f1853a87232f8c1c88bc2a90b14bc5ed533b831600aa247c48f0d264cea833c1e903de419c284445383d6114c284548389a613440f7872108b54d569f9868f26a95066a0c856ca90314b42978be4a8431ceca10547f8a5a076c3838ba317e22f1c5528a0328fb0dcc05a8290a8f714b45ee8bef09c229a2a3ccbed28f22f1a9d5c5310a5a4eac5e98bc701ca51e62338a02a75714b45f644d983de13628c0c1912301481639d851f27564812365c6cb0d9e15b2a3bc61508b151d6072845aa8e701341ef52d1a5a20f92a38c015004e054a9b6c01126d951be2c986930ad9000e298852d0005306e298852f183651b63a08538a8d70dcc8cc54698bae15b2a33c5310a5a02642e88404a8cb0e0462844698a6210641fe846928c7203c3fd546180c6022aa24c53128911fc6290914087ff14c4215862908d1000e3f8874d0ffa1f841ff800307a15146298852d28a1517e259910286ef12cc1bb545da1ca0f4a111c24d0445516e050802aa8b34dfc08493aca8af027c01554558a5e05b425084e5289e205440f43fd8a6214b42e683fca57714c429792baa8a7208c2725451812a0ffaa27c52d0a5e047c23f544d8e9a4a4aa25c7450a7151265e48bc1288f) (ReplayFast.packedGroup 6 0x1d14897431385ae0c4a79ac36724e538fe97a8e3f00763cd297ac03900823a32968c6e70bf949c630a9270a58308349f952778ba61754393526f841a142c29d5251a6fe4caa8d8c5792361438e871856d0bb24142923c5d30bb2451a8f9c0bb1acd47c68fd938123e13ffe20f8ffea3e3192c15f51eb8e8245827a2c4ab08f53cee32c84969e734e147a28f3b0ade3ce28edc6670ce215b28d8c04124ee0f4a8c1c71509a9453e1068114a29b47ec3254ea7893e3a9a8a0c28d051217841ad51238b3a1a3c1fb5119885a00ec1e85117843a018c1e2804328ad43a61c390e8a207039406f840ea1af15c42c687ce9b7b16046de50cd8e2a1c84324447b8af211ea833c6f91ff5416e3a0868f0d69413e07182c2a0831a3c26a44ef88c213ba812d1d108e2079422c85d720bd214639c91148db71b6c428862c9cfb44640a0429b86c2445c14d486b90d63c8c14f8e729cf72b1c4f780731475058e34d81629803015c6004077894201da600c25525811dd699089ee8b6f12c473d454d8bbe13dc20844818b6e1a2a226d4530fe50296052844d08190fa62ae85550b7d0f0627b93f885a30924827806520a104fe16884490f6e003c0088c0107e501de0b6811f078200dc02c84c7090215342a483e90fee1dd43af800d027e02c403b448182da047c01b8059098e120473e881c9fe711241f94ef380b2131c968847e9d63004c1ec4e7d8eea1d7c09f80b500ed0b2e16587929cf7196427884969be70d948a64da1863221626b3c51123e1350614480e926cd345e0e592a5038d32fe2bd863b0bf9328627891d8993315742aa85c48cbf197c16e4c8b8e5a345a63dc5550bf9319e2c08600985702ec148434982f20d22613c421079d04060509071219903ee07d81d50201308e0f4835a90371cbc0bd851105211e9e20f881a8e871e9c3d643b18e860cec1d84c1f8416496260ec0ef17ff198497b4bbd85122e5e05193789693093c1288dfe92cf37cc7a749658d221ad2462c96712ca00aa461c8c5118600aa591c431085e3a52540c123288529fe2eb8410948316d42dd856c812f025c63349618ace156430248cf919e39e473e84151cf5233e4678ff508363fca467c42d27751fc62b085590b7d1ca62158a7e8a6f450439481c104121fc42a087150e3214dc5de8bfe90e321c45a48367164521c61b88363172d1ca63f891410a4e08242a087150a6e2ffc58e87190e52142c859926527e6458c438934f12c2307a313ca810c4d21c630184ed163a135426b8063183a07d446780df0206038c20681c71caa0d846108c23164e2d145a48b430d761b7c43882eb0fba49445208c7e9847180c77f83810511308610e8eff1229307e08180bf036642bc8554c1d82664dd48e64bbd835e4d3c26a8bbd0ad6517a5decb1d09aa07d4095924e94b70c9452d4a87950e0c8c5de484987f621222e0c55b0aa6170260dc5670ab217f260cc5650aae17f2609c55b248d303e5e28bcb09b62f0a29bc0c1274608243f891410a4e150438a80c117fe303c00990830aba125c29b4c0fa69e135a5ffc20927e645042938be8977746cc96e930697730e843a28bb78c2e1c9a5d6c5bd0e7e0cdc35a4bab8d220c3a16cc2d906152d1e2bf9122957747340e34ab9948a190a55bcb19164e0c6c5a34aad8b1a16b2540c3a3148129fe1e58877085a10a47544a139de612ac2509024941b4fb4712819d1cc5269622184c717a1268604f92069317027c4b9c049197d231e020803f1d6121be2c192a08b0f15cc12f8d412362161a418c187041214840e547fb8d1e134230cca450c911366172907487ff16541f7422388be088c1ff84d90a0b279c2c2853b0a7207843a085050cb212d434044d984460ffc28e92b487ff088c1ff848f89764ad2111c2230a6214b42478bd287ff14c4111852d08be42cc5dc870b03ae1c1c8a0853915022adc3a087450e76308460f8c23064e0dcc1ff448f891e088c2988bc10b02154c1119489204220c2247c45f0fe2088c385853103b6075c383852f091e15744b98a9f08be279c85982230e1614c40ed81d70e0e13642438bcf17b22e743fd8a6289b3117c4f390b304461c2c29881db03ae1c1c2978bb7183a29fc1b987fb1826147429c8c1b0e8a0c9c1ff8c18891f117c3f889e72166088c385853103b6075c383852f0c32195c32c848f176e2ad4437851d09b121be60e8a0d1825123e111848e8c33117c4f390b304461c2c29881db03ae1c1c297886f041225cc30c89a5135e23b44638969090e1fec4d0461988be14bc38381d703b614c4385822312e60f2443781e113ce1b2c2b6898b0a3a121c229861917f5279e39d851f0a71262e22f852f0e0e075c0ed85310e16088c4b9886f03ce42cc34087410a7213c44c589e72906174c393868f18262edc60e8a0d8ff629fa4f3cbab17fe29c43fd8bf893171d04104820d03ce088c298852f156a279c556868f08ce1c9c3088ab892e721bc10481e1216625cc282851d0d024d546098bb7183a29fc3fd8ab48a0b1414389853892e7147c82d486f8a8214ec9f986f30a3a1a02418c83112e6360a0c7c18f2675218e021945a906310cc2158c7a8fcb20c428d46e19ace357c2568ca088a71b2c2348506844714bc370822317890ffe4318c990751088e1ff82230e761d14389845f08a614748f9853b080e)) (q (ReplayFast.packedGroup 6 0x149428e8527018a4c344bc89831832035c4c343a983fa1cd44b740d787f6035c3df4397866a22844bf401f878e0f2423c83fb003e12ac7764335866a06541d943799e2229247c94335a686003210cc0e508b903be1468efe81b71cd431840d78bd6263200fc3c3078a0f1c1e48920801b003406b88a112ea147424d926508aa260c17e897911320fec05a801e81af1f0c4c487411142126c292851d183225d44c1898d130e0bf42f587bf07f625e4077930d126a213c44c401f878a0f1c1e48e97098e3a72006c97512fe0ecc4bf80d7003e0b141bc892909d625fc00f82c501ae0de44948b1d0e2a0f141e484d303c615040aa89492656142c06d821903f2117c1cb83b907860f1c1fd8e3f001a20ac41788090fba46e419a8321075224d219ac9d1127e272c8ab837306690de61e28b1d0e420f1c1e484d303de11740f4871b0a1225241cb86832656142c46a88d11192234c398860b105222ec1ad836122ae1bf446c40d7878a25fc58e8721078e0f2426981ef08ba07a438d850912920e5c0f181550e2a4cac1bc801f0a160ecc2a0926508be264c3bc88cb11a22324440852503f6035a3bcc97f078a0f2426981e313262c7438a854108be499400f83b312920e5c0aa932b06f2142c0fc80db0432035c275c52512f908661e283c909a607a41e38b1d0e3614244c140d787860f1c1fd8e3f01ad036e1e28b1d0e420f1c1e484d303de11744bc40d782f614b41dc800d105620bc40487dd0ef246e4069888d115222441d4400d82f6086442984eb0e12048c942880d103a035c06d800c8767264c17ec2fd12f9007e00f897f0766230a463c4db12f9230e17e88a1914223023dfc3c5078e0f243df48a189ba25f23dfd02f098e40aa1d9c3b30f7e1f0e26f88c08f7f007c4bf43b3803e231c1e387bf137e1d041d989b30a4a14744ca89c113761f0c46189a707f6455c74389bd016a499445048c381de4c3422a893b1142213c4de47c386e624f21d9c7c3076624f23e1c3c3126224dc7f282e71dbd1efe46387bf0f86230c4b1898906e60d940ca83c7079219d448d895e9187432419d89b909ba23523e1c7bf118e14943e1833512c643243a4820f11860cec4ce893f236e42ec4e5884f1151230e19d89d08f870dcc4c647bf918e1efc3e188c3084224e433c899c927b0ec44b14939918624dc79f87be926f0f24498849f1fce0b9c770493187860f2425084ab2015248680d84c7202d23a614f92be91870f0c1e283c92016131c80447c3878a0f2474284c71d1113261c984c90fb646923dfc3c5078e0f2480784c720210ece1b78920803f007c9958988803f231c99585690aae24e400f868105fb149c474401f963a1c541e283c909a6078c341837926560ecc0aa894905fa1efc3e987c303d20f1c38d850903de1c8449883c5078e1174014801f004a005c4618997132207e40bd83a91a0e24da49cc525133524c658e8715078a0f2426981e30a82117c341837926560ecc0aa894905fa1efc3e987c310161f440f783c70e4211740f4871b0a12142c49888d111b2268c4644931878a0f1c22e83c90a1207e41d4893912624bf48638962926326c48dd89c887530cd497e83a906de24c249cc941127224f44d1c3fb211525261e283c906f225221d9c3150765266e4be8993918224a699584e113111b7e35d872f0dbd249605a91ca923b096c23d429181660a42463c91d05de0bac17283c31f0e24944638ebf078e047c4948f251c6a3c9c6b690cf184d24a62bc8ad902de3e12492c3c91f1524761e4891d093e12ac17782e51da924761e183c905de0b9476984a11fd1065e0208579083a065c66648b78af24c123cfc69106190b56091834505aa1e7c86944858a5e14b424243b3876622da1e6c5790799246e8c0852a922f009400b8c4c91fb08cc8a348f985ae0c34185871b184523de3488bac91df15e411248dda0fe0f4a458c0af110b179c8464455878a0f1c30a847108a90cd619a81d112c50cd64b183351109222e0618efe910b221498e88e8910b4d8c44280ef116207fc48d88ef11fa23dc396924311ba01cc48b888b067623e2458c8b112370e1c8634917a1d223a2445c0d308ca182c2d490ee866b258c4458885123a0cd405a8916866b03bc48d80d3126207ec19a892908ca182c6458916923b0cd40ca8025002e030c2ab85650bfe009477f936b051d222e4b1888b269d22b6580825f1bed222e0ca888501de009400b8335018a149428f85570aca0f0c1e383c90c02222c48d8925123a4cec48b488b8a4a147c1e183c7079202cc44589c5135a266c4db83fb1d19222e05985250a3e07ec2858029003e009400b888b0bde264c4cb899102f6034c23280fd0eca1df48ee88c291170f0c1e48e9511163a9c4c9488b87863a541e38ea107923a9c4da83fb134522163a4833511164444442488ba18e222c1c488ac9117009400b81950186222c86385570aca1b542ff837d004a15941478efea69f37ec4b1473d87121cf20a8c3c30792054426143b58e260ed28fec52123f94cee1fd80b51d1b3a7424f8e8c81df18841e283c701de11720e5c1e903c6072a995c68f16394c4e30a8454a3fb061c8fe4f3f8842264a55cc5510aba16c455c4181830205240e54e3b9c763cfa97ac72709fa4bd237bc6f70dda1c9a97bc58121c54bd63308496a4e7) (ReplayFast.packedGroup 6 0x3484c49b5801a44324d9c00d148921ee006887a9363003485a49ad801a2932362c00d0d89269e006904a8c0f003430349a3801a4112015c00d005515b6006856c933b4654371499b871224ba45ac56b0ab2159c2b088b4932f087c10d83310f3d14a610e8528879f00ec1e749958d1e20f24c9c71d0c91264639691a6931b080c1d648bb8e5e22ea1dac3730769206e3978f3481b7183406d472986e6206a080c47302011a4e22f8728877f1a4c1df48ef808223ba16cd0811989056e0ad82d8931311c4a1b4987870638424c1c223196125fe1118d2292fb088c6ba4979844631524bac2231b55259e1118da892c7088c6a8495f8446342a4adc22319b125561118c809287088c6d6493f8446366a49ec2231b4d12261118d88877f15742444217842e0efa495c25f2215245e18c927a87670ecc77c8f1104aa3782489cabd1e3523861c3890e91a712ac73e48cb82fa483a457c21d1e011b7e72882931c6511d603980f8855b0ab48a28912855b11d4156894311bd11d610f821d1226441415688e3113215642b384750dbe23948e788df272e180471c827b127d1b7e10f821d122644144654475843e08744899105055a11d446588e488eb0ab4441821f043a244c88288e31132086c8648c2f0672502447088af12be236a1efc5590ac2170a156c2ad043e087448991050046005486383df1112234c48b43df922615640118567002a4e5c36f891527462464207892b26d249ac23a83df0df23952495c915043e08744899105121a22642ac85670c02249c4b7846112461e0628787808dbf244c9cb90c7043e0874882893d129e232c36f42ada18e0ab23abc21f04362554485816312f10ab64b3896301e6008c00a8757018624ac4ba82ad121625560ab88b2855b259c4aa81790eae22644b181fb01a203cc1cc821f0046086c00a80c31216245405a8e751c9a31dc17a82ac92ab03cc0118015018625d23abc96712c607ec079821f043a244c88288990046086c00a81630186256c4be87570a5e33f44aa827b123d25f6495897512f3247c0ac88b292eb07ec44c80d1043a02cc71c92129257244c10f821d220a24aa4adc913043e0874882817912571b7c4864757913203441cc821f04361d5c0ef87d30f6250141d287050e660c54159879f12b609ec495496f8e7646a24b3c0f3043e08744899105129e008c00a80c3127a243a4b1d0c712c60d941b4890e92c7087c10e8913220a431c465894e92bf08b4039895f068a37c24afc8990436087411680731bd925264a7817911c9250e9cb86de928302d448a493f843a4f0c786493d86d21b7a489c913043a25847bc493b8fb60e92156c2ad074924e64a1893312b524de3979405234a220a489c56b0ab2159c2b08912926b1d1484b4933843e086c19b879e92630fec48c492988c6267a492c50f133d24860fe91989237238c05988929193031c4b088c8917f225c03988be922f030c36f488b8046087400a888a91e317fc77f48d9865e0c2a46ac0d32839234e44a889306ca220a468c60b10b12336100832308a922b600a8023018615ac2ac85670ac2225c4738903122602cc45648cb9196237c1b2890c91970d8c1b788e2919308741d448c781a61b92456c21b115a370c6e048c38e2644ba460c559002a147c3638e9f278a140245dc367280922a6230846711392286191941e913324cc19fd32f24ea086c8fd821d203e0af40f28717067d2246296817b03f62492446c5670ab2180410e80c71dfd22060b68c8c8dbf087490f43b58a221b7a1acc72d0bda1b720bac1ff00e605d21abc35703c20ed41ac455792c23bfa0c8c1910aad20be10f821d07064412415c20d10e520a6414849f09423b62414cedb09563fda372c73328391b8e37287030dc518b613d860d225a18b2406d14d247520261ad83570bc2356a3eec60b08a91f0e0e080a122f91efe31a863d22111ece2bc85711e411d5601f87548ef3094c6464755990e0f4a341c72f18e60e9a2b4c2930ea9105e2b484171f9610547dd45699f923f4c20e8fb68acb003436686d12879157e50690f48aaf087c10e86d306bd13ae0fe81fb112911e67348fb508723f3a22ac73519050f26233846113b90f1e2bd85fc878b1f641d243c381660ee613d8e5087672d244b343a99b8a1eca157c39302f60aba188c69106210e5e7ef87a71f950cd60bd850f06de30aa17ec1ef08b9065e7b48f11052e3e820a9cf691e220a5473041518e8e42c200bc22b224900361e283c9001a005c58e802989a61c549d840259de23ba42509022802f00342b485570aca157c01288cd002e47d40a889bf09c226ca00bc00d004a37ec4b185650abe155c2b488cd07860f1c1e488f1002e126c2618679137e19f417682ef05ce0c9c4e083731fd63fb47f18ff11e52065c7f74017804a23c42b2855f0aae15a4466800d00520f0c00b83c91366054c09d8ef11dd2035e24e8ee6804b009433c88a0804b230426f8988803f16f4139400d801a035c9328455066a25fc0128017122e03140ca91fd130625d417e801f12f1035e4ba833512fe035c1cb85251832126c012800d002e0ee406283b3015e142c4c3898d05fa17ac3df83a907f6258c96289788773035c2b485570a4e451434043b381ae0cd44bf89830a3a0e5e463898881af25d419a897f001a009400b8741072e))) (q (q (ReplayFast.packedGroup 6 0x238415640c7912e155c36a80c70eae1d1c427838b08ce0aea427c961055a15640118567002a1edc72a84110322468c1c747478daa2584013884f0e8e417a427c2ad11320e2c4278467070e21e23abc6d512c2031c610455788be009c2ab847107160ab43ab8879070e0aee44c860d055a0d84446890f0576245243cc2ad0a7e0df443c47578eae226243cc89911be454c471453f911a243c48a853f11bd155e36a821d1112031c2ab481b803a005447f8879010a206c464487991fe221c44c82ad0046087400a882f071a240406183c311b5206e45f89028f5b10ec7df453f8e6a0ab41b0889908ce02d48bf44138bfe222a1dbc8b300e623fa1c5c88d124d083e2f58858804f009c1c5820f112e26ac2318998804f0edc44c889701a2083c1568023002a104c417838d0186009c476896912a624640fd80b304f6484c0118567043a103c4c784191cb1009e0118015112e083c013801d08c624544a888c5112e083c22f8203055a0d8444c853f04f61c0c64487ad0f92464490e817913ce23ca209c3b7112e083c15684130702206c44c8897041e117c43c896912a6246445d87d30f8e48748d189a890f3225c1078027003a008c00a8463118a254448a82030e5e14fa40dc929135d104e20983b7912e0ab40118015070e0df406183b7055a0e240118387002a030c44b820f08c61b064b08c20876f0edc4a9453f855a0d8444c827b190a0eaa1c5c20f1152226c232898e857717aca03420f8716083c15d86c10a7e2464497890f1036245229fc62511190e2e15d820f0a7e0ab41c386250ab2008c2b3821d002a030c47888de85772264360820f0a7e0ab41b082bb07160dfc46f88e311964d9447942bb91321b04068820f0c1a0ab41b0821d057625a4a0392791162246215dc8990d820344107853f0c1a0ab41b082bb11ca1cd4a039279280a1f6c4059143084e23aa15dc6d511320344107860d055a0d8410e82bb0e6a501c93c94050bce02bc3ed8eff1016450c21389148d83083c312888d111114fe107853f10f22274449888902f22264156836122a609ec4558c890f5a429c3e487d3069a37cc360889526ca228a43cc53f041e07ec43c889101663132448c879041e2264497884f122921e6107853f10f207ec44c80d1112203f43b190a7218a2294487827b129d22961c482ac912302cc4a048799132034415683610e6a49e461389408a7f2264107853f10f203440ca860d055a0d84011801501862244497837f121e501c93c85e7016a3082448c20f0a7e21e40fd8899032202cc8d08763100a20bc4d789c72376267a43cc195055a0d8444c8023043a0054455837f0186222444a888522ed14fe0c8820f0a7e226410787578c1a034442791f7122914fe39682ad06c2226445188890d7614442f690d510f1148e486819112450ede44c821d11da0f0c48c4385816e267a15dc2ad06c222644b48971070a253c487827b27ee32241fc87ad0a461f2490d896a841f315410782bb139a229447a81fb11320ab41b083b7138606444ac86bd02f2249c0599191264646821dbc8a511ea226406882ad06c205ec35d8511076e25b43978c27124d0ede156836111320df449389590166464484f87cc8577083c4528c5511ea07ec4d582ad1132249c05991a10ec6429c644827b07062562107cc55041e08744488023002a030c1db82bb11be222448a80b51cd50ede4488023002a030c3a282ad1132087c013801d0ace08742f386ef0dfe103c29f83b7240a07dc0f0835f0eae22b44c7889b11d623144a880dd0166484a456c899115a220c44e88931d1e2252456c2ad06c2226410e80b71cb609ec4a9894f1846255a3abc8990732222446f8915124603443ab4891915a241400a85590f6e008c06188c08eaf1d5c44848c18ace008c207821d1dfe308423c891911820fec4914905803a086c00a863b010e09c2456c899115a0344a0482ad00460054061891111b6241447f81fb016603f43b190a7191209ec1c189009223086c10e8df5205a18ec77f8910915b502410d821d110e37d4816863b27523bfc444420f98aa083c209c2ad0ab2008c2b3821d002a030c1c7819108261edc4b08c211dfe11e44988922841f083c92c932528122d244564c55843a031c62a91450aad315662a8889122a2464487881b228a24ba40dc899055a0d84397917f280a1f6c3ea880b108246ec8dc8923084e10940c8881b121931561c382ac989b22648d091890ed6257442b8878985f01ac8514c2b816a427a613c0b322f5178e4e481c8815702ac2f1828c9847034c10180b723260fec07e870523821d8a60cc60b0bde393a432d22f0221050e39785f106e22192000c0010012050a5d6c04104b6361445b4b498ac215642e24b1d896643ea580c51d0a7a078c9054ad98cb212d487b4abd8b2e086c2be86ad20c644242f0856c957700d494980590fee1d343af884300f613849444ab98062324a2ccc5992821003600690e2949b003497b4a45801a476a520c00d157112060068480941b00345204453801a114a431c00d10c51b2e00686ca93bb0034a37418f801a063a4e8c00d157518660068618829700340a549cb801a42aa4e4c00d23991a2e006868a938b0034a144131801a04c24e0c00d27ad26fe00692ec830700340c149bd801a41ca4ddc00d217126e6006924e936f) (ReplayFast.packedGroup 6 0x195c31b863f0e4d0ed69fe8680871712ec87e4387985e0fca1c2c0ab22a10d2e2a38400845b08b49fa43478aba15542e142fb806609446a642f98ebe2ae210fcd55043d0bde151843914910b5625d84ec858f00cc02b825100f50aee3f6881509050ad62cb85c2843f131c84840d581aa2aaa108c8b70af2462c98741a18ca60a4c16a40898086358404441918ac61554300417d801e3582011c0590045059e06991b482ab18841d08c1c81b3147c7bf40d5a73e2a5a063ca4f142a0d9c50b40c385d6136205cc4612825021633b86690ad9009e96e91b28047131c0b6811f09ca207c3a6881525ad007e16e82df18a1007606a80b9004e007405780b70d81007600e80d5018e007c15680230436087400a88b90702030c7198e4b049e0bac0a9401d81aa007c05c8027049a007400a8073010a232206ac0c7004e0ab41b0892f121a148c1c0837d11be243c49b87d510820ed2063c01f113202e41268023043a0054063819501860f0c1db8899003e0054126801d0436035411680d881ab087444c801f0172031c0118015032a030c1e182ad004e0d0c1c7824d003a086c485832d010a4efa063c01f113202e4126801d043a00540aa80d502ce09ec06341678576237a06ac01f017203540aac899043a01cc0aa8251223a22d20aac899043608747a3827b1169035600f824d003a086c00a80d501b302146f740d5803e093400e801501aa02146f040d5803e226405c8203049a0ab41b0821f003a087400a824f074a1f6c0428df91bfa09ec1a380d4817302e401388ab055a0d8444c8023043a0054444827b112606441c0837d1146220c06188950d76144444289208173007c126801d0436087400a80d8804f009c00f824d055a226400e821b043a0054417838d11be05544714027803e0ab41b08023043600540ca8389105e030c275802702f22524449890d123602e49088e4b0ed2093c1e24027803e093444c801d0436087400a882f004e2224449815584f603667a38f0104a2031e0428df8804f1b541568389105e009c3b58023032a0054061801f1132086c10e80d101720f0c4a080c681ab2264068876b0732087c10d822d04a222d448580ff02c6088c900891e818f38cc8b68e4a817322640688023032a0054061801f0436243448d921110ea094472540278046065400a80c3003e0ab41b0889904361f6c01380d10172484405987571c96253c12783a481730ab41b0838b226622d2013c7db0f9a0ab41b088991112225405c8892803f0ab41b08899018e007c4558389105e0e3444a8893110622240fe8179004e1f343ed80b9a26e4642013c01f018e22ac4178893043e086c3bf80b9004e0b1c4478163132e227c43f84df114d02e600f80c71156222444c882f112609ec10f821d1ecd009e108801f018e22ac1568889071a220c10e821f06c221f4011801501860e2444a81fd113220bc449827b02f2009c06c80d502aa059c05c87530f761e643a5878b043605f40d090850a8a0b4c15a8f7d05ea3d3215ac01f055a031c37d88aa8343007c06388ab11122264417889304f622ba0bec21b043a179c1518ef70a520bd4166823482cf38c472981a1027200f408e93d90e9639743c593b882ab0bac1564027803e0ab406388ab071222241c68883105e224c0bc889904f622540fe881b06c20e643ab8027062a0cbc1d2887f111e1f4c0ab90a703be1c3c1594027803e0ab406388ab071a220c417889302f20e244448757113209ec44a81fd0732087c10d821d004e223c0aa8f4919f23dec17c81de82ab22641cc821b043a05540ef82fb05ee3d2a0aac21b043a33ac17a8cfa804f007c15680c711560e34441882f112605e41c488890eae22540fe88990732087c10d81630616227c0aa852f03bd007e156801f071a239c40d80c7055a007c1c4882f071a008c00a80c3070a05f444c80d106c215ac2ac85670ac20e1c4868179004e1ec43e687db280a0e9438187050e660d2c15a892d05ea24cc4854027905e24340bc82ad07120e340be8023002a030c01381670a7e249a0b3c47112821dac3bf889901a20ab41b08399034203e44aa81df02ce22ca1c3c81b018e0ab400f8389105e0e34011801501860e140be889901660e1c20987db0ed60ee48f4817b08be279c4ab4413855a0d84a0283a50e6624e418c88b8877302cc44c80d1055a0d841cc877f0ed6068443a91e90446077c0b388b8870f02cc156801f071a008c00a80c3113208741dc438582fa22640688399043e086c10e838b129223944a780b304f61d5c6358e531c92077c17d815511b225120bec20303f6239200fc0c7055a007c10181fb12e20e1c47d401f818e24bc40d82ad0ab2159c0be895d03220e041be8413138e23ec0bd892f016625c444c80d1055a0d842ab887500de007c3ed877f0709007e1568361043650141d28733062a007c4e74557938e23ec0bd892f01660ab41b087650efa0e1649281a682fb031c497889901a2206c01382ad04f6155c0bc817d11f6271c1c38971109e0e143b18769214e1f641598705284d213e446892e870b468c44c845f070a46822abc89904f603441568361043a1d5c2ab870b12be47bc23889cc8aaf22641cc821f0436077c0aa855711b225323abc89904f60ab41b087b10f9a1d1e15987092321155e0ab88d687170ab44cd890e8577)) (q (ReplayFast.packedGroup 6 0x3f5a573c433085a3efa56acad51f312b6e5fb8a6f064e2ea256acfa108563e4a516c66109a9266e4cd8a2c958316c4042424f8252093c6624a4b9a5a10e4636431786460c5c5254a93855a26e2544ce0f0872384a4d4c9a914bd237e46f8a348c0f181c26a4a7986ca2e52520c7391482190c3088a4494b329646e6841f1ba1296621c84211c3d293e7048f5b04a23c7a523c4c3246e12624dac5fb0e7226d436291bc946f26cc3934a1d8f1e497c8bc495192a24c1a50ac10f020e07d234bc6970e4d166e30b859a941b1a2c3738726815302a420649cfa07a091a4e6c0bf018200aa4e5c323062e28da4e4c149029a00aa4e3cb3d06e62a324e1cb25064628ea4dfc733074d095609489bf04aa093c61b49bf825231141288cc692c327244b04641958a287c18c8ac082c704a487f4027804e058a194c7130e3a1902192c32914ae0c9453649b79ed63e8c7d48f511f4a17447d340ad83d202b44d349af86c60dbc549499f8d52267a4d5c5810d01025e04b80908e23037438849a995da0c745ba499fa4ee02124cdcae706322b521afcad302a50d461c7835106bd2666884868093270e3c84a852a931f011ca3049719e363d641278f9892db399478a82951ed901d6019807492d715cc8684969871e0d7e16b835e910745a477c4811a23210b440848458ae600cc422425984b2220a4b0c189071d15762a8855d0d01211612f90f088db1064221846d28c63032194c32906462e9a2e8c4150133174404c8443108a32aa4afd3d315dd25767c88f1105423e824acc73f1482190c308808491e323c414649578cf24ad24aacc6d1a5a0a8c662495382c62546a1691b285370a6c782494fa06a3efa4a6cf131f5e097c70049498b261a72045d0af01152516a19828a9283031c50e4925924a2ea41b58b84924b0dc41b18b94863724945368a470636295a49cccf70526331236fd21f05331b7c14f82991e0124a694d89288307043c08582ad03062a2249bcf911cc20a7c78849338bf217ec362869492630c840a9492f90d63c4c73182a31f611bbe37785d50c0905963478164925b498441e4925924a2db2494ccf7244231b2493c547085a1054734492586320c9c5be4923807e3aba490d38d14c5247e70a8e08917b29bc52b8a190e5229a2190ca79064222f452c432186422ec2465c1091195246e0b781731ba90d4e9bf8d80858707bc18182c2814f029c1a945e58bca15b216fc2df071d1dbe2bd943b0b8a1dbc30248cb8206415c4d146cd86be1b344654919a4ee18020a3c16b028d244615c826c921f1b343688a0c921b165482e490b8e4607c426b484f84de0184137883d0e46213a2ffd2770bfd241605f89ca86ab17841aa49018da64b8247fd37f01950d561aa828a91f7198487b48f783ce07cc08848f58e26264a479d03d0485064e475937f032523c62a987b691db43fca1a48e38b56079447148eb821a04140fa48e5865e09da471c8070ab650d2470c57320c91a5634a872686a31c6c1a8830e8493019412448d3807e234a46fc31915b5236e87f824885bf0b7c1af4697a37a1a5c2b648d98b061c7a46bca57173e13845d348cb8da215b216dc2db06be1b4c2494557a46e43da190c557064123267758eee8d3338a4716841f1c550c861908b6e8b3316641f946958d321a542b648c58d96063e0c785069183177c39348bf8096492245dc6a90d5e1c9a45cc6990d2a22d62ec856c916734c41c1860281e3045c0f993dc8147028c07848b18c0e4402361c6050d8615b2457c0bb016e2792456c0b3152d198e9658662915749dc37b86049153485458448a78c963952452c9b90221228e115812903ea269ca1a489f89be2e9a443c89d110e2a5a44ec37106de2aaa3aac1bd036607d217cc4ab02da33b43aa87eb00120be244bc09f112e45f23adc16d0fbe1d6c03e489b954e0dbc5d241318e3a0ab40218109010226fc098835a912f027c75181b500d226da44ac58126ad224e2c08605105f17ec39c87bf0dce20ba448c5830c091f3e2c587ce911f1bc4884488da48e1802445d0af010d22261388afe910f0dd45d447cf8ae21f3a442c2710bd2092a441c0570b1a336a43fcb5714860c9c5b2487d882a05c243cc73f2596192243ac57b18b616fa427c5bd0e7e436447b9376905f43fc2b6481b907a160434547b18f62391c2b78e448f6315cc2bb8eaa806f00dc3d8881a806f3c6478f8f1d006e38ca40dcfdf1f9e39cc01b8fda8f6315dc151928f023e39b213ac2751fad1e6605481f48edf1bbc8d547579e3639ac14f8fa88ea7079c0f981148a031b2c28047058e2a1c8432344c7823e35b42638da30edd1c0e7b78fc68d833c7c7ba82971fbd195e91f8fa081df03bc31341ab8b9a06aa2b2ce6b1e360a547b9418d831a159474c82951f01159614b82a31cad0aee1ce85650e4d00de08f819b006e0aec65b418d9c7a3cf414e8f06831306340c4802a8ad743049e392a28acf15ec950453b8a7614e40f192688ac312d495a455786320c9c5c1455598f248ba2a3ce651f6e106c7da453f9d3614a69c18fcf082a3efa291c60d27790a0e141818d233e4142275c73b230d136626584f309ea1c9c617844e8907097c23d44138af2444a200d25d078b4b8c96f43c38e42167486583f287730ee40b9816d1d650ee66f1816f1ba50ede34083b50caa) (ReplayFast.packedGroup 6 0x27942908f9c86b71dbc49b8a330e7a42fc2b288d91e620d6c0a9456582260c947cf8dff1cc23e4c7cc80f70ae227a450385a910210d6e0898565003a33ac1ad8ae50c06119ca1089d499d7160c3a2944b1a6e18623b7ca33126e171c3a2863b0a82079c3b748b9917225a239ed0bf0e7a3cc41778325198f436c513473d8e7a18ec6634a33946642fc1928656946724dc6758a33013e42fc675832512e6436c7988a2699d7171c66dc74524ca4b62519cf311eee4fa4519819699b310747e748d991b21cec37f853893db17b45f149eb95e6336451349d593da27ac27089d499b3138457d4ccd899e155a663d26524fa512a60ec1c1019124de8648937183a331c8648ccd1e6232741928a2715f63c447c984e108f5331e93285c6983b432449b8cc7228a33343018745212e44bc0e08c1c999b4324192895c998f43240648937864a24da519c6a302e628ca65bc0d3238d32c6a158dc88e6f15ec2ec92630d161cdc61191ab1489324e10e8bbf01092b062ec8ac099173c2c721829d1e85321e22d80ed22cd32168d5856c96e715fc5b94c839236436a640c47b1bc10b462cb82d098f70df40e8929898f317740424c779c1a37841518dc698e729ac2d48a6c977f17742f09062977704b416e4b898402499a581d03d22cd167e834901909a2134c2cf92ea848b2eec12192dd048a058482e4ac981c6201a54dcb031591035e54d8b8906da2efa012cef1004a12a406b4b2389be2f1243bcbcd17360dcc54e469390ee1a4c591902708663a42635d277078d0abe0ac82ae95372a5454d4c658de21b9c18b4c5b8e56359a00fcc5b073e0e6c00f8ad31a1d007e62d801f011a042c1cf839b25820d02622cc451f3d316e046801f26620424857810b00864ccc5084883855a06fca3841bb91063d7a0d8c1bb036207d262ad0c1189b499430149199232180a622c6291f4130de1cf831f1a1d25963a0896491932b1c59d85a916711a6634c88c9084e10e47724c238b0249dc9684b159f3a10dc5834a878b1a3d523d6ca871cca1eb47dd4a87950e10d421b8e72950f3f7c21c8e6e9167192c23cc8b308f1296e78991b11f45177e255849f1d9517062ed85df0d6617024c7c597209d255e3398ffa91bf461488448c18bb6230246dcc65256e18748654753a882236a338c67113611cf62e09170814f237c762408b873e1a4493b401f8116255c00f408b811a1cf400f898f011648d4941855300be13b43a989cb1dfe24bc4aa80a71429272e59a8a3b09be2cea3a9c4d309ae12bc38a9134811702348e18753003e011c106808a924f272c52d89271ce5296e21984191cd1272e7358fc9084e3f5a493c41b1f9d1cf67c1801e8d37149c9d946778d2e2fa218ec95f078d090657a8afb09be289a00fc69b14b648cc18e88b308f2007c83b808d021e1cf492c89270482257c239840e848319dc96590d90cf2090239ec01f011a0c74087869b124e1cf483b88b308f2308c77f892f13960c9239ec927003e023418e92330d36180c39e8a87064a225a00fcc3706760cc452d869b116611e4046831d021e3d04919892727461d04206840f0c96007c89a84eb1202177c27c852105be2c5261bc92714b6023418e810f05d624bc611c5c7267e2cec5638b3910e616a42008fe0962b10049518fb095d3271c5924a5b811a0c749198a5b150f11cc3284a5b8d362d6449386958df2180a18ec08d24661a6c2a38ae72746194218bc39f0d290906334831d1dfe24bc0558aeb05de47c458a8241062d0c7618e8741288126a66c79090916722cc8df8e729167107c45946cfa702103c20686cf1175007e207840d0ac6007a46fc4a11f7122ce2138e648c83237c4d4431d863a19021adc8b314620d6c57448b394b62a1a34dc69b008e4a7c6118ce311651a6e61190bf0d35309e33b935a92bf156c2a985c28d37308c34d895f206d2c565b684ab1691272e1be90ea863b272c58a831d1471308e175869b125e2cba3eec2010fb92dc626b84d102ba16da511c0ab1dfd266e511836714690c5e4cd831716e20c745324c0f86e62e12506c73714191a6e34d8675181d30862bd899f8b86156c8b845d38ba645c2357c6af133d1a6e34d808d2182303a60ecdbd05e130667388f21053e3eba583caef179616a45e4435b864e2c1a192c3251c810c4e16b835b0e360c4a48cc5810de22462607c9270c0517467cc8f931e9e3e547b485d11f2d1a6e7c1869a916742a4577469b8d362b944938f9324663c4411889371166054a34dc341124e0234301820d073e1cec4398233226a303c34d86f6981b158c63d4bb1a4ca00744ac4b838e5e235244bcf971cc210847c945ab8b56225a15dc73f05752df61b78c26867f118460c41438a1a050a157c1fd055d003619f800c949b0cfc5264b7584022dd24e8c2ad13a1238e15b88e291634d64458462b8c2218aa43dc33f10f5093e1278d0e8507039c14140d98e760362288c5fb0bf2499400e856c82c708ac0b144c98a22132236dc72d0db50abe29682ae96eb18346d04b6f80325162148c36f052118ae3a290248ba7174c31549c1855a2702493d2650119151e49385471f9210847354b6d9e2a3efc1518e6496933abc76882a31c492bb6576842b1ffd2bb680084152005026678b8f191df23c6c04c8f0095cf2b9c73991391cd52b9e5738fb70872))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e65ef8b9f196602e45e147f594b21fd2675ca8b155216a4553433f95162bc457c8ae31df62b1c19f8aee817302e45e7406d843601b40154cdb96722a345928b0f0eea10048bb4cb397862ccc2f78bde99630b943664c8b9256322a640c71923c92a6e2008fb095234a8c87c877491b32a6c563436991b20da4555836b1521236646c8b3c984f49547d044f988f22cba054c4f90151308e38d8713184526967ec8fc5134a3f3219fc1fd067d2b867df847b1e452a1e1b1837115c122ce4598efe8feb387470c84271b951ece6138fb68c0f1ecc78a85731f7916b630387f5116e1e2c3c6874d0e9e16b47e290911eb91fd65438f208c0f3ecc7a990910fea211c6618fbc891700842458606950f3c5c5438ef898a33c8423d8fbc950f351466142dd85ba1b7a2d6c5ad19862a1a614c9391a21233e4678e64857f32047014249a252092415f4a1783c61a324e9c9d3142d309e2558ec8982f3f5478d825d1f312e660b1824a856f127c75c40f98406452407c40a3856e028a547c5871f3d2a160b682c694fb089c2b98cb2862312ec65d40ad815a0c424e3ca7d150a11944ef4997982e283c2328c2892670e7c4994955932e0212417c5f9105d15562aa817c80471284011479f8c961e7a16dc49505b5053e397814e925324a44aa48e383d6238a4d7c32f003d1a4e2858692916b087445a4985803a49944c24907803a49944834193821a064a427c5bd109d224e10d889292671ce4499482f843620ba451c21b1145131e25084c68263040c09843b78afa0eda264c1fd0991114e2c08452913b22744e342db82660b6a30ec565033e067471345659dae3fc40cd8e7688b326bc54742dd8bb22e648cd428385ba0a0c12543c98792159222bc45908ae18741fa4c0f970e12bc29d4b8789a2134c38a9300964350b48298a5e94b73c0c52d4b1580264c0a208c51d08212bb619e801e95d3235454f4ad78e763dfa569c73b22692b0607192fa80cf4b348938067285a15449794a9989624a9a54ac3390b8d2a2637386f1281d29fe7318fa308423e9a53cc16d143129de29985fe94e347ec827847688bb3034619858108d24d3422e4a5f963641a49664067a24e50b443d8067057928ce71991b11cc90db61b6913f1fa50db67848e65085239aa1a1cf1b1faa097c70340d581aa28cc607834306da035252acba517ea0dcc55340e988b603a453f465f825a197a51ad13508ed28ae7178c688d0718348ba41b9945613520d7c1b9035e07d21b3c3670d0528ce53c8ba8945f1c545174a318402183442c4a2f8e361c8434b4a2d816a03ea320c493230a1902515c71b0e421c8c34b49dd837a06cc928436986d20dd45ca45098d9614224edcb33173e2f0c4ff8be3196e2f3a4d7c9af170e2a624eac4090055270e7d08f931e220bdc730499fa5864a1a4c9cd5b1ef1262e61781f5070e03a401549419cc63ea407b8e00926f0e7447d918087e30ffc870428187de0fc42ad8280915f448c35a48879f26398421b8f9c8eeb221c57443ff915e1dd2076c3ff07ea00640768a7f08b1246e98389ca915b22b44fb4903a67228ea46cca8d06da2c82467c1711c6522e65448dc89023281c19389d8815b07bc056414b83ca052c0e4473d8e7a204421b84392009204674184351cfd1f762f88dd08f3f489462893f88edf09b4026473d9ffa3fe421d8e788e6f29845bb8b9b122e2f2a346c90d0ada277451645f58aee17d411446418cc2124a288d10908a113be2bf9472862f2bb47fe901d1fe9031e063894114be0d9452a40d7952a035a026c31700990d7e2479134809b01347988ac686b7425c0644317a17e013418b835f06b613bc239845f217e168c0268a3b164a2ce43ee8b3089df171c3a0895f217e01349608541003a39ec0f1873d1bfd0d7e932835ba17e013473d8dff062f270c563404d809a0d6c18b85830cf20f5a1a8c58325510c5e1ad804d0e820d444b286b50b020c5c85f8f3112061a2c2ec835e862f0c5c026835b06a21d0435a868d0caa42fc7988aef15c613bc30191450df244d406444ef88be4994238851113d22bc465b8afc862f01341ad83510e821ad4346865512ca42cc96091eb062e00742348ad3119e4384658435186b6308431d804d06b613bc85f92c127e647aca36801d03c2078c0f3835115821cda1a8c6df02a61bfc1a88ad289df15ec18b863b133d0c5e960831686b701341ad8965217e2b4c3a092cb0c863cc43208657032e262c663435b8ede15f42e18597009a1a9c1ad8c27217e13bc32b8ad305ca1e7a277d0bf009a1d042779135038a1bf433c899286b71dbc2be85c30b2e1dbc4af804d184e24bc7bc809f051a47ec827835a8edf01342d8876f19b63bfc4aa8c928edf01342d8892f1ef22cb4649473d95a60c442cb80848c833cc44ae8ad70cea19042f68e0d1f6205cc1b88a248ddf29dc2b2c9db08ca29c2277c0c924fa47d21adc95d0b4601340648f79228a47d42908b2d0382246c1ad83b3146228bc51a8a2909de28aa1adcacb15790c5e8f580c8809b1dbc49b8a33217e30dc1ad85650b0641546e78f310dde005402683d7198e0c7c25d83170df6180a18bc745225e14f4393831703c217e445c456586b61dbc49b8a330e7a42fc1928f9f1bfe39847c9856520fa2c522b2cf931cc24994238942b112e02ec05b843718d2) (ReplayFast.packedGroup 6 0x2adc1bc40e981da03a46344333a4ca007431984810b6624cc31d86390af61b0c30285d70bb2512c19991610a8203240f089690dbe0d448b08680928328bc26846c38baa1b0a376c54713f621dc4a044818c7615ec58c860516021204376944a96332c0431c926524ee50ec35589ae890318e42bd9265003a41ac8d584810b892c0631d863925a501c6004807120c92ba6132801e828f096c0a34a938d62171a0a0c4a9033a0502134c269003d29ce2b9825f14b7016414c4a3da4fa1bfc62648d382da234a2f2c6c50bc923ae37986e922123212328c52f0a5a3022092c26f003d02f609288ea807300e405e8650942f00e40198dc6834f093400f8f3081eb076407a81a6931b1ccc574491b999a07d20e6c1c905d20732184c3090cbd245613b804c856f245425582b6922b3cdc2508eb4911f1ce42be86e70bf218cc4478c84921711c482f4671845604a410d867082cb51040b2486389a2242c39384f317fd215e49a8476906b0224321480d88e2424a107c60b08c2083a315c74523a241243158a170c91201e9ae898c8fe3007c02645d18bae319a27cc01f0225102e00f8116879b0ba4863431f87360e7c18f4321a0c6144218bce231c5a0a5c71040dba6a6036a0adc42d149103be7c983cd1e2103369328400815b499407780ad182645c419040ad803e09ac07784730b7602b43a0929f020e042c106808324ca1b6406688b316da195c51a8679125e24a40ad8b4920ae329a0adc4ab02de29ca066c0ad01de499400f85bb0db211cc325929f021613e2056c741003e16ec2da80ef08e64a7c085845f04d642fc13480830b46499491d8a3502b602b406685a3217e117c239923b015a1d0485f926508f2225c8b8808b12050336932909b106a03343a09441217e240c83b40ada4ca2c9c51e8b4516222cfc48a82010c1e036c22a88570632202c58c91b907f202b20adc6df20fa3bfa077d2c1062e453c06f93a324be4a7c205801f04d642fc13480810106499460987f10056056c07743c78dfe2b5a077c0df24764994881917101de174218bd2c1100e007c080929f24be0284134840b04d642fc9328c1322e20f1c48d8627062e28f45938b1906321742403c01f010614dc06543b58afa0ed2205c01f04d2102c838904e8817102c9328d5b2582304a205c01f043a102c40692c1100d203610690c30042485a403c3c7253e201c5738b2e900f0f1c93285c704d642fc94f8081049a1fc413488628817020c4dc89a3013e453a1e3d2650b8e304c19083c704d642fc94f80830a6e2a4a1e3c20d229e430c4038efe864349942e3826b217e09a4085840b101a195c1909307078d2036597840b88e6042c22f92650b8e09ac85f929f182609a445984790f5a2034205851f0a42336a431ca5b15aa14fc18d815b10c5296e9468378878f49942e3826b217e2fa4106887318260f1c041929f14b6042c9168a93a27a032c04f8197122614a49464a5ba17e4e8c459928d0cad26be046804c92db16547f9483984d6007a3dfc4ad086a08422dbd2370b6d1cde555852117b20fec5f846af8a3a121c580853d0e364c6a340d2650192151c59746518072089214cc0331a7d064612682dd003a0a643018cd10322458c1f88e651c6605c423485468b5b2f244fd846517810a662d68339067a0cbc16e88f5219a1d145dc87270c2a09c411593770032485c3288547165e0a6439b45ad85ba16b433bc6030c031cec37c85388b5b0994913833d049a0b7431288f5219a1d145dc8727242e185493886070b5a19442a38b2f179602644b684db08f50b76044863b0c023082044c2dd0cee02bc64e88390d0202240488c3d05d230a473d46818cee05f416e812904564eb4138467785ba19dc6958129125233141298ac68cef0b7419e81f10e32079c391892913964cfc29e84b109a90b7616e863b18420b74300c63b067a21d216ec6011ad218044d7867719a235c43018477011a0cf48fd82eb05c219f416e933e8cef1804576863d0cee425c8a28d5d135519de3008f83011a0ce41328aed0c6a18f400e82eb0b021efc340867d0dce17e433b46818b0217a434088b509361b7c3ba8a5a8c031804064801d1a6e451431e87bf0bd244bc84b86af197518062c082e105d6431c60c832f067a09c46329145105e180436c90591525319611590c70b02180c3df88930d02176482c869b0dbe342a60cc2eb218e160400e8c190c6a33ac33a85f918ca0d02675cc1908e21efc17590c70b020b8400e85e9116a1abc36f8d0698330bac17686030cea451437c855f19d6306469141af835e382a6a2cecf04be375244fca57113e2e8269bd315019134c67198dc704be39c2683cd070681348e73d88c91c152a4e36f827104564a8c5494d0b81aa2a4a0d1c1fb016a068a5ded27f0222038c5de48f3a03223cc0f4807e9a0f254c4e5486581c2219267ec7f504be38ea0d7c16d1d9d05361068dea829308140e68149029a06ba67dceff139533e65cf836f154131465548ba717de1ca45fb492b974a2a9c5f6872917e90e161c28900857f314415f8efd08f624ac7d94a9396762c5c592891714751bde5548aa309be2862345c7f502da1a62265c29b267d0f7e4609102863b132c2ce865d0d39070e2e3895f07be15ec9ea831d0d161bda0d7c1c3152606ba332c5770cca339a52cc473067d)) (q (ReplayFast.packedGroup 6 0x1e4c3b091af032a22ba45ac0af038e223e54686ff911e32522b3c6ff1a5622d40488d13015e10b45258d210c76159a45ac6ff012202bc64a8d13198a24a445a827c8dff34ac0f88c6d120a34b4074890b0acf344c21b84211a52346c37f8566921707c46898cc5044224a452449059a26331411081f105ee31b247dc5712231025e04b88f583e20242379c6e90de6058a07bce7301ee3f5a467c8cf1dc638b40cf8ef4919f233c0ce81991d51233e745819b2025232e0cc8e6a917b07f467f48b58956344a457c39d08b234421b4c0c901110d5e3ba835706d122a6a1c89e4911f0664688464d8c9a2604875488d88322bfa376c6ed1d6e00c46f3474399fa049a154cc890e860aa2445c51d22a100be02c802e824f3f3420f8427110a3a4c2478126910b3f3420f8fbd254a049a43dc0bd267921a612d928e80eb4a3c0048074824f3f342118fdc817b049c05e8d3290bf499444641838306007a429c1f11195206e074881a909310fc42f4189855a06221efc035180107ce0f983de8917004c245483583e22dba051c7451215011e02391ac80cb0194051461da4ca1872413c3cb0a7d0a0e00c82828bb7176c81c445d98361172401c78f115d1e66102890486a707c41a9477b841a1474a0546498c9203a43234709906a19220d1c0d302f60fec0d1877b100a209c222870910a51d565cb828c8e6f032477f472583f207ec0fe89d68c3b160436c45658c3a159473f81991db912062408c2089a71354269859d07e51c8e126801e8e330ce400f417f8b0605fa376c033007a376236ec6dd0e6a1cbc60846dd975e1cb45d946a9a06613c42b180a5092e456c91b434ba842180a017c095005e03dc1a592ce8d430984351817321e5161e12f805900660a6411285870f16137ca26469d8d660132346c04325cd1a0631d8c20832303247314089a4ca03a40448681032110f62c68a7c80bf1a7493280e901121a040c8805f087a1a3202fd3ad1a86017402f87548d031c64340468d8d3a03a493286a1045604a40c8868d045604a4961806500d21d52350c0e904e11a7693280e901120e542c187b7001e4a0c346c32f01d219f444246818e4a192231cd059120241ea1f3c1cf15190d2e3f6874d00b2110c1a583e68c674c7c58d830c8a9f06b402481b503e2222a0afc15f0615114e21a8cd88443093400f82d883e309540f8822105da4a2c18f425585da343a110c1f1073e0b9c09482210d62114c12a8d0f1a1a30f417a81731441114e0f8801e844307c4176839b186d07c61768633165a093417382ef055a07c42da80850b9633140948d0f19ee3434688834505ea24e411041f185de18e431982ad03e21c9438c81ed0e462fa42a784d5121a11448ec8f6308a6320231cc71903ce12fc29e463385da4ca4094462d9e3e39bc1518fde87ab04740ce84ad028b00fc0a290cf07a918ae9d680610249151e2c0888f1511150634f85be8a13499453d8a3a829322a490a927f029110fe071840a887b43343a288f5176d0e563a2911e86d712ac2538ecc866707e40fe8a38861307d41ae83090e4d0b6e10d812d060a1e640154189831243b20fbd153044617b4398860d06d61af40fb86a10c5907de35e8731072a21a436e40ed950e2b0a067c6f91aba26ac9af81f703c21be419987450b024994238863508be276c0678ba109ba1422067c6050bae35742f488b5003a1b0c22f80ed13fa2f045ec80b706e2471c397917f019e00345ae40eda2ca117c2f380ed13f628241b8884914064e6c0648a7f071e460416d893681db276c285820301a603b45e680b701fa1d943be8803087a10fc255873706de06a2076c20306e2471c397917b01da4e6c1f8450993b229bc5318a61196e295a0fbc1e1066607dc599433381d2499416e905a83ef2cd426e8a3a83c31be40fb81e1096207dc0f087450a82079c8b080e924ca14ac2798333135e2594965905b27e223ec00d8b1526ee1dba199c5810d520cca267ca2709ba2bd21bcc9ff17862f3c23189da83c31d148b0854103c217a46ae9265003a160423485090cf214aa199d265003a19642798a3683ef07dc3a2854103c607848b090b324ca007406483f1066617ec2fc94210a3e1bfc0dc81351522398a199c7451aba4994074801d0b02186218ecba91746316c54b41f78e8a15040fb9161216649942f38be92842147486e877518a222f426f8bc517ca2fac9158ba081db2f345e38b6b173503a60748481066616cc2de8b010c7218cc2bd9265003a1b0c83591090d3903a624080e904ce0ccc2d985bd049a2c0431d86390c6615ec932801d01da0de4330942f0ada22d443d85d724ee0c7426793130c5645842a383f1119d18ae0be89dd01910de631d8b8724ca00742bd8633160218ec1bc87b7001e18ac3c743798c722c04932801d0af612042d983790ada17542eb80e9116a18cc4da826b0c7642cc8b085410192078416f86ec86f318cc932801d090216cc58089b51ab903b631d944a81d315ec31d944b0c7215040f2863301d2116c1bc848103c649948b080c921660ccc2de824d160222ac34085630bb22524269942f0a8e24c407646818c762254a2543798bae31a44f3860481d3120431d944b0c7215040f281e3066616cc2de8b010c6615ec932801d11560c741bc85d70c0a1a3428f80e886f351dc59093ae81db) (ReplayFast.packedGroup 6 0x29da32fc0390cbd144601c85108e4b00e44c546ff807231aa36bc03919251b3e01c8bbe825b00e409646c180721e62359c0391845155e01c8556836300e40d8469d8072230234bc03911bd199601c86ce8cc300e43a9464f807224622ffc03917fd17ce01c8a468b9f00e450a45c180721a5a2dac039141916ce01c8998832700e40c945af807223fa2ccc0390b31163601c88ec8b0f00e445d456f807220ba26cc03909b1159e01c88928abf00e44554555807215521dbc039076d0e1e01c838689d300e461744a5807249da237c03925e911b601c937e885b00e4884440f807250d21fbc03923550f9e01c9236874300e4359439f807226c21cec03920c50e6e01c9056869f00e439341f5807207d2022c04519c50cde90584871ec10c7e01c81ad139206d461742b980720ae455e43019d863eb47d18f130f7e3ec217dd0f705ef00e48c2866085b30b6459c40c79d5e3b1c7678dd5018e161a16cc0b3154d0a9e2a9857b132624ba152c0390d3909f6429801e84b300e443d4257a4ca18845658911015a09ba12ac66d0cf615b2128c33712a100de2dc87b7001e1d1487e906107b616f42b084bb0a7a512c0f1847109a6272c2dc85b301d209341278b491dfe126c175866f0cae2bac0b78036849f24bc2af83e6846310d413e4221a4ca2f7a10ac24d003e37d20f8ce6503323e8a09bc1370a0e50020f6c0390af61ab435385b524ee29142ff41e7893e11ea0ddccb1071d067601c857d01d2419c37c934d18661754831942482ef18549118c86828f0a8c118414180721d52094c2c502ed02663589346812f040c9328097159202644af812904da0b849328099012e2b24071810301be257c094826d051207ac17588088253499404b8ac90132257c0f788e304ce04a45d58c128253038c04b80df05120b5c4714099812e2b242ad80e301560384081810501be07940f580af0252026478d8f231e323c843148419028245040a388490602238a0a3c10324ca22220a0c0df01c60384094827901ca49941b08147054e09c43d28acf27962c1204cc0c701be038c08180e1012e04a4055810501e602647068e0b1c0e38143148419028e37bc5568847102611ba063c5770ae63f8204cc0971592156c081810503ca031c0ce809900ae05047af40998132031a0cec103020a03cc0ce814721a23d620cec03301e618a412c80df01c6038409480ab24ca051c138888d1ead051e564855b03ca050642488e511c5031e06f80e30206038404b81291592156c14480e5020a07947f082a11f5e0d3c063805900ae3f147ae83f71092238c1979074825309343278df4818f03cc847409981e64f7a04bc10301ca038c08281e501e6244c9f4809701323ddc063884925ba156c3818059025200cc12f884500f218a43ac874d0be640847e74129812e038c06392dd0e0604140f288490ab6244c04c8f7701ca037c0798f231e0218a4236840f1e31031e08193e9020a244c04c8f77012e3de493280f31bea06ec10a858d00ae031c7918f01210e18a42b78cdf0b9e253c484890704b2210c0258789137200c475782e302563c3c3298f1c818f03cc4b540998072025c08193e9020a244c07280e301be07940f5926501e62c0c0dd8057143a1c0c06380990066094403c87590e9a32ac7b882971f9d02667918f1908320262063c039081e1704026409782064fa408289131ef2039406f80f3049a25cc0948141129e025c29f842b085210347918ed10d8215e42788fdb094a051c623819700ae099c7af4097849a025c02b875b018e3aba0a0d12102533de408180d785d609da063c24d0af245540b9819704ce3a9204bd08724b615e479140938aee0bea048c72513c6274a01cc129198a00e412980971a5500e60488d0f05d600e466280d7018e34ac2b98093192a024468782e11a1a0474688814109c213a436b819d03cd05066888039198a024c64a80911a1e0b84686803d018e34ac11387930ee615cc08e906502821bfc0f3cd29254a31b2063c093192a02446878039073a079c0f6839b05d6344468b929f187a05b4063867d03e2443c9528c8083e324a463680930072079c0f68d17111d035e0498c950122343c01c839d03ce07b41cd81f10d620bac6888d1701ae19f49408c3d073a0e6c0b68a1a83e3024c64a8cc5007a04a49298d2a812f00e494f82d881270954048c0911a560c5401c8129073a0e7c1cd8093049e025c94f8c3d02e62884512867505ea266c68682e51a21025e0488d2b01260c5401c8129045609b433c9280812702446958039062a04a4115831f253e09b2048c5a3062a4a2c09485a3062a08ac137831e8073025c689803b015e00e409480911a1e095c66289291a761e343a785ae8123344c01c857102523314049804104a6089c63687930fd223ec690809111ee0f4416e8a4a8123344c01c809318da04a466282530082089c3c987e911f6348404882dd05ee34b2048c01f01060204049892918da079c17682eb13a2223a01cc039012234ac04b8d13084210b468d8c491a4102460488093815e23d2048c0391496344a01cc0910ace344c1ce83a11a2233dc96a8d1b23362cb41458d2d18da172c2ba82a5073a0e6c1108cc5007219941b992aa8123024c13c856703ce07b40488c291169024e13c85671a260e6c0f882211852331463688ef0126))) (q (q (ReplayFast.packedGroup 6 0x498c9d287270c7234243478345171d05fe4bf8c6f0a6214b45e08bc708e605fc29083f082ff25fc2988bc108e614b45e3814718de0fc4461939a828f14b414d817f08ba2f1c0a382ef220d051e14d817f08ba0b9c03f8c6f05da0bbc864898108b2332c0a38d6a8547129c6ab41b98d5e1c541514029805213420bfc29b12fe16042eb844b064212e427b9265003a05fc9d881b882ff49944bf8c6f0a6214bc238912f02fd13de2eb867d1ff50c864bf85d708961604190865921f6476417784fd055a17044d9934488971604378863d0bf90c8614d83210bae16045158604864325fc23885d0853725fc25f8ca10536112c22484710642140437c85d71ff50c86637807f087225fc2998bc3093e20bc6c684f70a3e0dec1908db28a03328403f8c6f19d236dc177849f11d235aa14dc4bf19421414280864b0a622dc43fd865519760bbc14d8b4b169e138451f450592fe02a41e085350a6613a627485988a0314c42978bd088bb01fc6378439086e36ea203c06324050dee637807f00760dea00ac5850bae0f5c3ff80e9002a21bc4ab8546866f15f42eb888925421ab44d686e707ed0a8e389833682ff2ad45fd80b5141501fe0bf889318de14c4296852f00fe2f945e88473178a280405a8aa3024314840c38209039101fe4498121194a05fc63785310a5a14bc151807f1af6066c54f8aa511ce2a742398471084a10ec6b98d83080e160495086f10d8e223a03fc2a311260484652817f18de14c429a853305fa117403f8bc3194a2a7409d8a6088bb4c345e78a9f0276298a03fc5310a5a007422e80b5153e2a9403f8aa088bb0074298852d140627fc4fe807f894201fc26c8d7885fb14c4296851d154a2f4c5e38473016a280a151c8930242329422e82a280ff12846bc865909e21b4c6c18581197626f417e807e88bb14b4290852714d22f740b6816f09c2312c6a48aed17dd0a8e15181211af605fc4498c6f0a6214b410481c9030e2f4c2248bc7084a35ca151c1211af605fc4498c6f0a6214b48a28209039207ac0c38bd308e22f1c22e843b1b0504860bf88930546142c09090bd041207240c385850a5a14bc5f283d70ac2460c84b42a39126123c15143ed8ec21fec65142a3997216149418c5d0ac20a8a090c12118dd0e361708c9e83b712a4226419f995e1fda090c5852506123c1eb87b70ac2126c00a81db071a30d465c8cb5033e3b0c09082e519350486298852d02460484779881919521ff409f8cad084a51421c6c19b18ba0a8ea2a8dae83b7123c2c285310a5a14bc54f8aa3154a20241f6813f0a0105fe4498c6f0a5a25f44c1817f091e259c0cd8505154905fe2478c6f12ce073c1c6895b02fe076c4a182a3165d076e8ce860282ff109421d893f02fe250a0d2c70b0a6214b40ed81d70e0e2f4c5e785210a66147c5e08a9f17b202d40d289fd06c20dcc85d8b9c915741346b748998e9e162467782691895224e8268d14911f11dc8a2844b0b822a8a446d2bb0b12317a242c65302461212444c5d70d5232fa43dc57107a521ae2b8945d289d21762fc911a90b717541ce444d8a5e05b4226858890930124973462f8142027c3174847986a33046568589083e000a422c035007e30d230fc5310a5e139440f88230e9a1f9c30f47f987fa1fe442d482f8a5a2f1a404d2310e2a1aba3a7c5310a5e4c22369c427087235ca1bdc5f906f519c6298852d0a5e2fec5fe848717f118be68094671ae5187e6c983e48c3718d49a245fb8a6214b42388b4c8bf341fc95d45b58da64e6a1bdc57506f51626298852f28890ff620f83fc88a350ec64c82ad08a215f49f38788887f0d04026436394de0c8c5d44319803e0c5402642ff9e5610e4797413d807a04f411442578406500a110c7450c8504c65e08b9b179a27ec59780d30e5e0dc48bd41178bf617e42da40e389d21e3a05cc4710c2a1d143244085810a02e45794097812e045a05cc809010a2d7c05c832314c902e605c822101c6080453240e38e6a499493387d9109a2f3c3058cb31786118431740b988e6083421f4085901222645af80b9063249945ef8a650e6a2e243eb87c110ba1fa4042833d16f229945f0924126c24912042c31901721fa45bc926517be29945c487d710ba1f0439a808517c249048f39244810b0c64071926517be29945c487d70f821fa45bc8157287e2ccc098861f0c360212098d26517be451c827861d04763e8433889ec81731fa418c80e304ae2ba482782bd0c3a02e41b08b3306de0d8c4358aa1171a02fc09840b995d247ec05c425789da02b418c824d24ca3e7c7c98571166620bc12b8f11045601045ef8b7914ca0f4c63f8157122e1f8c3eb874f0f82439c2c482fe905f0d841b88be311fa18744ae43198fd20c6453240b98746499405c425781c6413c12b82bc86330c645bc48138bda0dc4727472d8e5a45ca404cb9f03a22d7a3f4c0e3046e0cbc92b904f057a02b448845a98b522332354c6fb055a151a14ec317053a0a8c75640338bee00cc165403980721aa205ec03901791efe01c8bba861300e418447a580724d0216dc03905b5151e01c8546829300e40a447998072246a3c6c039172d1e2601c88ea8ec300e44a0432180720c823adc03911e516de01c85b68eab00e45de41c38072070a2e9c0390ba5190601c86408ea700e44e747278072) (ReplayFast.packedGroup 6 0x67e03c81dd034a067a0eec00900fe2114001888d0e9a1f8424d84b107a615c40edccbd18be076c6dc41a58a6211cc4bb419f8cb200ec082810d0aae0f840d28003001222340ee84d702c207a41f3849724ca01fc03c88450e9a1f84360864f0432067c38985330a0e245479c82e105d60f4c32686e10ad60d5a0cfc3e724ca218c237819e8433499411984011a5d07761f3849724ca1c54390879909fe13d40cfc219146901e61768003122a00260018005007614c42978043001201e46d98975197a042c095801d033e0f94028906f0055067e001803b00f200246728cbd000a36cc03f874d0fc208bc7b184a71b7101e603f92bb0e9a210c2c58009000a067c65a8cdd00f207720cfc07f25761fcc4118009033e0a8c64b803b0a5e33247b186a319c2129c27142a385da323a0cfc72300fe4aec020819e80f31a8c12e90e6801301fc00184ab10ba339403f84ab10ba000c2bc822f0c3e1f840b7874d1ab21d3c5748cf48007000c004865900f2250c074829b85361bec0a382ad13750a6e60d8c330501051e35486e7073901e603c80e9028d0a064dd857d284a216c2b641478afa186c66886b3073a509203cc0031a5d00e6255844c8013001469340038012069401c897d000624fc01d80ad0d1900e600480ad244e481c01d40098b46069400280790072126c0048d79189612e42268ca4801301e42ba8147086a00220a3c49b000a051c42283d30fc21d342c48c59096231720a3c4bf097236ba03cc1a5000a25f449e89790aea000c32c8589127e1d343f0885519da10d44c1837712cd00e62f385a3000a002403f841f086a15d401c858900f21fdc3a6875f0fc2051c6788ced07be32d40eec2ed1aa5051e0028039006a16243a687e107a61fdc3af807919da048465c8cf305da0f7c15140398076316462e803918a501e62be80350b1201643fb875f028e03cc9328079049a0ad20a3c5890e9a1f84002803b028e36746d78ced0f8632d20a3c5890e9a1f8401d8ced0242367c4248cb8824300ec01c8f63108d01fe0d28d14801300ec05782230e1e14c40eb81dd0e0e2f042388473179227ec3b68630800714c42978575083e0ff400187ed07ca1f849784005800a002424d84a100fe051c24281208013001401d8009102e1e843a78147034a25f46528cef089a312c021810b0f7106962c290610075051e40b87a1000a413495d88991afd002600285310a5a14bca27848508fe11f4004854907d61fcc411803b0a5e138c0a381a5194a326c8908cbd0d460e320d2c4c105ce34d20a3c07f02430b9c8268d3480ff00ec8c78ca4800b14c4296852f093e01fc23f847d000a069203fc5310a5e205c3a887a10fce0f8c1f285431b2500ee0908337053631bc03f803b0a6214b4297849f028e11fc23e81a58012151446e83e4828f01fc19b829b0242127c637803b0a6214bc40b87510f421f9c61683e282430cdc14d897f034a048429a82fd028e01fc65a84ab10ba0a046d9433792fe069409083218a6a14cc22480a9078213a214dc97f034a048429a82fd028e31bc03f803b19520a6c6c684ab10d6365217ec4f1014a16da14dc07f028e32a425582818afa25fc090853318de14b41408bdd212e0bf2140c121034a14bc28e851f09e225ec1f68bda82430a04637807f028e048465c8437105d0a060a38121053606944bf807f18de0a0465e833719820eec3f0874d064232a42c4874f186a09a46484321828e0484637807f197210dc0d2897f08920c82140cc6f00fe051c0908cb9086e0a6c0d2897f0a6214bc1e78bc3195206e42248bd0824331bc03f8281087225fc190847108e60482190c29b028e01fc1e5853117f219c4261412198de01fc1408439053606944bf8477089204841908bc2824331bc03f8281087237ec5cd81470a5e19446058121068a2ac2190c52d03722f1a140c29b034a25fc03f853107220c842eb844b07a236e442e8d9108920a0463486af179d0f464bf81a50bae112c897829b00fe31bc296852f086e066c5578ab303722ac2190c29b18de01fc01d852d08ba36ec6df83210fca21ea1c8c29b034a25fc03f852d066e11746dd832107210cde2eb80e9197e0cdc569801c879f01fc2b88c6f007617e41e8429b828e0dec03f41a5828e01fc14d81a506f712ac2538cb8834b31bc14d81a506f651443f687e1079e01fa1bdc29b034a051c03f8c6f0a5a367c656837b03360e4628d88330fce1f7a14dc29b0a3e1474285814700fe31bc1c8842128a21fb43f08d2508b212ac64b445998de01fc210897f00761c3c38585310ff22fe460386db08e230121c8c29b0a3e14744bf807f18de14c41bd84591b4a10e45fc8471072111661bd829b0a3a14c45e7829b0a3e25fc2388602853725fc03f8c6f0a6214b4297845909fa108421c8da50b021be427b8c25182a0a6c630868f0e4d13de63784f712fd13f64bf8c6f0a5a300c27bc52705f91166637807f0a5a0dec2108bc686f7051c03f84ab19590d1663782230e1e066c0cc8d9106f631d2190c14718de33040cd8dba85371be42c092650c7a185407485b305ba26520bfd20304ed051e0a3852d02fe12fc0d28bc70a5e06e45e241a580fe31bc21084371b3d05fe0a3807f18de05fc2108439086e36946cf82ef1aca25fc37c814705ce34f42c0813918de14bc0d284711ff6)) (q (ReplayFast.packedGroup 6 0x1bf402c817308022eb479141dfa4ca08340ef939284471c5c106853d24ca11cc22f871d0c1202b42d18a3b167202640d093472142320c59284bf04022ccc22a84dd1206094459a42198e2e1c84252917083bf0e2ca0541db88f2176c57341d783ae002401b8663067a075e93281d702fa20b402641d78d6200245d8419b8e66095a0bdc36b09523b120b4d265135d03be4a2828e814709146ee4037833616f49e880372166075a01bc037062a03a42de819b0e8a425c22f833901461d14932809113f629845e58bc1153a2e6c26f8733117a034c1c98bc5283a1f6c3578169178e05ec03f403781d216f40cd849b03b6093441b8037251a03ba0ebc0e90336028c3a290970b72499400e94210a72192428e89b3077e075a0edc19b0b7a4f443a2926506b5075e5cd8bcd13f62f1454e8bc71782034c264419b81d216e40cd906101461d140ed86470b7a4994064914510ae0eda0cdc0e90146066c93288b30e8a16f4126933f0936425c1ff8a3283370e2c3a285b901d20934932944b225e11c406487ad253e1ffc1ed800f0f1e066c0ef8f1f1c123f0c31681d71d99077e21d84231c4a38cc6e38e671cd205b42bb80590c963bfc14c419b9ce63f7c7068ed1033629e20eec54f1a85076e07487170c6e185432393710a7d075e0b6857714b506fe23c928c836b0bbc49741ad8e7a03be32b80ee834b066c76441a18afa0fdc2e1414782c6091a095c30704dd0486932801d1365004e1ec80130f0904368fc8d40817b09bc13b80611731000e00185c88143000c3c1407f8006077a03cc003107d01b6001883a80d701ac4918f1480d7010401e8ec480a303a443a403b8c0e0afa01ccb7d03b20a42004c0e90072002443c40398012160439f9265003a1ac433486188017127c7d54009a4ca0b74005801f0ede15bc31d86350b0249940be86050baa0022005d26502fa4eb431d863504e209dc2b385d50b0d002639f82770cc21dba002c6f9189a0b72001c0390076339403586b1000616542be803b0012001403f84ab007e14bc4ad8c39187605b42e2800b09ca093402887ef104901ae01d8009000a01fc25581390a5a14bc1dc8c3928aa29a45328a67090e337201dc009187e001403f84ab02da069201cc009000a00e40b68c3e8073001403f84ab007e14bc410887a801325fc01d800302160022005c003000a01fc255803f12b633a44b687f919ad000e0018d18800b00ec002800b24da3292005c0050076002c0da806d007606d401c400b800a00ec057852d03ae01ac050809d013e01b40df81c1017e002c281904d199e25f43178d731a02357c40082930f4617ec5a1914513e22d4c5a889910f6901b601d809f014201249b6806d09820b9c1778d791ae6340469a8ccf0342357a035c06b0073413401d804900da35e417382ed1a6a00e46a4406d89724e8201cc97d007200ec02481230ca6121440e87bd05a60bd405e806d19dd01ae01c803b037e0ab418f4039800622aa005c659097243ec001803b08da13344554005800600ec0028659192e012425c90fb0072002c236806b099a358c0df93a0801700ec25c865921f6002c00e804900723d8c9d0853d063e1c54926406b807612e432c90fb000614c4050809f05ce11b42668f6319a634e46c88d051b0e10742b4403984124e82005c12b00924e8444181ad036a27344dc816103e9002603193ac800b325c001870d0e0e14bc03c8039000a04340b981470afa002411787e10fce1fb440a882309c61a94430806b0d3e21349328121001636342ca85be8017000c111870f0a6214b4383852f08fe11f4005854b080a346468e863108922f52035c10d001200140b98121028e15f4002810d02e600e401d80030a5e08bc3f087e70fda205441184e30d3e076c6c6859500d616fc238878e83b7000c01d85310a5a14bc23f847d0016152c20282ed1a96353c2ca806b12d9051e002810d02e601e41768d58821b01e401c810d028e127c0ed410d821a00ec056810b12e90436932803b0092000c62f8979189e15f408681050b2a0e6c2df85c30d6209b495e8a5f232e01b20a3c041000600ec00e81dd18be25e4627859500d625b42278c530ff2318c0748147181a0a02035c01900d50776001920300c60774244406b803a45f4035801b009206b40da872483bb00ec837854f2419076e0018d8d18b236cc0cfc0ad080d001601c80410076067c49e81a50936129c00241a58a5e2084117419f8a5e127c0cf84e48073256c2978cdd093e069461c8035033e13940b98038833f14b4297881f104620543f38d4708f901e603c819f12b60696001803b0216101c669419f80f200ec024819f0e46079a0cfc0031b1a24f4031906d007501e603c8c59093e30e411787e1102a12141738c4280f315c4297803500120f4c3f3882309ca05cc241803985da3322004c03b0936127c253893d000b36bc0e08258800714bc002800300fe0024446874d0fc200e462c8db310da2aec12f8cdc8073000c004807f007225d44bc80790ae200d4350898302430bb44b14079801201fc00184ab089a217462f403980f2002403f8003024215c465e803918bd048603c819f034a0774004807f108a000c446874d0fc20f4c2558c35197a048435082dd193d0696004807f108a000c446874d0fc206942b8837b07a50696004800303b5) (ReplayFast.packedGroup 6 0x7b414d404b801a045c0cf400d833e04e476483150d624a7c78d8e070dda084c0b6812f168e3f041de805901262dcc00682e124ca03a40bb8f891fae04742bb804b045204f46f4878b0f261d2c3b980b11aee39ac25492a51fa5012e0cf91d3122609d47d48065009606c40474093833e4a7c703812f02723b240b68f1b1eb2024c7eb80e90ba504be09c8ec9033e4a7c703816d1e361ac42c2824d04ce00dc7ac82c701261d647eb874d21361acc03d8fc1212208142628fd10cb212d456c8311092a124c0c5812f026d067e0cf81390f663edc78d872308f5067e09c8ec91c0e05b43d98fb71e36104c7c482e1123a3e620cecae706da03a40e14139a09a06747db8f1b027211ec126801f0685067678d819f1f6e129c24f8fd31fa206740cf8fb7093e3f4453a8659094e3f4c09c849b19760bb482d40959f923f5c735892719ce02540d5419f89364ae209cc2311fa204e424f849d04223eda09ccf1b05da3e641188fd105ce3e2409c8fb705463f0448e819f1c0d04e609c8211897a3f4a09cc2311fa23c6c9648fb7027208bc3f088150d6215f41708f891b3201ec7e041399e364b247db8f99027224747034139815a4b247db82311fa23c6c09c821104ea474c4898d971f510846074909b042104e6285813909450846074857d25923edc2858f1b082e0ad41084231851e3f4c25c857d0462129c16042318afa12e478d82bf1fae0a3c7e982ef1f52474c11882c1a8e63eda15fc2ed057e12dc27742bf851e3f4c7db84a701d215ec78d847b056b093415a8970857703a4034428f9e360a3c826819d1f6d0a3e32c84b3197603a4147419d99423f247eb85cd104e476427391d50fc21fb420180951ec639aa09cc1dd06d903ae41a885280f716540a840678de6157202bcf89023a04e41268e0702d63c6c02b8fb70af21ecc9474057862a09dc2bf80571eb2165c01b8f1b1c0e00c47c4824d00f60bcc07591ed0f261d746188fc100ce4ffa075c31504ee04e401b8f1b0aee3f5c9ec860280f73c6c0b58031023a093403d9085277215147eb82d3033a1eec7e98773095235da03dc57f006e09343c887c50a820caa02bcf89023a093417a82bb1c0e00c40b5805701d61d6403d42bb9f120bd41158315049a09bc78d803d05764a0425a8fd1150242dc6b642bb85ea047409c8fb7116e1e2c3c9879702321dcc1698549046a1ecc0b78000857302843d782b283231b9c0c842a39b324394117429b8af6054214ac9a3020604b2034c29b07d2199c6064045852a5092006c04506060032022c303008a3b0410d81e704d2013412681ed00d2320c7888dff1f423e5401e82cb2771079e2be81e38b2e0542022c30303c6011402641e3849a0c0c0f781e3209a3c447c9847b094e079c0b88f9d1ec616dc44b41e79e223e6c0f38f9280d315f401b80690b2e16fc943941720d2019a0dcc51d037106960d28e6a853b007c70342998ab6154c0a84289931e0542124c3f702a1039e124828901cd09262bf83d70cf2092214ad40d0b8d0a4e14e83171d760a5475e424984920a26144857f07b6448424782eb049d0a262bf83d70c760a22124c57f25064ffa10fc03d188201ea102c05b043e2ae2033d2cd0572019a0f5cb9d08c627da0a3c147042904ce099932c839308142f141bba506154495b41618e8a20320a8c5c5006e16fa08bd29f009903be37783c91506118c4f040ed81da2b7456140eb8f2e0464166920881cf4a7c0a8408b82f201fc3e6834c8013002430b9265003a022c1d085b1006e039c12485e10d560aec07740e78662022e004800d806e05a2004c73f0c2e499400e9115022e00240b0855b0aa6158c2ea85d90116003412481eb03ca0b040dd835d01aa05fa004c6790e7e445430b81610ab6154c2b1800d01ce03ac0f281eb0012499400e89c903910586932801d0e7e1c2440d414b83d6052a0aac4d509a205843c740e389e613ec07184d0804f46cc83484d9026a009c0aa89528523034407f912b23710a3e37c86ad0d4e1bfa144c29b0cd630320c8c6f1069d05fe0b9926507e206420b9c6031535045e08b8a4082a300dc02640c381860a4418a81510635030e061828f24ca0c5418c82e702be05fa061c28f02e6088414480c306320a3c18a826f047e09dc1489265003a45142c08d5d0d8626ac2348f8305260c54147831904ee457c9328b1509310a4e8a28d5d0a4e26aa144c319051e0c5413b92650c560a3c18a831905e20b5c13b925724ca0a4c913828885270c5414881510dbe4aba0b9d2730c26184430a8291062a054414782090a4e2254322817327ca0c6a148d265003a0a441498563062a206a149c29124ca007418a82930ab6206a149c28f05220c5441e86910e360a4c004873f063219e405e8a4d03d607940e4c0cf03910a4e18a828f06320a4439f9265003a09bc1498617047610b44e28a4c8527213c13b4291851e0c54496428f806e0c540b4415f847a057a140c17904f61d1a128c03704e5091601b864484473efc3d38fb4843318748a341df83be12842558e1a83bf375c24f8dda834300dc13841738e2e0fcc1f79391003612c41224099841a11cc2c8871d0e2e02b4932822303be02640d093470a7a08640b983f307de4e4400d8865212e091626c8f3a84331c0463c4173a4ca02b404c82191ef24fa40cb894f0e06)))) (q (q (q (ReplayFast.packedGroup 6 0xbc06480e9259212ec127402f8d6203a400a8935267d00564978f79002a356c30b82c3001236d493280370192081c0c28341062615f456840159ef2023c14c40058afa1ac400280150e7200bc3748248805f0bac176824e802b0b842be86b1000a0bac176824f1532005431f86370a22126c0178f151d8a39940f893ef0ee23efa017c005125e4afc7578f131e463c747878e330aea10e40918199028900562be86b105da0bac1278a99125e2b9c00a866f1682177c0534015a2961c142be81210e8a0d3a002c07701d201dc9328005002a3f747de802f08520b74003402f85d600ba03bc005002a180c03485d10df63f747de8fcd083a00be1708015000a0bb47ee8fbd1f5e3e34767860707a9001637c8603000a078200ac351002a0aec8268c9d1d9e39c404e8431084a3e0c2b080071f9a382c7ec813f00ee3f1200acfdd0d6208447e180e7000e4a7c704858115a2005464e8a4f1f9639bc20d802e8017002c7d141938592064a108c5950535082e2c9829a840b2fcc1938ba483db183472741d1870223e49a5823f0da225520e1c6bd06cd06ee28c8c2a835f06bc8a281bb0a262bf20ddcaf315fa06bc2868af724962bec0dc8a2709be2bd20d7ca8b0232146457e4119951614545798a8b0a1e19cc08c41ab85d625ba08cc1190481069697c91588347068c00f804d24ca171c3ba801f24ca180c175894d11b23ec20d1c20d0e76477c4398ad3003e2fa4013843e82df10ac86b408b82de022a0cfc29f19a9062e12e8d8a827b118c09e4013896a004a0b2c165069d05de010828282df0024427413d8a1e068a09cc2d70c6504de2be878881eb07ec07a41358e82200a097c65d0f31047e16b830a823b1c4c324411983722bda04bc0970225045e0648e72820701cc46340d796462f2a062c0e72562413413b80c4813b160c1eb86790b060f6c04e80e71f06035c85f82771e622b9466340d78b061edc00783d7013a039c7c180d704e20b7442f832f24ca092c33e8c3281af160c1ed809d01ce3e0c16e9265160e06bc53040c59e62320c514409d80ae018e2c1834b07ad015e0f0944a8087027c9be40418bd61cb2015c0432276032400f80430102042c02b88db078601041ec90610aa21564841848b020200aa020c10b003e02b4020824d1f7a3f5443e8fcc80af0104056810b273a015c03185e71f3e3f5404e8fcc80c73f5403193e11781018e4429031082a40a202bc10b273a02b402183d91faa284460784af134901060648057003e09340318041018a027443e8f92813b04240859265003e093402182650066035c30e86030196334404e8233278e432c9518387078e26da06bc87d1f7d0316085819e8083042c02b819f00c6007c02b804104ca3e5a020c10b003e040c932824d00863f3c7ab8fb50c3a180c02082bd1ee2032c119809d087a05c486593c708c22e2a031c10b24ca015c9c7819e80af007c06b806301924994085805708324e22031c117008e06ec02183d920c21564062855121063274031926502160f0c8658fa109161c74019802b04661dd404e82df02e5045e06b8d4302164e7464e8fc700860f64085801f00ae110c9608c0f14c62f5c26f8bd081af035c64e8fce818b018c0218d7d013e445c06283c30915035e0219249003e0324932810b1ee20a5c02b8629167102c62ec8db105150256932931481271be456b408f8bba17841d0408b806e09da03ec6910b760e7a038d0a70f8e0a02032d1451539015601990be80a700cc1d7404b88be499420580e527b500ce19d820b0e921c640258033049a37d4196911103a22194121404ba4ca2a52019c339006649944648a1f079a06ba019d0c7006631ec19c801f00661874105892f06fa1d52019c3390e32315419d803324ca171c7bb93e9160e3de4174804b0bde3b440b68a268097499457c403398aa499419d85c71eee1c649f48b071bbe097c2f78f0103a23de42008b6306fe09ec5c8400d8afa0542003c04b001a3f540cf81391d923c6c2b980070066126c25a8fd1023e0b8460b928e8097015c09c8ec902da0a72019c19f0b0a0f740068fd51c0e04e4764816d0686001c78d8573033e1614172903b1f521d5c735821f18e2066403840079e36015c0068fd5033e161409c8ec91a3e3e2408e804b1eb2086c049808f1c0e0d0c032816d0bee238425080330f161e4c7e88fc10f3a04643ae903b0cb2168496e9019157201f4735856d05560bcc003805500a607ec05981990b9609fc16782d30d7e022a047cf89011e024e02b849b003e019678d800d1faa04e47648e0706862202025c00d1faa094c02581391d9200347ea803d04a6089c3c9875d011e2a14703405780ae09340068fd5033e161409c8ec91e3600f42b980931c0e01940b68fa9044e1e4c3ae8ab900fa01c481d88ca8127015c047c4ed033d019600680d680af015c00681391d92381c0b6819f096a3f4408f849b049a3f5494b8f1a80af4ac40cf404b801a3f542b981391d92067c25a8fd109763f4c24d858522d641840d2400d833e003494f8e06801b012c01b800d033e161403793ff00ca3f4409c8ec9009600347cc806f00ae067c25a813509ce196c2c2870104da165c2b68f1b049a1a9c35684a50d3a40ec04a406580de012c006826d0b2e3e6409c8f1b0e023b2401b816f0942047c43485771fae) (ReplayFast.packedGroup 6 0x10c3a085bb00fa510448786cb03260e3c959404383ce019a020c0670afa019c2cb8099004a002c3808105041a0154239845f24ca4ffc3a08041017e228c999940a8083165c2d180af24ca0b2491785af0196059404f86c5121e1b2c06a838f1ef22ce454683330086036c5898b0b00822c42033c025001609da01dc0cd1f41002e19e8473004a00bc138942d24da0834079800b04e20934176832f0076126c0bd8067081e4cd4125400b88e600940178271285a49b419e821b003a0934082805524ca03cc11c823b05da0bac01d849b02f614cc00581730eea1b045f4400b893608348a2823312de23f412a85ff050a4a8c00540bd8afe078a041c74d255900ae18a802a8103118c8eb40538c2e0882021cb0d164e2cac5948781163d009600f810b004a0074175833d125e010c33e933e8087007c012810b05d60074497833d00864cfa012c01f0256009402192b100a609340859265017a4cfa012cad3004a014c095810b0cfa1bf4265402580a604ac336867b0466007c99b810b021e451404181070cfa1e9409683d9015a2d5404091450cfa1e94119938705e20e0c37586f521d6063c74f85ff004a2f0a096d145003e02b45aa80810106042c083810f05ca04b4137892f13462a340b1878d060a189c0bb86f30ac9058e0c487bf047e0b6c2f2412b803e02040418107021e02b430e8c4d04661bec37881890322058c095865e82c7043c6269145003e020c083867d0f4a4f62029c0530cea3132029c6752562307c00f824d021602b493280bd12ca014a05ec92f16da0bbc5a4840109562b82029c9031385010e021818300a605fa021c01f0102020c08580ad05d60bbc5aa80430a4e0722021c0ad05d6049400f8b5505ca19bc33f8043096242fc2398533285a058c05e856c82c702b41758125003e2d5433c867f0216156c11d81630ec20d5467d4043815a0bac092801f16aa0bbc172866f0cfe4ac40408083020e043c0be9075047e15b426180430be505f6175867909364ac400f824d021642fc18d81ac817b007c0568b550102020c1c789610d9a1b442e78285050e269c05e4151838a0704178413785fe38da06bcc2b1275010e462848d13a900be17582ad0d6215f414c81510b2616542c8817d005e04dc54c84d101ae2982017c04305da1ac4175802f003a0014549824d0672060433e933f02f633e4180418185d600145498339049a010c176802f003a1dd418040438d620bac156818101ce010a0c0c57d02a2164414c813709761572021c0430d6215f40a885950a76272a021c57d0d6200bc17581510b220a6400e892f1ef2356c144804282fb0bb4358857d02a216542c982eb005e00740be90fd0ac249b425d80e70cfa134437b89cb28960f14467417d85c21ac42be81510b222b4414c82eb003a00140be8f79125e19346ad8a710a7d05f63588181053200740cc86b105d615f40a885930b22165414c82ad02f9060641c9349005e032417686b10afa05442c885950b260a6417582ad003a24bc127817d826e2a6426889ca82972d240b68c76805f0bac01786b1228a0ed42be815105da0bac0a59121041220c429381810396243424c414b85d61a6a090c60b214a457202fc1ff00bd03d612d8170812b1bf4228408983f60e943ed876b0efe02d451680f501f1017e0688474803b007464e81e1228a17a402f81a524ca0254090832f01124eb412581a082430694932817d0039017e04a81a524ca0b7401b8394803b02540d280890b062e040d2809524ca022497281a10b060cbc0f09145003a17a46ae91650e3e092c090805f029641420f0c095034a49940f0867d22ca0da20f0c1a524ca0b740d292650192069404a8089034a025401b90cd0e8a129444841a58c061cec9d381a483b748542c68270834b0b7433b4095812a0b7430086030e8a06940f0853882ff1dd40bf41a585ba02560ed8033003e187493285e7034a13e48f180af012a12040f8871d06ba4a8c4a68af915c62b1c56f87a9208e2b320f8c033003e069427c8c9d0902181c04a81db01e607c46fa8efb1c023c4c96d8f5083e3086400f81a524ca13e49a891e319a2155412341a5a4ca06920edd265034a499430184f9147a2b5a0d2c1a503b6069434080330c3a117c18a85e72476085457c81f10dbe0d84571845f0d062b320d2c095034907c650f8ac514622afa0edc01f242a3344560820d0ea506962e98cd1245e180c019861d034a23f412341a5842a296203dc57f00f5066603490210f5906169ff827682f70dac0bd8fba80d306141cb4015815a35a441c80150b2201a494f80ad04d2489c0ed819d0c4211dc0cc419da6f6069200ac069253e02b491391ff033a11dc00a8ae7034b3bfc597419d815a09a48fd922700d24a7c0d28eff165e1eb423c81f115ce14cc0ce41f18532104499f419d815a489c94f87ad08f2153485f94410339069613491fb015a489c14686cf0531005623b8015000d067683b84791446240a0ccc5ad000d06162298222828b289c3458aee8247032473740a7834a469204ec09d0c4a271c2328997064e2ed204eca0f13be0c9c4fc408f89c21d1484b8be280ef01cc5374015914e16b2002c02f24ca168c064801501ce001200ad265005e03240748015006e01dc87e808e80ef01dc0749265005e032400a8037011f06745974077a4ca)) (q (ReplayFast.packedGroup 6 0xc94031845f06362fdc03e8a0724ca1fa45f9887f251a11845eb808517264fec59d408581ca49945f985eb06360c943f48a6d04020c5498f82d702be4abc22b8371015648ac4808bee80fb29b4192928d08be119c231820517ae003401b944680c70c9422f806323be204203aca03066a27ba031c06100c5019e19a8b3880c74a34233939880c3117c02bc00d0489013e006803710a1010e5ce81eb237644ac040400d801a117c02b402d9f46398c0ad8f12801b001c23880070b0218f431a800d24ca0074031855f0e3600b44d080c923fe06f493e81b301360c240a8402d80c616040068f8301d2013c9328625003a1fc40d381250116018437c808700ce42fc016928d0085018e006801f001a49946b4800d01d2007413785811f06018a006c007001a007431d827680cf007485f863b24ca18142eb889727d6033c35188570a3a0fc433c8c5080c7018c5ac85d70acd018e00e90bf24ca2cbc2b781310e3e0fc4061815280a303440698b5c809f0144074804f283650b2028c01f0019013e00e80e904dd011638e811c80873e547cf87cf1f2500a622f8062804b00541364023803a0112010c00b2581006e0058006801b0074026400b88be0154005801b008600345ad84731782183c06e802124ca2f245cd8b2f0802451454e91e10fa6429c644827902a619d49464021a4ca2f245cd873514c208045ba87ab10b2393c5bb822b251a0d8447c867510e1003600692650c061be4569400d8042008c012800b001a0a6497d910308f1008e00680210036002c02a8473004a09dc1928e81117204dc12f8022801b006c01280e704ee039c010801b0086083402a8473004a117c93283250046028c5f48873001a29ac6398a6f0bd6401a006c029174e2fcc5eb800d17ed00a626f8bd116c22e845f3860f0b51008e192820d24ca2be45718af1144e27ac100820f10e62bf2010c69f0036002c239802525f6038409a802120ee195c7888dff1f2a039c54740218016009497d874100aa010c010835f08f1008651181f30d22240a00dc025004211cc005801b0052123c017824d003a0834079804f067a0bb479c80510c960bf419080231395014607987f500a238ec34c8be9093601d2028c68b097e2fa2027ca61178a137c19e8bca80530834a058ad305d6007417681cf0dee0334467401b804a00bc00e800b00aa11cc07982ed05d6014400d8ad30052073ca1680cd0eea40547998e1712d63d9200dc20d004a002c17582ad05da123c027847300a2229400d815d09a501460058021004a0bac176832f00a200bc126801d0086083402a84730ac23ce402780670a6601f437481da80fb12c415692651532188c03e8f3b247214aa03ec4f309ea12441a789b9025d019e56981cf019a1dd4467900d1c2e0be47614051867a0086028820d2816123c0288021041a502c3a0801d0086002c02a8473004a4994033869700fa167c3fd9041064207a433a82ed05d62c24042814510ee379203ec01d05fa12c4013875b0cea0bb41758085028a379443b8133038d019e02a804300a20084347820d281600740058473004a117c93285a301320d1c1d0815500ce038c1e0945f0d16295c5318a6b148629a439a80dd07f60482010c02f08e608340288741281601f49328043014a142c18a805508be008453086dd00ce2bbc5ad8bc117362f245e28bcd0b4e0e6430680dd04022e242d288590fb61f4c1e2880b214e111415981c3042e1ae4344806c80434994239804300a21d04106940b00fa02a417b8b1d003a002c01280bf0ef6008404240bf8016315c23c40a9895e3ac417d4085828a33f404240a590e613ac320407d841a0144a05848f00a201f43bd924b1056010c02a8473014a298454e8b5b17822e6c5e28bcd178e037415740a588e608340288741281601f43bd80bf00430f04054840d276e02940fa80190042059205fc01d001611e2042c12725fd01f6106831500aa11cc932807d010a2f0c5ef8a65179e2e7c1008b89041e1f6c5f1880b09d64f245ee407d841a002c012807d01be044203ec02f00f9019e9328a6100ce2bba03ec05108e64ad433284cf004a01540058043003a117c93282ed14260adc0ef874304be2984033cb5b17362f2430688cc80a30154005802503460bac0a44043801608340128a528047063482182930752008c645400d8402083a005c00b005e0032005c00d003a0c540578055004a4994005805100862a9c5d28bc914d607e459c8f2d113610041d2882b0fb62f7c3bf813b0a2a06a2021c025001a002c028831500aa11cc22f804314c2295c531894b0c1621642f78a3a80a30074932914508023cb2021c00d062a0154239845f00862a7454f8a970c16080442c85ef1519010e0058025001a00749328f2d080220ac12c8cb30276351475740419c1a05b4768400b804a0104006801d062a002c02a847308be499457c8a2715de010c2f788d9228a20ac545825915e604ec063404395c6289c578820111a10106239942d042a003400e800b020a083402a92650082451406080bf11b222c40d8922901da3ec2020c473285a0854005805524ca0cfa006c00b004a0132005d26500ce0264020800b14e2451c2cb86d700190106033820d24ca180c02886f92815002e005802504da019c04c802500161c0402a85970082003c02480c10496) (ReplayFast.packedGroup 6 0xdc4100814f0faa00b42f88023074600dc42086d5001a4994985874502c2425c1bc402d80462f2c27089351785008e0118bdf007e0154535806b17ea2ce401c802d154e508c5d292ef04020dc41918af903a22e4435e8bc90802144c8cc402d807e06540168068807329ac01f802317be019c553813b1d8200b45d282ef219100b60358bf500462f7c5538517167229ac397802d003600e45024067967201ac5fa8a6b00aa508c5d2820100f214840334079a3ea0152035c67500a901a685f8ba4807f01543a0831516720cec5d2803f228a29ac5fa8201276a019e5e4814317d900fe01f805506762e941b0831500462f7c55381fd074a1f5c3bb833d06622be45358b7b0276055c0ba8021140901560119316807f008c5359319007e19d45fa403f94d6008c01f8ba507624c6201fc02314d64c645358bc900d20c540118bdf0a260cf41988af916f6055c3a082010e5e0eb43ed87d10fae1ddc0118bdf23d64ed422f800b17da28140ba88a10942076486f4023979201ac0118ba5271600fc5f6805500ce2a9a02acbc900462e945358201007e2fb48a28bf500d601e40a18b38804700fc5f680230a4e45145fa8bc90c0610042868fde804700fc59c8bed154e008c5fa85251792015428780bb024501ae01f8bed24962a9c035850b0a4a2f245fa809900462e9204cc1fd0e52029c1b9842716d501ae9258dfb14d62e94339806917e900fe0358bf50ce629ac0dc803f17cd01ae0dc8be700d6492c01f8a6a80d729ac9748ba500d32a9c01682010e5e1b541d18a5507561f6c00d8a0503762f22016c2010e5e1b541d18a5507561f6c3bf8aa7005a01ac0348bde80d7145c9934069805a0e8c36a892b08be06e428e8be728da00fe26f8bf2805b02bc22f8aa7179202d40168a0480774b9c034402d8006044a015d2650d29000e00182ed007600ac049800b0006001c00f824d0066007401f877505d624bc016403b80160b54508402b807e49b40568003003a007c132824d0016001c035802b0075024e00591de807f002c29b403b9e423be47918f150c5205ba001c0210016001c00592650006024c3014003a17e00fc04c800b0006053406c809b215a14a49e84003a17e000c01d403f803e0394106800b007e045204dc0030132002c0a6809b27a100fe85f800301ca11041068099015a002c93280f302022d547c98f9f04fa268c94a85711d820f9c01f882907a61f8c407846b0c062b5204dc00b110e1be481f4099a17e02b400d92650006026464e801f02123e847cf8f11024a2d54314822b16722fcc5358ba5032e0a8448b809f09be2dec14a907517cd026600180ad003649947c18099188a2ce204cc00302a6187432b4029801a00a2045c57911a5021e006800b1a6d02161778b4880fb1ccc37288d501a22d72036c8c717950176006864480af00343014025816a0202011c6d507462ce41ba8025140a002c0198a6b258210045e481f9004647ca012c1950daa03cc16c86030802045a011c0230e5642fc5d34023a17e2ea2001c02506360c54192887f255e01e4306806d00fa2b6c8a2800300ba008c02b894b0d46036a011ca57152e07e45c2827b02f2008c16283490f961ebc158822b260e0212011c27b20ea057c5d0815900462e7404380d113ee002c119947516360fd42ce830c810f0e6415c4023873203749ca87af0141000e03e8adb0006009418d831505ae261c425838326e602c40f491c900464e1a03ec079004a4abc036887f00060c6c18a81f700fa295c5c2931f010b137c5d0407d80f217b4012806d10fe07dc18d8057064e0dc48bb8a5126962862036c87f00f218345d38a6d00ae0804036881315b501b65d3805700f221fc8a28aa906de45dc2f7928c8007009418d83150e361adc38e887f255e01b498f82d70d9204e4187830d15b607bc11580790bda000c5d38a6d00ae08041b881ec80f3016c9cc40038e5617b4001805706e21eac0ea81ec800718341cc8ba10d0a1c440018b9d08be116a036c87f07324abc35b805b06360c54036805d00fa0814193860d0e622e1413d81f715b61b1c5d1916f0f961f243d780790a461a141159307174101f65d38bf316ca074c5c9406d94ae29ac0e98a5080bb4a8c8a289248047016c18a8325255e0174005806d04ee008c106809680db0174957832500da087430e80eb036901b60568325062a2d5407582ef0dbd0176957832506360c540369203244e08f484e815f00ba047c137820b05c646347bc406d804a016c9578325062a09dc1368185053202f401182a700da05041a98efe80db4abc0f281b70e6e02ac2d581be804b0c9418a831b046e016c01292570635018e01b911480b7018c44f92651022080c02b928d06360c94036887f006e0034179831502c22484957860f01a200dc126800d24ca189405b91a10ec6429c40288670566111c115805b0b1e08d413c8797108609341398d690f62330c821406d806e495a031c00d064a00dc0b0831b062a254202bc07d064e117c192806300ae29aa031c45f00c601f4036832713b2119c946406d864e29bc192831b062a49943f48a6b10fe18340428a51263e0b5c53392af0a121a141b8806d12964d2c389916080db1ccc193839307561f4c3ea806d10821b8c35d850b070a29a2042c32724ca29ac18d83250fd221fc9fd92ae80fb))) (q (q (ReplayFast.packedGroup 6 0x5c027861700460b4480f400b809a001c597800b08c62cc2026c04d00ba00bc02ac02302d10136026800d000a3bfa026c4710c950066011801e800b008c00f801905d60064002805d00320bac0eb845f218e008c00b83408033008c026400f801e0064478405398e6289a028c00d0db1013e0069114807745140104003800600ea025c0030139011e00181dc807f000c07740398006011a01bc003183900ce001942a8057000c73d40218006032200dc00313b1002e4f780038006499401f802a8007012c001800b0bd629840108bcb09c22f0c0dc8b228007024c00d8003269200e2005c003269200cc01583150036002c9e6837124de00da025c033012600ac18a801b009e00e40258a61178e2e2435d87d510824f341b883588097006c049804f007200cc015831508c2298c5e9820102862cc201ccbd908c22f3201bc99d18fd00ce01580330036000c5cd846126922e72015c03700561684001820d001603c2015c00b22621c54508820d000600ac9a8809709ae002c10693f3139500de01b820d003600e4025404f80064d22021c5ef178500e6001826c806f000c1d9402d801a0882013c13b00c900960069219028d005e4a380230036001c00b808d08e2003457189f714ae2e6c5ce805500e6034c07f87670ec61e6c8538025004e00b40738e0d1c0610e420f8dc7052238145ab90ad204210248f8402d8036005c003802308e22e7457189f714ae01cc069805501fe1d9c3cd8763214e009410a8027862a008c571800d045644941318b570b46014a012c01b002e27dc0038471173a034c02a802315c6295c03980ff0eca1df45cd808d004a45145d48b250be202dc0068e131ba2075c02d402580462b8c4fb80731736003454b80b5004a2ea406487dd1649009654b800d004a19f45cf4025816a04ec28a9327027a0d844b78ba2802f0e8c00d8017012200dc18a8023000e11c40168039009e00943b487d919fe009a012c01b004a22a483c8a9e804b00945164039806e0cc4016800708e2005c01b83150046006c01c8aa91152263201cc023006e0c540038471005a010c00681ab002e00e4287811914d22f4c0818bee8087006ca15806d178100e601b83a3004600b400d801701220c5401c80d706ca19f45c98a5109c22e3201cc745001a0e0c4e0867d238a0254321402d8036005c01b800d13ca27ec0168331140e1ccc0d58074805b27ec4f287451412146404c83311406276450384e113fe1abc0214017806e0c540118007003611c48a28017009e014401c8733005a017ca0e91c71cf5017e00b8203006e0c540038471228a014401c8cff0fb61dac011804f01a6298c578807301f602dc5984051866200da027c01b28562f045c18bcc802f45140038471006e005c013c3310071005e00d914514121cbc01b831513b208041d687d3214e001c23889fd13f608243a28023001a1a7c00b829901ce137c0cc8a010a4e009a00bc02313d2003488a8215002e27ca012c02514c601cc57840398746008c19280388087137c500403980362bec5038bf714ba2e0c5eb40378046006c4d7402d9412080c1d1802315fa0d8c1d687db0ed629bc01b802d0e7e00345e68039155602d402f908916cd00e639f9160806f008c01b8afc805b2fdc016808f14dd00de22f847114de22840698bd8805b2f34101802307460c941d687db0ed600349328aab004a2f6401680370a1614544c4816108e22f8c5a381b9133e1a4a01bcbcd00460e8c1928aab15fa227403b8088805b2f345558bf1066a2cf2011c0610086013c0168b3b00720e8c02d926513de080c67f87d3214e1cbc36a8037001a1d140b080631662008c587806900fa201c89280af264201bc59b822b0412061c29081cd04a1013e01b800d02c2010c01680390746016c3978371074e1f5442087d3214e1f6c40586d5001a49943a28063009e01448e38022809f1b544fd8a0713fa27cc02791b923764e5498583f9140627d44458378808700b401c83a300b600dc00692650e8a0584031804300ce01841f8806900d627ec50389fd13e6279439980dd06de22f419a87d3140601c44b7838313e901ae101805104ae03f4399876915521f649e0406993de2cec028819a80cf010c006874500c600dc0b0802d00720e8c02d839324ca22745048b3d17ee2aac5b38bd9137e080c05980510e66183c3eb87db0fa645fc07c811b0f82429c038845f00de08ac0b38b95065209cc13c832f16fe29bc0ab8687025201fa021c00d0e8a018c01b8161005a00e41d1805b24ca45145048b3d17ee2f645e680510e6602dc2318256807300e49928043152e49944fb8b9b016a2ea428c8055005a2e9c0068b250eea03242f8831d1d52147446b404380724c9493289f700aa2ea401b800d0e8a05840318b9d00a22e6c5ab81eb164a02dc2f880fd00861d8c5d190a700ce0aa49ca827928ca2e12033c361124a1e7c2da405583fe295a027c9fb13de17c45044039a66e49944fb8a5703fe013c01b800d02c22e6c5929265228a22b45ce89f716ae0034021808117461d8c4b7851f214e0b949ca8385170900b639f8037067a00b435a4023a4ca18945e68b9b165e2984098802307e100b601b800d24c1008e0168023130a00dc0068958805b008c01b8201029e1f6c3b5800d24ca00b401c8a07016e02040b08bd68073) (ReplayFast.packedGroup 5 0x31200ac67d002645149b781b4800b19f400a8013000200ec497862d16da00142568084800b010c00240158026451401086fd125d004e30080870df6160402886de80233de445f892e801b003402b8000800b00145ef400f800a00fa006c0050801002e00283c4801300140048001003a3e0c9638029000e039c7988277256a0d440d78c831fba19e402940098b0a4aa400480e7000e10cc21791211cdd002693685e7001238cc7388e6f084610bc7348007027e399c82685851c4a093c9418dc71a6212a40b68a73191a3bfc3c38e5e8013179c219843b000e3c7c31694311fba04fc7e1904d0b0a4a0c704891f14e5000e002804b17bd0006000800b1f7d000679180031c1a00041e5800d001e127c2538fdb1fbe19641bb8009184e05c40238478801f00140018e0d002a00347918fe1184e340a005d04d0001000e001806f00020bb448a4003801e002c001400f801a3e840058fbf01ea3c8a006c2ed0001002e9648001801a00040178fe080033b440008fbf1e46002c70684ab09050006008800b1e46003c7968fe11da2383401882270f261dcc3ae8ab9000212a42478fde8023002c020400f805e00360058ed11c1a3e840b5800d001e3f1c0058ed11c1a3e840b580111fc2098413b8a2680233b440058e0d02d601ec33c801b0016383494e80e701ed003e768800b1c1a3e840b5803100b23c8c5b4825b175a15142a18ab91f7e131c3ac8fdb0e9a4a442628012801b000c530400b9da2007c0068fe1001600e47e3858b00223e840078f2280233b4400f800d1fc2002c01c8fc7049a2ba47918f5f007a0b8400882272622136c4d440119da23c8c01e8ae91ebe007c0068fe1001600e47e3824d1f1e089c988877901061e2a005c00b1f7d0036135929f1f423c8c7df800503160032007c03d0d4631f2006c0151fc1002e768801f049a3d147914009800a0052001cfbf1e4615e40018ed119da1fac3ca800b0116002491e400b9e4615e401a806f044a3cb412d802f1f41002604581950041000e0018fbf1e4615e473984790f5a002411787eb0f2a0bbc0cf8fb08013127c6508fda8007012401b8002800b00643a28009009e01540118033000a00340058eff125e003c0128a2705d2052a005c0090046002c002800d005638347028dc7084e005a004c03301ce01142bf80090e8a0922004c0330afe1edc0088023001a002c00280e7124e0114004819d0549005e02e845f00462bbc00b82150b3600b2019c00d0046002c0028479006631dc002800d0c4a38347028de10b9a285c2fa400b81720134598800b08be008c02683f9158e005c58b822d161e1d14325800b08be)) (q (ReplayFast.packedGroup 1 0x6000800b0007001400991450022451401082eb0cea0e0c1c48015000a002433e80131dfe2d2432b8017000e043400780270005005e17580050012) (ReplayFast.packedGroup 0 0x686750cfa4cfc000800300ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27556 : (runProg 6 (evenMask 217) (s27556,get4 s27556 0) p27556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z7665,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z4862 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,(R Z5796 u102 102),Z1894,Z1894⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6795 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z173,(R Z3976 u76 76),Z173,Z173⟩,⟨Z1048,(R Z5031 u76 76),Z1048,Z1048⟩,⟨Z2107,Z6075,Z2107,Z2107⟩,⟨(R u122 Z3012 122),Z6979,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R Z379 u24 24),Z4206,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1369,(R Z5283 u102 102),Z1369,Z1369⟩,⟨(R Z2342 u111 111),Z6311,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3227,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4570 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1532 90),(R Z5619 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6562,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3458,Z7459,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,Z7752,(R u65 Z28 65)⟩,⟨(R Z885 u26 26),(R Z4924 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R u127 Z2852 127),(R Z6884 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,(R (R Z5150 u36 36) u100 100),Z1094,Z1094⟩,⟨(R u44 Z2140 44),Z6127,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3080,Z7014,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z423 1),(R Z4292 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1404,Z1404⟩,⟨(R u112 Z2378 112),(R (R Z6374 u24 24) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3257 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4622,Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6619,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7510 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R (R Z4950 u76 76) u86 86),Z961,Z961⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2906,(R Z6910 u82 82),Z2906,Z2906⟩⟩,⟨⟨Z284,(R (R (R Z4084 u36 36) u76 76) u100 100),Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z5195 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u122 Z2182 122),Z6163,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3140 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4368,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1445 u76 76),(R (R Z5383 u86 86) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6434,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7276 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z715,Z4692,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,(R Z6714 u82 82),Z2695,Z2695⟩,⟨Z3575,(R (R Z7532 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z990,Z990⟩,⟨Z2033,Z6022,Z2033,Z2033⟩,⟨(R u113 Z2955 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5257,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u44 Z2258 44),(R Z6219 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3201,Z7122,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4514 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5467 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6498,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4748 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R (R Z5772 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R (R Z7564 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z7688,(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4867 u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1917,(R Z5802 u102 102),Z1917,Z1917⟩,⟨Z2806,(R (R Z6802 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z190 u100 100),(R Z3986 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1070 u86 86),(R Z5055 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2112,Z6094,Z2112,Z2112⟩,⟨(R u63 Z3030 63),Z6986,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z390,Z4243,Z390,Z390⟩,⟨Z1383,Z5311,Z1383,Z1383⟩,⟨(R Z2347 u111 111),Z6319,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),(R Z7195 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4584 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1539 90),Z5661,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2596 49),Z6575,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z7494 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7766,(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R (R Z4928 u76 76) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1935,Z5850,Z1935,Z1935⟩,⟨Z2871,Z6891,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),Z4044,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),(R (R Z5155 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2149 44),Z6135,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3101 122),Z7032,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5365 u86 86),Z1414,Z1414⟩,⟨(R u112 Z2390 112),(R (R Z6386 u24 24) u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,(R Z7227 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z696,Z4630,Z696,Z696⟩,⟨Z1629,(R (R Z5716 u36 36) u100 100),Z1629,Z1629⟩,⟨Z2665,Z6639,Z2665,Z2665⟩,⟨Z3531,(R (R Z7515 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R Z4982 u76 76) u102 102),Z967,Z967⟩,⟨Z2004,Z5990,Z2004,Z2004⟩,⟨(R Z2910 u88 88),Z6917,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4092 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1248,(R Z5205 u86 86),Z1248,Z1248⟩,⟨(R u44 Z2193 44),(R Z6187 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3154 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4432 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1468,(R (R Z5389 u86 86) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2515 49),Z6455,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7294,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z719,Z4708,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),Z6719,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3591,(R (R Z7539 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1006,Z1006⟩,⟨(R (R Z2051 u36 36) u48 48),Z6042,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z6951 u24 24) u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4152 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1326 90),Z5265,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R Z6227 u82 82),Z2300,Z2300⟩,⟨(R u122 Z3209 122),Z7133,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u44 Z574 44),Z4522,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1508,(R Z5589 u102 102),Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6522,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R (R Z7399 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4774 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R (R Z5777 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2756,(R Z6761 u82 82),Z2756,Z2756⟩,⟨Z3639,Z7591,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7706,(R u65 Z20 65)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨(R Z1922 u102 102),(R Z5815 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6826,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z4000,Z194,Z194⟩,⟨Z1075,(R (R Z5128 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2122,Z6107,Z2122,Z2122⟩,⟨(R u127 Z3051 127),Z6997,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,(R (R Z5318 u86 86) u102 102),Z1392,Z1392⟩,⟨Z2358,(R (R Z6358 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4592 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R (R Z5669 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6587,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R (R Z7501 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,Z7815,(R u1 Z37 1)⟩,⟨Z935,(R Z4934 u76 76),Z935,Z935⟩,⟨Z1939,Z5954,Z1939,Z1939⟩,⟨(R Z2884 u24 24),(R Z6902 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z249,(R Z4052 u76 76),Z249,Z249⟩,⟨(R Z1151 u24 24),(R Z5159 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u122 Z2168 122),Z6143,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3112 122),(R Z7040 u82 82),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4312 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6402,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7245 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R Z1654 u88 88),(R Z5723 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2678,Z6662,Z2678,Z2678⟩,⟨Z3542,(R (R Z7520 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨Z973,(R (R (R Z4992 u36 36) u76 76) u100 100),Z973,Z973⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4104 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),Z5236,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6198 u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3165 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4478 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1480,(R Z5409 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6467,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z7309 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z723,Z4732,Z723,Z723⟩,⟨(R Z1735 u36 36),(R (R Z5762 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),Z6729,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R (R Z7546 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5021 u76 76) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u112 Z2064 112),Z6050,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3002 122),(R (R Z6956 u24 24) u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5269 u36 36) u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2326,Z6271,Z2326,Z2326⟩,⟨(R u122 Z3214 122),Z7159,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u44 Z583 44),Z4550,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1515,Z5601,Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z6538,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7403 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R Z4794 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R (R Z5782 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2773,Z6766,Z2773,Z2773⟩,⟨Z3645,Z7639,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7741,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1927,Z5825,Z1927,Z1927⟩,⟨(R u127 Z2846 127),Z6840,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4012 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,(R Z5139 u102 102),Z1084,Z1084⟩,⟨Z2135,Z6118,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z7007,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4282 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1400,(R (R Z5343 u86 86) u102 102),Z1400,Z1400⟩,⟨Z2368,(R (R Z6367 u24 24) u88 88),Z2368,Z2368⟩,⟨(R u127 Z3252 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z4610 u102 102),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5707,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6602,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z7505 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z949,(R (R Z4941 u76 76) u86 86),Z949,Z949⟩,⟨Z1943,(R Z5963 u82 82),Z1943,Z1943⟩,⟨Z2896,(R Z6906 u82 82),Z2896,Z2896⟩⟩,⟨⟨Z264,(R Z4074 u76 76),Z264,Z264⟩,⟨Z1168,Z5169,Z1168,Z1168⟩,⟨(R u122 Z2172 122),Z6155,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3125 63),(R Z7047 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,Z4340,Z459,Z459⟩,⟨(R u90 Z1431 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6415,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u127 Z3292 127),(R Z7254 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z710,Z4668,Z710,Z710⟩,⟨Z1659,Z5727,Z1659,Z1659⟩,⟨Z2686,Z6691,Z2686,Z2686⟩,⟨Z3559,(R (R Z7525 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R (R Z5003 u76 76) u102 102),Z980,Z980⟩,⟨(R Z2027 u111 111),Z6007,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6938,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4120 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1264 90),Z5245,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2241 u111 111),(R Z6207 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3192,Z7108,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z519 15),Z4502,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,Z5463,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6483,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R Z7313 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5767 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),Z6741,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R (R Z7554 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R (R Z5027 u76 76) u102 102),Z1023,Z1023⟩,⟨Z2084,Z6062,Z2084,Z2084⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6972,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R Z374 u24 24),Z4184,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1349,(R (R Z5274 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2330,Z6299,Z2330,Z2330⟩,⟨(R u122 Z3220 122),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4560 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1522 u26 26),(R (R Z5610 u36 36) u100 100),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3446,(R (R Z7409 u24 24) u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z759 15),Z4852,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5789 u102 102),Z1871,Z1871⟩,⟨Z2781,(R (R Z6779 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3661,Z7648,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,Z7671,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4863 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,(R Z5797 u102 102),Z1896,Z1896⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6796 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z179,Z3978,Z179,Z179⟩,⟨Z1063,(R Z5033 u76 76),Z1063,Z1063⟩,⟨Z2108,Z6078,Z2108,Z2108⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨Z380,(R (R Z4214 u36 36) u100 100),Z380,Z380⟩,⟨Z1375,(R Z5284 u102 102),Z1375,Z1375⟩,⟨(R Z2343 u111 111),Z6314,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7190 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4572 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1533 90),(R Z5623 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7472,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z7755,(R u65 Z29 65)⟩,⟨(R Z886 u26 26),(R Z4925 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1932,Z5831,Z1932,Z1932⟩,⟨Z2855,Z6886,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5151 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2141,Z6130,Z2141,Z2141⟩,⟨(R u44 Z3091 44),Z7018,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R (R Z5354 u86 86) u102 102),Z1411,Z1411⟩,⟨Z2384,(R (R Z6375 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,Z4624,Z693,Z693⟩,⟨Z1606,(R (R Z5712 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3525,(R (R Z7512 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,(R (R (R Z4956 u36 36) u76 76) u100 100),Z964,Z964⟩,⟨Z1978,Z5979,Z1978,Z1978⟩,⟨(R Z2907 u88 88),(R Z6911 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4086 u76 76) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),(R Z5196 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2184 u108 108),(R Z6174 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4422,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R (R Z5385 u86 86) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6438,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z7281 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),Z6715,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3578,(R (R Z7535 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2034,Z6023,Z2034,Z2034⟩,⟨(R u113 Z2956 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4142,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1320 90),(R (R Z5258 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6222 u82 82),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R Z3202 u58 58),Z7126,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4516 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R (R Z5470 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6499,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z7350,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4757,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R (R Z5773 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6752 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7691,(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4877,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),(R Z5804 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z3988 u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R (R Z5063 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2113,Z6095,Z2113,Z2113⟩,⟨(R u127 Z3045 127),Z6990,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z392,(R Z4262 u86 86),Z392,Z392⟩,⟨Z1388,(R Z5315 u86 86),Z1388,Z1388⟩,⟨Z2348,Z6323,Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7196 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4586 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R (R Z5664 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6578,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R (R Z7495 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z7774,(R u65 Z34 65)⟩,⟨Z917,(R Z4929 u76 76),Z917,Z917⟩,⟨Z1936,Z5861,Z1936,Z1936⟩,⟨Z2880,Z6893,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5156 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u44 Z2151 44),Z6138,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3106,Z7034,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R Z4306 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1418 u26 26),(R Z5368 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2399 u102 102),(R (R Z6390 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3265 63),(R Z7228 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z697,Z4638,Z697,Z697⟩,⟨(R Z1630 u24 24),(R Z5717 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2669,Z6643,Z2669,Z2669⟩,⟨Z3536,(R (R Z7516 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z4984 u76 76),Z969,Z969⟩,⟨Z2006,Z5991,Z2006,Z2006⟩,⟨(R Z2911 u88 88),(R (R Z6918 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4096 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1251,(R Z5207 u86 86),Z1251,Z1251⟩,⟨Z2229,(R Z6191 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z492,Z4464,Z492,Z492⟩,⟨Z1470,(R Z5390 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6459,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨Z720,Z4724,Z720,Z720⟩,⟨Z1712,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨Z2700,Z6721,Z2700,Z2700⟩,⟨Z3594,(R (R Z7542 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1016,Z1016⟩,⟨(R (R Z2052 u36 36) u48 48),Z6043,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u122 Z2997 122),(R (R Z6952 u24 24) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4154 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5266,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2317,Z6235,Z2317,Z2317⟩,⟨(R u122 Z3210 122),Z7135,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨Z1509,Z5591,Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z6527,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R (R Z7400 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),Z4777,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R (R Z5778 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2767,(R Z6762 u82 82),Z2767,Z2767⟩,⟨Z3641,Z7633,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7728,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4893,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5817,Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6827,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,(R Z5129 u102 102),Z1081,Z1081⟩,⟨Z2130,Z6110,Z2130,Z2130⟩,⟨(R u127 Z3056 127),Z6998,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1393,(R Z5326 u86 86),Z1393,Z1393⟩,⟨Z2365,(R (R Z6362 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u127 Z3248 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4596 u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5670 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6590,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R (R Z7502 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,Z7828,(R u1 Z38 1)⟩,⟨Z940,(R Z4935 u76 76),Z940,Z940⟩,⟨Z1940,Z5958,Z1940,Z1940⟩,⟨Z2886,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z261,(R (R Z4058 u76 76) u86 86),Z261,Z261⟩,⟨(R Z1153 u24 24),(R Z5160 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2169,Z6146,Z2169,Z2169⟩,⟨Z3115,(R Z7041 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4330 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1425,Z1425⟩,⟨(R u112 Z2494 112),Z6410,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3271 63),(R Z7246 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z706,Z4652,Z706,Z706⟩,⟨Z1655,(R Z5724 u102 102),Z1655,Z1655⟩,⟨Z2680,Z6663,Z2680,Z2680⟩,⟨Z3543,(R (R Z7522 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z974,(R Z5000 u76 76),Z974,Z974⟩,⟨Z2016,Z5999,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6933,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4112 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),(R (R Z5237 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6199 u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3166 127),Z7097,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4482,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,(R Z5411 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z6471,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z7310 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4733 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u36 36),(R (R Z5763 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6731 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R (R Z7548 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R Z1020 u82 82),(R (R Z5022 u76 76) u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u112 Z2065 112),Z6054,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z3003 122),(R (R Z6957 u24 24) u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1341,(R (R Z5270 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2327,Z6279,Z2327,Z2327⟩,⟨(R u122 Z3215 122),Z7161,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6539,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R (R Z7404 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4803 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2775,Z6767,Z2775,Z2775⟩,⟨Z3647,Z7644,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7742,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4919 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,⟨(R u127 Z2847 127),Z6842,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4014 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,Z5146,Z1085,Z1085⟩,⟨Z2136,Z6119,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z7009,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4284 u86 86),Z406,Z406⟩,⟨Z1401,(R Z5345 u86 86),Z1401,Z1401⟩,⟨(R Z2370 u48 48),(R (R Z6370 u24 24) u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3253 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z4612 u102 102),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6603,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R (R Z7506 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z950,Z950⟩,⟨Z1944,Z5970,Z1944,Z1944⟩,⟨Z2897,(R Z6907 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z267,(R Z4076 u76 76),Z267,Z267⟩,⟨Z1174,Z5180,Z1174,Z1174⟩,⟨(R u122 Z2179 122),Z6158,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3127 63),(R Z7051 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,Z4348,Z472,Z472⟩,⟨(R u90 Z1433 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z6418,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7255 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z711,Z4676,Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,Z6695,Z2688,Z2688⟩,⟨Z3560,(R (R Z7527 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,(R Z5009 u76 76),Z984,Z984⟩,⟨(R Z2028 u111 111),Z6014,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6939,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4122,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1280,Z5246,Z1280,Z1280⟩,⟨(R u44 Z2245 44),(R Z6210 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3198 u58 58),Z7112,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6486,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7316 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4742 u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5768 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6742,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R (R Z7555 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3886,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z5028 u76 76) u102 102),Z1025,Z1025⟩,⟨Z2086,Z6063,Z2086,Z2086⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6974,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R Z376 u24 24),Z4186,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1355,(R (R Z5275 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2331,Z6303,Z2331,Z2331⟩,⟨(R u122 Z3221 122),(R Z7176 u82 82),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4562 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1525 u26 26),(R (R Z5614 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2568 113),Z6555,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7411,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R Z5790 u102 102),Z1873,Z1873⟩,⟨Z2790,Z6791,Z2790,Z2790⟩,⟨Z3663,Z7649,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7683,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z4865 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R Z5799 u102 102),Z1897,Z1897⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6798 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z188 u76 76),Z3980,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,(R Z5039 u76 76),Z1064,Z1064⟩,⟨Z2109,Z6086,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6983,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z383,Z4222,Z383,Z383⟩,⟨Z1381,Z5289,Z1381,Z1381⟩,⟨(R Z2344 u111 111),Z6315,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7191 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4578 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z5653 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6570,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3464,(R (R Z7489 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,Z7757,(R u65 Z30 65)⟩,⟨Z887,(R Z4926 u76 76),Z887,Z887⟩,⟨Z1933,Z5838,Z1933,Z1933⟩,⟨Z2859,(R (R Z6887 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R (R Z5152 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2145,Z6131,Z2145,Z2145⟩,⟨(R Z3093 u58 58),Z7020,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1412,Z1412⟩,⟨(R u112 Z2386 112),(R (R Z6378 u24 24) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3261 127),(R Z7215 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,Z4626,Z694,Z694⟩,⟨(R Z1627 u24 24),(R (R Z5714 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2654,Z6623,Z2654,Z2654⟩,⟨Z3527,(R (R Z7513 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z965,(R Z4980 u76 76),Z965,Z965⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨(R Z2908 u88 88),(R Z6914 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4088 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R Z5197 u86 86),Z1235,Z1235⟩,⟨Z2189,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4426,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,(R (R Z5387 u86 86) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6442,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7290 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z717,Z4700,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),Z6716,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3585,(R (R Z7536 u24 24) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1004,Z1004⟩,⟨Z2040,Z6030,Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5259 u102 102),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6223 u82 82),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R Z3203 u58 58),Z7129,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4518 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R (R Z5471 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6503,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z7351,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4758 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R (R Z5774 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,(R Z6753 u82 82),Z2750,Z2750⟩,⟨Z3635,Z7578,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,Z7695,(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4883,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1919 u102 102),(R Z5805 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3992,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2116,(R Z6102 u82 82),Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z6993,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z394,(R Z4266 u86 86),Z394,Z394⟩,⟨Z1389,(R Z5316 u86 86),Z1389,Z1389⟩,⟨Z2356,(R (R Z6350 u24 24) u88 88),Z2356,Z2356⟩,⟨(R u63 Z3242 63),(R Z7200 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4588 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R (R Z5665 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R (R Z7498 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7801,Z35⟩,⟨Z922,(R Z4930 u76 76),Z922,Z922⟩,⟨Z1937,Z5879,Z1937,Z1937⟩,⟨(R Z2881 u24 24),Z6899,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z4048,Z244,Z244⟩,⟨Z1141,(R Z5157 u102 102),Z1141,Z1141⟩,⟨Z2154,Z6139,Z2154,Z2154⟩,⟨(R u122 Z3108 122),(R Z7038 u82 82),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4308 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1421 90),(R Z5371 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6394 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7235 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4640,Z702,Z702⟩,⟨(R Z1631 u24 24),(R Z5719 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u36 36),Z6647,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,(R (R Z7518 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z4989 u76 76),Z970,Z970⟩,⟨Z2007,Z5994,Z2007,Z2007⟩,⟨Z2912,Z6921,Z2912,Z2912⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4098 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1254,(R (R Z5212 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2230,(R Z6194 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4466,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1471,(R Z5392 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6462,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,Z7305,Z3318,Z3318⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R Z1733 u36 36),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2706 49),Z6723,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R (R Z7543 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5019 u36 36) u76 76) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2053 u36 36),(R (R Z6046 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z6953 u24 24) u88 88),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5267,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2318,(R (R Z6238 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨(R u44 Z580 44),Z4542,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1510,(R (R Z5598 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6534,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,(R (R Z7401 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4782,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R (R Z5780 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2768,Z6764,Z2768,Z2768⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7730,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4909 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1925,Z5818,Z1925,Z1925⟩,⟨(R u127 Z2840 127),Z6836,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4006,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,Z5136,Z1082,Z1082⟩,⟨Z2133,(R (R Z6114 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u127 Z3057 127),Z6999,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4278 u86 86) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,(R Z5341 u86 86),Z1394,Z1394⟩,⟨Z2366,(R (R Z6363 u24 24) u88 88),Z2366,Z2366⟩,⟨(R u127 Z3249 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4600 u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5671 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6591,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R (R Z7503 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4936 u76 76),Z941,Z941⟩,⟨Z1941,Z5959,Z1941,Z1941⟩,⟨Z2888,(R Z6904 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z262,(R (R Z4060 u76 76) u86 86),Z262,Z262⟩,⟨(R Z1154 u24 24),Z5166,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u122 Z2170 122),Z6147,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3122 u108 108),(R Z7043 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4332 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1427,Z1427⟩,⟨(R u112 Z2495 112),Z6411,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u63 Z3273 63),(R Z7249 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,Z4656,Z708,Z708⟩,⟨(R Z1656 u88 88),Z5725,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2682,Z6666,Z2682,Z2682⟩,⟨Z3553,(R (R Z7523 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z978,(R Z5001 u76 76),Z978,Z978⟩,⟨(R Z2024 u111 111),Z6003,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6935,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4116 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),Z5240,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6202 u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3177,Z7101,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4490,Z512,Z512⟩,⟨Z1482,Z5436,Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z6478,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R (R Z7311 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R Z4734 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,(R (R Z5765 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2731 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R (R Z7549 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨(R Z1021 u88 88),(R (R Z5023 u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u112 Z2076 112),Z6058,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6960,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z357,Z4178,Z357,Z357⟩,⟨Z1343,(R (R Z5271 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2328,Z6283,Z2328,Z2328⟩,⟨(R u122 Z3216 122),Z7168,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z586,(R (R (R Z4556 u36 36) u100 100) u102 102),Z586,Z586⟩,⟨Z1520,Z5607,Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6543,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7407 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4839 u36 36) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1815 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2776,Z6768,Z2776,Z2776⟩,⟨Z3649,Z7645,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,Z7746,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,Z5827,Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z6846,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1086,Z1086⟩,⟨(R u44 Z2137 44),Z6122,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,Z7010,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4288 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z5350 u86 86),Z1402,Z1402⟩,⟨(R u112 Z2375 112),(R (R Z6371 u24 24) u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3254 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4616 u102 102),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5709 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6607,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7508 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z951,(R (R (R Z4943 u76 76) u86 86) u102 102),Z951,Z951⟩,⟨Z1948,(R (R Z5974 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2899,(R Z6908 u82 82),Z2899,Z2899⟩⟩,⟨⟨Z272,(R Z4080 u76 76),Z272,Z272⟩,⟨(R Z1176 u88 88),Z5192,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2180,Z6159,Z2180,Z2180⟩,⟨(R u63 Z3128 63),Z7080,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4352,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1435 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6419,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 Z3294 127),(R Z7263 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z712,Z4684,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5750,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,Z6702,Z2691,Z2691⟩,⟨Z3561,(R (R Z7528 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R Z5010 u76 76),Z985,Z985⟩,⟨(R Z2029 u111 111),Z6015,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2952 113),Z6944,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4124,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨(R u44 Z2246 44),(R Z6211 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3199 u58 58),Z7114,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5465 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6494,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R Z7317 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),(R Z4743 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u100 100),(R (R Z5769 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6748 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R (R Z7561 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3895,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1045,(R Z5029 u76 76),Z1045,Z1045⟩,⟨Z2104,Z6066,Z2104,Z2104⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6975,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R Z377 u24 24),Z4188,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,(R (R Z5276 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2338,Z6307,Z2338,Z2338⟩,⟨(R u122 Z3222 122),(R Z7177 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4564 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),(R (R Z5615 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6558,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3452,Z7432,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4860 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,(R Z5791 u102 102),Z1892,Z1892⟩,⟨(R Z2800 u102 102),(R (R Z6793 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3665,Z7650,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7685,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R (R Z4866 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z5801 u102 102),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6799 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3982,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1069,(R Z5054 u76 76),Z1069,Z1069⟩,⟨Z2110,Z6090,Z2110,Z2110⟩,⟨(R u63 Z3025 63),Z6984,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z386,Z4242,Z386,Z386⟩,⟨Z1382,Z5310,Z1382,Z1382⟩,⟨(R Z2345 u111 111),Z6318,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3235 63),(R Z7193 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4580 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1538 90),(R Z5654 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2594,Z6571,Z2594,Z2594⟩,⟨Z3465,(R (R Z7491 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7764,(R u65 Z31 65)⟩,⟨(R Z888 u26 26),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1934,Z5842,Z1934,Z1934⟩,⟨Z2860,Z6889,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1097 u24 24),(R (R Z5154 u36 36) u100 100),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u44 Z2147 44),Z6134,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3099 122),Z7025,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5364 u86 86) u102 102),Z1413,Z1413⟩,⟨(R u112 Z2387 112),(R (R Z6379 u24 24) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7219 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨(R Z1628 u24 24),(R (R Z5715 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2660,Z6631,Z2660,Z2660⟩,⟨Z3528,(R (R Z7514 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z966,(R (R (R Z4981 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨Z2002,Z5986,Z2002,Z2002⟩,⟨(R Z2909 u88 88),(R Z6915 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4090 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1247,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1247,Z1247⟩,⟨(R u44 Z2191 44),(R Z6186 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3153 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4428,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1464,(R (R Z5388 u86 86) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6454,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z718,Z4706,Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),(R (R Z6717 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3589,(R (R Z7537 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1005,Z1005⟩,⟨Z2046,(R Z6034 u82 82),Z2046,Z2046⟩,⟨(R u122 Z2992 122),(R (R Z6950 u24 24) u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4150 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5261,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2295,(R Z6226 u82 82),Z2295,Z2295⟩,⟨(R u122 Z3208 122),Z7131,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z567,(R Z4520 u102 102),Z567,Z567⟩,⟨Z1504,(R (R Z5472 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6519,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R (R Z7398 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),Z4760,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R (R Z5776 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z6757 u82 82),Z2753,Z2753⟩,⟨Z3637,Z7582,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7697,(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4887,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1920 u102 102),(R Z5806 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3998,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z5079 u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2121,(R Z6103 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3050 127),Z6994,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z397,(R Z4270 u86 86),Z397,Z397⟩,⟨Z1390,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1390,Z1390⟩,⟨Z2357,(R (R Z6354 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3244 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4590 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1550 u86 86),(R (R Z5666 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),Z6586,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R Z7499 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7806,(R u1 Z36 1)⟩,⟨Z934,(R Z4932 u76 76),Z934,Z934⟩,⟨Z1938,Z5915,Z1938,Z1938⟩,⟨(R Z2883 u24 24),(R Z6901 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z247,(R Z4050 u76 76),Z247,Z247⟩,⟨Z1142,(R Z5158 u102 102),Z1142,Z1142⟩,⟨Z2167,Z6142,Z2167,Z2167⟩,⟨(R u122 Z3110 122),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4310 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1422 90),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7236 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z704,Z4646,Z704,Z704⟩,⟨(R Z1653 u88 88),(R Z5722 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2671 u36 36),Z6659,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3540,(R (R Z7519 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3826,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z972,(R Z4991 u76 76),Z972,Z972⟩,⟨Z2009,Z5995,Z2009,Z2009⟩,⟨(R u49 Z2927 49),Z6929,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R Z4100 u76 76),Z300,Z300⟩,⟨(R Z1256 u26 26),Z5219,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2231,(R Z6195 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3164 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z503,Z4470,Z503,Z503⟩,⟨Z1478,(R Z5395 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6463,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7308 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R Z1734 u36 36),(R (R Z5761 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R (R Z7544 u24 24) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z6047 u24 24) u88 88),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R Z6955 u24 24) u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2319,Z6255,Z2319,Z2319⟩,⟨Z3212,Z7150,Z3212,Z3212⟩⟩,⟨⟨(R u44 Z581 44),Z4548,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1514,(R Z5599 u102 102),Z1514,Z1514⟩,⟨(R u49 Z2542 49),Z6535,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R (R Z7402 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R (R Z5781 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2769,(R (R Z6765 u24 24) u88 88),Z2769,Z2769⟩,⟨Z3644,Z7637,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,Z7733,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1926,Z5821,Z1926,Z1926⟩,⟨(R u127 Z2841 127),Z6837,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4010 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,(R (R Z5138 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2134,(R (R Z6115 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z7001,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4280 u86 86) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1399,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨Z2367,(R (R Z6366 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z683,(R Z4604 u102 102),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6594,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7504 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R (R Z4939 u76 76) u86 86),Z948,Z948⟩,⟨Z1942,(R Z5962 u82 82),Z1942,Z1942⟩,⟨Z2891,(R Z6905 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z263,(R Z4072 u76 76),Z263,Z263⟩,⟨Z1167,Z5167,Z1167,Z1167⟩,⟨Z2171,Z6154,Z2171,Z2171⟩,⟨Z3124,(R Z7046 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z455,(R Z4336 u102 102),Z455,Z455⟩,⟨Z1429,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1429,Z1429⟩,⟨(R u112 Z2496 112),Z6414,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u127 Z3291 127),(R Z7251 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,Z4664,Z709,Z709⟩,⟨(R Z1657 u88 88),Z5726,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2684,Z6667,Z2684,Z2684⟩,⟨Z3557,(R (R Z7524 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R (R Z5002 u36 36) u76 76) u100 100),Z979,Z979⟩,⟨(R Z2025 u111 111),Z6006,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6937,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4118 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1262 90),Z5244,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6203 u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3186,Z7107,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),Z4494,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z5454 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6479,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R (R Z7312 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4740 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5766 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z6738,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R Z7550 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5026 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6059,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6971,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z366,Z4180,Z366,Z366⟩,⟨Z1344,(R (R Z5272 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2329,(R (R Z6294 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3217,(R Z7173 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z618,(R (R Z4558 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1521 u26 26),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2548 49),Z6546,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R (R Z7408 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z4849 u36 36) u100 100),Z758,Z758⟩,⟨Z1817,(R (R Z5788 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2778,Z6776,Z2778,Z2778⟩,⟨Z3651,Z7646,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,Z7750,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4921 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,Z5829,Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z6861,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z5149 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u44 Z2138 44),Z6123,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,Z7012,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z5352 u86 86),Z1403,Z1403⟩,⟨(R u112 Z2377 112),(R (R Z6373 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3256 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z4618 u102 102),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5710 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R (R Z7509 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z952,(R (R Z4944 u76 76) u86 86),Z952,Z952⟩,⟨Z1950,(R (R Z5975 u24 24) u88 88),Z1950,Z1950⟩,⟨Z2902,(R Z6909 u82 82),Z2902,Z2902⟩⟩,⟨⟨Z275,(R (R (R Z4082 u36 36) u76 76) u100 100),Z275,Z275⟩,⟨(R Z1177 u88 88),(R Z5193 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u122 Z2181 122),Z6162,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3137 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z481,Z4364,Z481,Z481⟩,⟨Z1438,(R (R Z5382 u86 86) u102 102),Z1438,Z1438⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6426,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3295 127),(R Z7270 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,Z4688,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),Z6703,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3572,(R (R Z7529 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R Z5011 u76 76),Z986,Z986⟩,⟨Z2030,Z6019,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4126 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1315 90),(R (R Z5248 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2252 44),(R Z6218 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3200 u58 58),Z7118,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5466 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6495,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7318 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z4744 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R (R Z5771 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6749 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R Z7562 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z3974 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1046,(R Z5030 u76 76),Z1046,Z1046⟩,⟨Z2105,Z6070,Z2105,Z2105⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6978,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4190 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5282 u102 102),Z1366,Z1366⟩,⟨Z2339,Z6310,Z2339,Z2339⟩,⟨Z3223,(R Z7185 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z643,(R (R Z4568 u36 36) u100 100),Z643,Z643⟩,⟨Z1530,(R (R Z5616 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u113 Z2570 113),Z6559,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4861 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R Z5795 u102 102),Z1893,Z1893⟩,⟨(R Z2801 u86 86),(R (R Z6794 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3668,Z7660,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27556 ok27556)
