import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 7674692286165279014920) (lf 57349)) (node (lf 57728185999399) (lf 138551552344160) (lf 936856481612562500) (lf 57728185999399)) (node (lf 1477237857751449608) (lf 7600878308063751618604) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 9224444023324234301610) (lf 882796792805621798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3227987) (lf 7674728321559367811092) (lf 1138699)) (node (lf 855780147877691534) (lf 105559559241744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 131953878499386) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896947) (lf 122610043519032) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691192343) (lf 107213926793232) (lf 118760409694244) (lf 3691192343)) (node (lf 66524816023607) (lf 963875879145439256) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 981902372954128470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 1062958370959122502) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1564833) (lf 1080958476085649452) (lf 7674692312553558081592) (lf 1564833)) (node (lf 139100905906333) (lf 94569274638376) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892581) (lf 909832138022010900) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1062970471157170268) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3211569) (lf 8117459179931387346952) (lf 1597575)) (node (lf 101166412513416) (lf 10469212176) (lf 936857581124190278) (lf 101166412513416)) (node (lf 15906463941) (lf 9150512896649229615148) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 860288695306485802) (lf 15906726061) (lf 15906726061))) (node (node (lf 1417349) (lf 3318163) (lf 945837292588253204) (lf 1417349)) (node (lf 3020234769) (lf 1135039055815114768) (lf 3020234769) (lf 3020234769)) (node (lf 51132995625029) (lf 119860995244116) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867109) (lf 990895278490615868) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378259) (lf 1597464) (lf 120960775323684) (lf 1946378259)) (node (lf 1116998273120780456) (lf 6420223628153316507676) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 1062972121162809418) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830173) (lf 13826023502) (lf 972888582535069752) (lf 6509830173)) (node (lf 1581121) (lf 102265856147496) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1062930883168428052) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 6936642379230459625480) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 1062924286098735112) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 864785690750451728) (lf 1062968273274765392) (lf 8633913991695816810658)) (node (lf 1695823) (lf 113261375242286) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1062942977796333610) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 3244397) (lf 91266444738596) (lf 5435957263)) (node (lf 11289920815357025861650) (lf 11543085080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785941) (lf 138555109113976) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 945863680263340100) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537051025429) (lf 783715955829489692) (lf 1098997067475222566) (lf 33537051025429)) (node (lf 138001394393267) (lf 7084333436405832597532) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861204) (lf 909801897895477256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 1062963868517261392) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773096719422698307588) (lf 927848737836482614) (lf 972886383780216892) (lf 10773096719422698307588)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 107764957872164) (lf 7047274535) (lf 7047274535)) (node (lf 1157563659344281792) (lf 74773770305544) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 7674674278363839266836) (lf 13355901063)) (node (lf 130304812884139) (lf 12482723856) (lf 1062970465587101788) (lf 130304812884139)) (node (lf 1712209) (lf 981880382721572910) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 122610043469874) (lf 8657969261) (lf 8657969261))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 936849882931986468) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 12214255640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 1099000917779185732) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345237) (lf 1080971124227833896) (lf 909820590197129258) (lf 14832345237)) (node (lf 68723570860077) (lf 9298023790048298139676) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 81370236092436) (lf 778327) (lf 778327)) (node (lf 139104664395965) (lf 1062972121699680338) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100617059360903) (lf 113260637192270) (lf 118759873118268) (lf 100617059360903)) (node (lf 127008023044231) (lf 783720899605282860) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032745) (lf 120959097602084) (lf 8121032745) (lf 8121032745)) (node (lf 3375385) (lf 972870987127537672) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548869) (lf 3162407) (lf 846751503716155400) (lf 548869)) (node (lf 7046766629) (lf 94560952975376) (lf 8117513256112264724548) (lf 7046766629)) (node (lf 12175256455500754599946) (lf 8855256905078282829868) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 1004417077253636134) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171595) (lf 3424597) (lf 882786897804951572) (lf 1171595)) (node (lf 8781505959233624260750) (lf 113256140750864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 116561118134336) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 122607895380024) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 548880) (lf 936857579513495588) (lf 14429642899)) (node (lf 35737953443865) (lf 1135012667535654936) (lf 35737953443865) (lf 35737953443865)) (node (lf 136903762043093) (lf 1117012562409160794) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284664) (lf 936859779543466058) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564827) (lf 11677491246) (lf 9002857885863061717048) (lf 1564827)) (node (lf 9298023808194401632412) (lf 7822194198753371848744) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925351) (lf 945860935041040404) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 1098999263142862940) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3195187) (lf 7748569334452799012872) (lf 1335443)) (node (lf 32438747504683) (lf 783718697226534928) (lf 118760544206918) (lf 32438747504683)) (node (lf 1941707) (lf 9298113870836938735660) (lf 1941707) (lf 1941707)) (node (lf 16980517101) (lf 891817740988891178) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3473761) (lf 1062968269248233492) (lf 3154255887)) (node (lf 7583670289) (lf 981870486713761816) (lf 7583670289) (lf 7583670289)) (node (lf 46734814781461) (lf 14362083414) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 1098983325056270396) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107127819) (lf 107215269134360) (lf 1062970465587003428) (lf 6107127819)) (node (lf 136352328261800) (lf 756690505747988508) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956382669815962) (lf 122604673597448) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 945870277333106768) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346513) (lf 14631329882) (lf 118759604682808) (lf 4362346513)) (node (lf 106115557171361) (lf 117659019165736) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693605) (lf 1099000914557960212) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 8117233999950018412552) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3350935) (lf 118757188206612) (lf 1105927)) (node (lf 1417261) (lf 94564442800144) (lf 1062963868517335120) (lf 1417261)) (node (lf 114912858300615) (lf 131953073193006) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 860288695843356722) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3285391) (lf 891806189405683748) (lf 3422724115)) (node (lf 837769598262853778) (lf 963864884028997656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510599237829) (lf 8043735281518988918842) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147507) (lf 122610043617348) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164982626875818004) (lf 89620667432988) (lf 7231970447087142141994) (lf 10478164982626875818004)) (node (lf 102816351084699) (lf 102265050841116) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 945830694914506760) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245805) (lf 1099000918584492112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348923200854310916) (lf 1116999922186387510) (lf 909830485801779260) (lf 10773348923200854310916)) (node (lf 11953940565910645915652) (lf 954855486422417448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 108858027065380) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 6936723444023752441864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 9002839851673342902292) (lf 13745036271623)) (node (lf 1433647) (lf 14362001424) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9298239972726016966702) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 122607492726834) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 882808885621522468) (lf 10182981044251920580612)) (node (lf 135802102669491) (lf 14227767320) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 963883576398102606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 936857580520210502) (lf 2039929) (lf 2039929))) (node (node (lf 270363) (lf 878301994438541356) (lf 1098997067743658026) (lf 270363)) (node (lf 68723839311901) (lf 954848889352650780) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023)) (node (lf 9445872513899808129212) (lf 120960776134748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486285992611741450374) (lf 963886881576763476) (lf 1062952873401057340) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 100067101294636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 6980100132) (lf 7315742763) (lf 7315742763)) (node (lf 3490073) (lf 9002812823478508863496) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 7674728314962298044424) (lf 1106053)) (node (lf 3825541129) (lf 105557411430416) (lf 118760409989188) (lf 3825541129)) (node (lf 14698537163) (lf 9150422824656682041388) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 122610043371558) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 3359067) (lf 891794097059708948) (lf 11476787339)) (node (lf 7583686701) (lf 1080980466318344208) (lf 7583686701) (lf 7583686701)) (node (lf 133605361377491) (lf 131954281152576) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 882808887433527356) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 113260637044752) (lf 1062958370958917668) (lf 963870385950048390)) (node (lf 11511308769138242404392) (lf 1117012562409111576) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 136354006221012) (lf 1135039055815114848) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410180837560) (lf 118760812568650) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1826967) (lf 864786790463569966) (lf 7748515317645549535288) (lf 1826967)) (node (lf 532543) (lf 9297933724652820332584) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 122610043224084) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 129757338239080) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 9002947931467330224136) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 864783491727163408) (lf 1098987168515031110) (lf 90068884532266470469812234)) (node (lf 15906611409) (lf 1080958476085887020) (lf 15906611409) (lf 15906611409)) (node (lf 139104127590573) (lf 118760074985514) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301985295) (lf 3162467) (lf 1062930883168501780) (lf 5301985295)) (node (lf 7583834129) (lf 774711497837576216) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045589) (lf 131956025983066) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 1004411581708681284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550643867) (lf 119859854393368) (lf 765703203097755686) (lf 12550643867)) (node (lf 67623924949035) (lf 94568469331996) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 828737104602660872) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 122610043715664) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12886220956) (lf 1597536) (lf 7674728343549600366652) (lf 12886220956)) (node (lf 9445602264933595545760) (lf 138549740404776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443613413) (lf 105014769303588) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 765686706262540296) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 7231871355800711905300) (lf 4765048839)) (node (lf 33538124898341) (lf 11677319184) (lf 1062968273408983122) (lf 33538124898341)) (node (lf 131405532717255) (lf 8855256906177794457646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 891817741525762098) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3178869) (lf 93465468026916) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 1116987273641295896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311307415701) (lf 927847082797678656) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 107764958167108) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998020239958036) (lf 11275624488) (lf 9002857878166480322602) (lf 10478164998020239958036)) (node (lf 9224227824150620029082) (lf 119857237147676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 1004423672310235144) (lf 16980353237) (lf 16980353237)) (node (lf 139105067049149) (lf 990907379560972370) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88859811120685952419553314) (lf 107214866743354) (lf 8117504244514963456060) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 9298140890235679752232) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 114355585286180) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326211) (lf 8117315064743311228936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751602697) (lf 3293515) (lf 7674692292762348781588) (lf 2751602697)) (node (lf 7449468967) (lf 16643981328) (lf 7449468967) (lf 7449468967)) (node (lf 6510223377) (lf 12214599734) (lf 6510223377) (lf 6510223377)) (node (lf 132507124990160) (lf 882810542673657912) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117108525670533) (lf 3441023) (lf 945859281344233508) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 16107044888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1135020364117311566) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515448) (lf 118760544133190) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 221207) (lf 954870334929666092) (lf 9002902918560800620594) (lf 221207)) (node (lf 106115557187757) (lf 9150566931048665137180) (lf 106115557187757) (lf 106115557187757)) (node (lf 12987084341976450596896) (lf 860288693830090772) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056887) (lf 129756869156972) (lf 1056887) (lf 1056887))) (node (node (lf 2751782949) (lf 1080980471888609364) (lf 972886384317087812) (lf 2751782949)) (node (lf 4765294601) (lf 116559775957036) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 134153237332004) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 7748461248061741924360) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 8707745983091911983112) (lf 1597573)) (node (lf 101716168335497) (lf 138546786795536) (lf 9003002007648207601732) (lf 101716168335497)) (node (lf 14027415749) (lf 8855301941074556616748) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 1062940778773078054) (lf 16175177963) (lf 16175177963))) (node (node (lf 1286283) (lf 3178845) (lf 8707800032884510294036) (lf 1286283)) (node (lf 4362461201) (lf 1135026961187029008) (lf 4362461201) (lf 4362461201)) (node (lf 8929188018558074372242) (lf 13825212494) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 945860937725395004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345598996) (lf 131952334995472) (lf 114356189265956) (lf 10330428900450345598996)) (node (lf 136902151184567) (lf 138546787385368) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 111063493050442) (lf 8255332411) (lf 8255332411))) (node (node (lf 1318945) (lf 12483584058) (lf 9002893914660080746552) (lf 1318945)) (node (lf 1581247) (lf 783718700582027304) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 105013293416468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 1099008064269221996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 118756383457288) (lf 4630683653)) (node (lf 102815948431499) (lf 783720896249823248) (lf 8707809073069113884752) (lf 102815948431499)) (node (lf 1810629) (lf 9298239971626505338924) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3342691) (lf 846767993437601828) (lf 13892706439)) (node (lf 1466419) (lf 864783491727163416) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 16643981408) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 936856487451033668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 136352529055768) (lf 846767996390572070) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8855211860285916020764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 1004410478170505224) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558125) (lf 114362027933776) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 417827) (lf 16107724912) (lf 882808888037507132) (lf 417827)) (node (lf 581699) (lf 9150404808059149271080) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 122607894986788) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 891787497707962376) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 7315234853) (lf 1080959575597105168) (lf 1062964968028962898) (lf 7315234853)) (node (lf 8191291231262545068174) (lf 9150449847353957941294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 945860937054306354) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3252619) (lf 1098976173398310948) (lf 12013723795)) (node (lf 65424767508531) (lf 864786790262095896) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 9298140903429819285568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130775) (lf 1062957271447494724) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813397) (lf 927848736896958504) (lf 8707746001783609655338) (lf 10805813397)) (node (lf 35738222026797) (lf 138548935098396) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703452) (lf 1062924286098661384) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653501) (lf 115455701016658) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 96218610196615) (lf 1116999922857476160) (lf 8117513251714218213436) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 95669054717996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 122609640030244) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 6789167505832317108232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92368171745412) (lf 3457359) (lf 846758100785922068) (lf 92368171745412)) (node (lf 96218744414351) (lf 1080963973643681808) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839694) (lf 105565599039546) (lf 16107839694) (lf 16107839694)) (node (lf 1990771) (lf 1004411580903374904) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 13086425104) (lf 1062952873400696868) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1116992771199516696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 9298140914424935563348) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 108864469794886) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572614215221262) (lf 94568939520044) (lf 1098997068280528946) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 1134992876326617116) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 1004410478975811604) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 134155385634932) (lf 1007711) (lf 1007711))) (node (node (lf 3825541159) (lf 119859854442586) (lf 9002902928456405270596) (lf 3825541159)) (node (lf 7047094341) (lf 131952938975276) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 1004400584578973734) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 8707691939896383438856) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 7748479262460251439112) (lf 90117)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 8707800059272789360708) (lf 57727112241161)) (node (lf 1477237857751433224) (lf 7822239236948668891180) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1941613) (lf 1004410480183771174) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3277139) (lf 7748515297854340235284) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1080969471201902608) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 136351925076026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 990896933730746424) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838675991) (lf 107214061027344) (lf 990899676335603748) (lf 5838675991)) (node (lf 31339772715033) (lf 105559559241752) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061571222) (lf 1080981565830070358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 1098987168514957382) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1826977) (lf 1135014320024813612) (lf 972880885953560632) (lf 1826977)) (node (lf 864795044787617948) (lf 6715389554328785485864) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 1062970465587028060) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3244337) (lf 891787499989942280) (lf 1204363)) (node (lf 101166412513416) (lf 864776894657298448) (lf 8707800060372300988486) (lf 101166412513416)) (node (lf 1663173) (lf 8043735273822407524396) (lf 1663173) (lf 1663173)) (node (lf 139104396091621) (lf 860290894329774122) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1417373) (lf 3375457) (lf 9002956945263654748180) (lf 1417373)) (node (lf 7583670313) (lf 774704900767711256) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045651) (lf 14227865684) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 103361073111100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378251) (lf 107214597963800) (lf 14496366628) (lf 1946378251)) (node (lf 136352328261814) (lf 92369446043676) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 1098989372571549770) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797329) (lf 14228676692) (lf 972891881070002232) (lf 2214797329)) (node (lf 4362575929) (lf 105564391079976) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 1062972117538930708) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 7231790284410349322248) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3522875) (lf 1098953083654569992) (lf 1220741)) (node (lf 8633859947400709554314) (lf 927836086473162768) (lf 1098997070293794896) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 116559910174766) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1098983323848310826) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 3260781) (lf 1062940778772611108) (lf 5435957257)) (node (lf 102816619585683) (lf 819749693805658136) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 8855301946572114755638) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 1004418178778546244) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237069845) (lf 878297595318222876) (lf 990883184466690086) (lf 51129237069845)) (node (lf 103916399583387) (lf 783712103512260636) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 936853734980976648) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 1062972121565462608) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10773348923201055662114) (lf 954870335600754742) (lf 891816087292264508) (lf 10773348923201055662114)) (node (lf 1663171) (lf 7822347321140702724136) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 107758515421220) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 1062924286098178056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 7748461254658811691028) (lf 13356032135)) (node (lf 15906218155) (lf 12885426192) (lf 1098999263142936668) (lf 15906218155)) (node (lf 6510223439) (lf 1080959575597514798) (lf 6510223439) (lf 6510223439)) (node (lf 7584194641) (lf 990896933328093234) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 3187075) (lf 118759604289572) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 12482723864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 8043735292514105196622) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 909835989198389318) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730837) (lf 1135014319756378152) (lf 936842187961401386) (lf 121508719730837)) (node (lf 68723570860061) (lf 8043708243428550230044) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 122605478903828) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 1098993770618060882) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875364007) (lf 113262784675918) (lf 1098997068951617596) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 8855220876281263800364) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 120952655151140) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 765686710423339016) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3211559) (lf 8707709954294892953608) (lf 90119)) (node (lf 31338833158153) (lf 95660598820880) (lf 945863680867319876) (lf 31338833158153)) (node (lf 12175328513094792527882) (lf 9150404810258172526636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 945860936248999974) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269899) (lf 3359063) (lf 9002893894868871446548) (lf 1269899)) (node (lf 3154485289) (lf 1080977167783411728) (lf 3154485289) (lf 3154485289)) (node (lf 133605092925651) (lf 117660629778496) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 1062954527768805432) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1597456) (lf 118760543928356) (lf 12282159239)) (node (lf 66524816023593) (lf 113256140750872) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354006221012) (lf 1135026961187078234) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812229816) (lf 1004417079669555274) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1826971) (lf 13087653934) (lf 7305793459875714990136) (lf 1826971)) (node (lf 1135011022429847708) (lf 774711501327269928) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 1099000919389798492) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3227955) (lf 972891877848776712) (lf 1597587)) (node (lf 58827831894059) (lf 11274616848) (lf 1062968272603676742) (lf 58827831894059)) (node (lf 14832771269) (lf 963864884700430380) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091565) (lf 909832139498405930) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301739535) (lf 3490145) (lf 1098997066267262996) (lf 5301739535)) (node (lf 4362412049) (lf 85768349646872) (lf 4362412049) (lf 4362412049)) (node (lf 64327135158293) (lf 131955757547606) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 1098981670956818492) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107389979) (lf 113262784528408) (lf 129749620686884) (lf 6107389979)) (node (lf 1531963) (lf 8855193845887406506012) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 860278797419986952) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1004418179583852624) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830161) (lf 786467) (lf 1062968271664152632) (lf 6509830161)) (node (lf 141300197728441) (lf 11275075624) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 105014500835364) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 666607518621007880) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 81370840072212) (lf 2617319431)) (node (lf 3020251173) (lf 1080958476085461008) (lf 1098992666073170000) (lf 3020251173)) (node (lf 131405666967755) (lf 136351119769646) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 882810542271004722) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3441009) (lf 936842186350477348) (lf 5570207763)) (node (lf 1089973376620322978) (lf 981879282806915096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007239381) (lf 963872581281824826) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147495) (lf 990899682979577924) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 774711505823563816) (lf 7674692304856976687146) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 105563585773596) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 118756383383560) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 118761350226002) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1368103) (lf 927848738104918074) (lf 9002920938456868274236) (lf 1368103)) (node (lf 15369674949) (lf 9298113868637915480104) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 122608834625572) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 7231871349203642138632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 7231970434992514236436) (lf 13745036271621)) (node (lf 3154468903) (lf 14630469648) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412305) (lf 102266795671606) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347153) (lf 1062954527366152242) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981046450943836164) (lf 3539325) (lf 891816085010481188) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 14362001432) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 981897974907617358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122665) (lf 1004417079401119814) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270359) (lf 927836092177694764) (lf 1062942977796407338) (lf 270359)) (node (lf 68723570745373) (lf 9298113862040845713436) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600452128) (lf 1004396185324437524) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9335178535360133824700) (lf 120960775348316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322021408760414342) (lf 981901280086278228) (lf 1098981670956892220) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 102266124582956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 14966128676) (lf 8255266891) (lf 8255266891)) (node (lf 3375389) (lf 7231952413996934955016) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 972885280778911752) (lf 1138821)) (node (lf 7046897705) (lf 6442647568) (lf 1062968272469459012) (lf 7046897705)) (node (lf 15772278987) (lf 7600923344060025405484) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590572) (lf 105014501376038) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3391835) (lf 9002902902068126203924) (lf 11476885643)) (node (lf 4362461225) (lf 1135023662652096528) (lf 4362461225) (lf 4362461225)) (node (lf 133605092909203) (lf 136352327729216) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1004410481660166204) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 113262784528400) (lf 990902974870536228) (lf 31337759301653)) (node (lf 11511308765289750265880) (lf 1135026961187029016) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16644776150) (lf 1135043453861691488) (lf 16644776150) (lf 16644776150)) (node (lf 8389615723) (lf 122610043666506) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564815) (lf 878307492130979886) (lf 972885284000137272) (lf 1564815)) (node (lf 516155) (lf 95668786282536) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 990896931314827284) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 134153237332072) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8117513223126915891208) (lf 2483101701)) (node (lf 102816082665643) (lf 92365419511824) (lf 936859780147445834) (lf 102816082665643)) (node (lf 1810641) (lf 1116987273641721900) (lf 1810641) (lf 1810641)) (node (lf 15906676909) (lf 118758665084970) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 3228003) (lf 1098959680724336660) (lf 11745222795)) (node (lf 11215908652483279650832) (lf 783718697226534936) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327135043605) (lf 136354072559706) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 909834889686761540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698127515) (lf 10939531288) (lf 9002812839971183280166) (lf 14698127515)) (node (lf 67623924949019) (lf 6715389547731715719196) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718605909) (lf 1004403881100640264) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 990906280049344592) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 16107044899) (lf 7748515319844572790844) (lf 303139)) (node (lf 1153027620231151776) (lf 7084369471799921393704) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 105015306240036) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 828737101985251336) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 7305658332095684329492) (lf 9597689991)) (node (lf 59926403964965) (lf 819750793317302288) (lf 1098997070428012626) (lf 59926403964965)) (node (lf 113813078204559) (lf 7600923345159537033262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004411580500721714) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 3277173) (lf 1062942977795899428) (lf 10403094675)) (node (lf 1499191) (lf 1135001672419213336) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 8855392024062220468288) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 107759119622212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361557) (lf 13087604776) (lf 7305793452179133595690) (lf 10537361557)) (node (lf 9224227824150619963546) (lf 10469769244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 105012488110088) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 990907373118521426) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811084653856798556166) (lf 105564055797824) (lf 936852083566051388) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 1080956277062631464) (lf 5839118407) (lf 5839118407)) (node (lf 7584161895) (lf 122609505796132) (lf 7584161895) (lf 7584161895)) (node (lf 3375377) (lf 747672311913824264) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2751668233) (lf 3342667) (lf 7748479269057321205780) (lf 2751668233)) (node (lf 25841409253391) (lf 16912449552) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 131953610063926) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837136) (lf 882806688410271800) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771907383428) (lf 3473791) (lf 118759872757796) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 16643981336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 9298239990318203011150) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 122610043633734) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 221199) (lf 963864889196724268) (lf 9002920932959310135346) (lf 221199)) (node (lf 106115557187741) (lf 9298140883638609985564) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 860290892853379092) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 129756868477023) (lf 1056879) (lf 1056879))) (node (node (lf 31338833174565) (lf 117658683703382) (lf 8117459212916736180292) (lf 31338833174565)) (node (lf 7047094343) (lf 117659287601196) (lf 7047094343) (lf 7047094343)) (node (lf 15906726091) (lf 134148203995172) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 972878683709046792) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 9002893888271801679880) (lf 1138823)) (node (lf 101166412513416) (lf 756690501989793808) (lf 1062957271447568452) (lf 101166412513416)) (node (lf 14832771275) (lf 9150449846254446313516) (lf 14832771275) (lf 14832771275)) (node (lf 132507057873069) (lf 1098983323579875366) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1417355) (lf 3244381) (lf 9002947938064399990804) (lf 1417355)) (node (lf 7583834159) (lf 131948912312336) (lf 7583834159) (lf 7583834159)) (node (lf 8929206032956583854226) (lf 131955220676686) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 1004418178241675324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598984) (lf 107213658325016) (lf 1062963868517138468) (lf 10330428900450345598984)) (node (lf 136901614297257) (lf 1117024657037197336) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 122608834625599) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 111057654505546) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214830105) (lf 13087752250) (lf 7674737348549831868472) (lf 2214830105)) (node (lf 1564859) (lf 8855220874082240544808) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 81370840555540) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 1099008059235991647) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 1062968268442927112) (lf 4630814725)) (node (lf 129205167038635) (lf 11543085072) (lf 9002956978249003581520) (lf 129205167038635)) (node (lf 1941701) (lf 100067235512366) (lf 1941701) (lf 1941701)) (node (lf 7584211047) (lf 105014769811498) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3211625) (lf 936839987327189028) (lf 13892968591)) (node (lf 63225878470707) (lf 981877083783626776) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704738771155) (lf 16912449632) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 936856481008582724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373275) (lf 138551552344088) (lf 7674728331454972461094) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 9150359765465805717532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767837) (lf 891817738707189768) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 114356189388880) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1368227) (lf 16912769148) (lf 8707746011679214305340) (lf 1368227)) (node (lf 614467) (lf 864783493874843688) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 103358321360932) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 936823494652755976) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7231952420594004721684) (lf 11208351879)) (node (lf 7315365933) (lf 1116988373152940048) (lf 120960775422044) (lf 7315365933)) (node (lf 8781650092566125297806) (lf 9298023799943902789678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186217) (lf 1004418177570586674) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3375481) (lf 846777889042399268) (lf 12013756563)) (node (lf 65424767508503) (lf 927837185984806936) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 1080969471202164800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 1062972120760156228) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638229) (lf 963877533915988008) (lf 7674737340853250474026) (lf 103914654638229)) (node (lf 35738222026781) (lf 837755299040804892) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1098953083654496264) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 122609640210514) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 127005338443943) (lf 954876383787122766) (lf 945859282820808764) (lf 127005338443943)) (node (lf 127008023109831) (lf 6715398563727063498796) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 14497079332) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 6936741458422261956616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92368171745412) (lf 3490127) (lf 8707709960891962720276) (lf 92368171745412)) (node (lf 131403384971431) (lf 102261024309264) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 116560715481146) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 909832140437930040) (lf 7852679251) (lf 7852679251))) (node (node (lf 954848892909928580) (lf 92369915805712) (lf 1098981670956531748) (lf 954848892909928580)) (node (lf 1515577) (lf 102261024309272) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1080980466318442580) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 108858631249990) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319067) (lf 107213927219244) (lf 9003001997752602951730) (lf 1319067)) (node (lf 106115557073053) (lf 9298239962830412316700) (lf 106115557073053) (lf 106115557073053)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 974959) (lf 120959097700444) (lf 974959) (lf 974959))) (node (node (lf 2751782921) (lf 131952334995552) (lf 909834883848290372) (lf 2751782921)) (node (lf 5436383241) (lf 136350985551916) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 860288695038050342) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 7231970428395444469768) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 972880882732335112) (lf 155653)) (node (lf 3825541157) (lf 85763786211344) (lf 9002947964452679057476) (lf 3825541157)) (node (lf 1663051) (lf 7896026213243641315372) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 891803992060379174) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3293523) (lf 972885281584218132) (lf 2885902347)) (node (lf 1071961176664260750) (lf 1116998268757737488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 138550948364346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 105015709335608) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 286736) (lf 107759119400996) (lf 5838921751)) (node (lf 66524279136297) (lf 1080969471201902616) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 1135024762163822678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 1099000917913403462) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269911) (lf 11677319203) (lf 8117414170323392626744) (lf 1269911)) (node (lf 1135012671898730668) (lf 6862963506918730334248) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990885) (lf 936830092729516052) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 1062972122370768988) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3326257) (lf 8707754990291166740488) (lf 1335435)) (node (lf 12349415560) (lf 85768349646864) (lf 9002947965552190685254) (lf 12349415560)) (node (lf 15906611403) (lf 954857685445673004) (lf 15906611403) (lf 15906611403)) (node (lf 16175177957) (lf 882810541734133802) (lf 16175177957) (lf 16175177957))) (node (node (lf 94568470102148) (lf 3408225) (lf 990910675210174484) (lf 94568470102148)) (node (lf 4362444817) (lf 10469212184) (lf 4362444817) (lf 4362444817)) (node (lf 51132995624981) (lf 131955623329876) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 1062954528037240892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959660571) (lf 107214866432024) (lf 129756868476964) (lf 3959660571)) (node (lf 136351858475176) (lf 7822176177757792567324) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 105012487553032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346521) (lf 14362894422) (lf 936849884542795832) (lf 4362346521)) (node (lf 8657575997) (lf 113260972589096) (lf 8657575997) (lf 8657575997)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 7305577260705321746440) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3178813) (lf 828743699055018004) (lf 1613957)) (node (lf 8633913990596238000266) (lf 954857684640038928) (lf 990906274210873424) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 117659421818926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1098971775352168490) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3309933) (lf 846770192460890148) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 864785690750451736) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 9150449851752004452406) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982748884) (lf 118760410701892) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 33537319477269) (lf 10940022812) (lf 1062940778773151782) (lf 33537319477269)) (node (lf 138001394393259) (lf 8855220867485170778140) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853205) (lf 936823495659749384) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 1098992671106433104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 107214598307894) (lf 8707755018878469062716) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 927833888658145320) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 122608700391460) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 6272640657369000624136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 828743702276407316) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 13825064976) (lf 1099008059235991656) (lf 15906349229)) (node (lf 7583965263) (lf 1116988373153349678) (lf 7583965263) (lf 7583965263)) (node (lf 8657969257) (lf 105015306682418) (lf 8657969257) (lf 8657969257))) (node (node (lf 15944596496403) (lf 3219847) (lf 101162049536036) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 12885426200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 9298113889528636407886) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 909835982755938374) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832607389) (lf 11544059948) (lf 8707800044979138199594) (lf 14832607389)) (node (lf 35738221912093) (lf 927827291588378652) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 1098993765584724050) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 990895279094595644) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 9150368781461153497132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 122610311200804) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 8707628889501600137224) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 9002857859474782650376) (lf 286739)) (node (lf 57728185999397) (lf 196624) (lf 9002956971651933814852) (lf 57728185999397)) (node (lf 12175328519691862294538) (lf 7084387488397454164012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110016824881924623630630956) (lf 1004418176765280294) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1400971) (lf 3424599) (lf 7674737328758622568468) (lf 1400971)) (node (lf 4362461229) (lf 981901273039798288) (lf 4362461229) (lf 4362461229)) (node (lf 118211795902611) (lf 119859653066816) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 107214597963792) (lf 990900775847247908) (lf 14429642887)) (node (lf 66524816023577) (lf 117654187327512) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564376788) (lf 9298239996915272777818) (lf 14564376788) (lf 14564376788)) (node (lf 1121531563521802424) (lf 945866978798223434) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237135) (lf 878301994572759086) (lf 7453367412465659838520) (lf 1237135)) (node (lf 1135012671898615964) (lf 8855211866882985787432) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1892547) (lf 118760074805268) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 129755190755432) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 936823496263729160) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 819747494782369808) (lf 990900776652734534) (lf 90068884532267570048622626)) (node (lf 15906513093) (lf 981879283209945132) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 936842187357421610) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301723147) (lf 3514795) (lf 990873288862040084) (lf 5301723147)) (node (lf 7583834153) (lf 1080949679992307736) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045637) (lf 138552827412566) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 891820491177246788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361555) (lf 117658683621400) (lf 134148204068900) (lf 10537361555)) (node (lf 33539064487979) (lf 9297915703657241051164) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1004393985495842824) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 118761216008272) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092321) (lf 1335392) (lf 1062950674377801784) (lf 6510092321)) (node (lf 869299194305118368) (lf 131952670539816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 91265840758820) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 9002677715489687502856) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 1062930883167944724) (lf 4764803079)) (node (lf 4094009387) (lf 1116987273641295888) (lf 9003074071839315427408) (lf 4094009387)) (node (lf 131405666967751) (lf 138550143057966) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 882803389875388466) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 3457393) (lf 118758664650788) (lf 3422773267)) (node (lf 1089971177395601554) (lf 94564442800152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510599237781) (lf 1080966172667281466) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020239958042) (lf 878296496611885096) (lf 846770195413827626) (lf 10478164998020239958042)) (node (lf 7010609527555859234970) (lf 116558702215196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 122610043125768) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 118761349439570) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 30239724216359) (lf 954870335869190202) (lf 7748569363040101335100) (lf 30239724216359)) (node (lf 15369543813) (lf 981877084186689576) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 111063492804644) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 7305658325498614562824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 7305757411287486660628) (lf 22541666230281)) (node (lf 7449468971) (lf 786448) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434513) (lf 105565330604086) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 1062972119552196658) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046451145187332) (lf 3359103) (lf 909830483788398628) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 14630469656) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 9298140911126400680014) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 945864779774967878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270351) (lf 927848737165393964) (lf 9002857882564526833714) (lf 270351)) (node (lf 11658900736126696767532) (lf 981870487116922908) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 12987084341976450695200) (lf 860285395295158292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 14496366687) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8486322024707295297670) (lf 116559172075604) (lf 9003074060844199149628) (lf 8486322024707295297670)) (node (lf 5436399685) (lf 105564659515436) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 129755190755364) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 7305739390291907379208) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8117450172732132589576) (lf 1204357)) (node (lf 7046766601) (lf 131948911722512) (lf 1098997069488488516) (lf 7046766601)) (node (lf 129207314800843) (lf 7822284272944942678060) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 91266445205542) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624500363) (lf 3440987) (lf 7748569341049868779540) (lf 13624500363)) (node (lf 3154452497) (lf 117654187327504) (lf 3154452497) (lf 3154452497)) (node (lf 8929206034056162730178) (lf 138551351017536) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 909832140706365500) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 117660831105040) (lf 111057654333476) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 131948912312344) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16644776148) (lf 12818571300) (lf 16644776148) (lf 16644776148)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826959) (lf 1080971124630487086) (lf 882806689014251576) (lf 1826959)) (node (lf 516151) (lf 6715398561528040243240) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 134148204068959) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 9002956938666584981512) (lf 4630585349)) (node (lf 96218878664843) (lf 1080956277062172688) (lf 990902975675990090) (lf 96218878664843)) (node (lf 1941713) (lf 1135001672419639340) (lf 1941713) (lf 1941713)) (node (lf 16980484269) (lf 990896932791222314) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706443) (lf 3260771) (lf 765703198936973348) (lf 13892706443)) (node (lf 11216124835161132335144) (lf 11274616856) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12544308438262509879316) (lf 138553095848026) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028053) (lf 909834883244310596) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 13087014936) (lf 7674674288259443916838) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 8043555121041219354652) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 882810539452432392) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 990906273606893648) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 319523) (lf 16107462768) (lf 972885284268572732) (lf 319523)) (node (lf 1153027620231119008) (lf 7896026211044618059816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 101159298072612) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 846751500763168776) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 747678908983590932) (lf 10134560903)) (node (lf 59927477723179) (lf 864786790262095888) (lf 990907373722501202) (lf 59927477723179)) (node (lf 131405532684431) (lf 864786792409727022) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 909832140035276850) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 3309941) (lf 882803388063301668) (lf 12013707411)) (node (lf 31339772796967) (lf 11677319192) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 963875879816708160) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 122608700686404) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186389) (lf 878301994170105896) (lf 7674728333653995716650) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 131951865233436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 74773770788872) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 1004423677276291154) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811120682653817520134) (lf 107215269396544) (lf 8707800054874742849596) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 1134999473396383784) (lf 6912860231) (lf 6912860231)) (node (lf 8121032807) (lf 115461539381284) (lf 8121032807) (lf 8121032807)) (node (lf 3440913) (lf 8707610875103090622472) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92368171745412) (lf 3359055) (lf 972880883537641492) (lf 92368171745412)) (node (lf 61026049810471) (lf 864791188308672528) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 136351656640566) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541456) (lf 1004410481391730744) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 954848892909928580) (lf 3506559) (lf 990895278289027108) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 16912449560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 963886874932985940) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259417144) (lf 990900776048754758) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 778267) (lf 963877534184423468) (lf 9002947954557074407474) (lf 778267)) (node (lf 139101174472891) (lf 1080949679992864796) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 134154915668084) (lf 1056863) (lf 1056863))) (node (node (lf 22542605918217) (lf 117660831187030) (lf 891820485338775620) (lf 22542605918217)) (node (lf 5436399625) (lf 119858310889516) (lf 5436399625) (lf 5436399625)) (node (lf 15906726059) (lf 134155384815652) (lf 15906726059) (lf 15906726059)) (node (lf 3408159) (lf 8117396129536604045320) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 7674737322161552801800) (lf 1204359)) (node (lf 12349415590) (lf 774704900767711248) (lf 1098986069003403332) (lf 12349415590)) (node (lf 15906513099) (lf 8043708252224643252268) (lf 15906513099) (lf 15906513099)) (node (lf 16980484331) (lf 1099000915765919782) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611119749) (lf 3277149) (lf 972892978165727252) (lf 11611119749)) (node (lf 7583686673) (lf 136347495694352) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056095482002) (lf 136353267253326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 118760075132988) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345582600) (lf 94568939094040) (lf 1098992666072973348) (lf 10330428900450345582600)) (node (lf 136902151184553) (lf 1135039055815114776) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357895706) (lf 14966128703) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 122609103339594) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830097) (lf 12886237248) (lf 972886383511781432) (lf 2214830097)) (node (lf 1564855) (lf 9150368779262130241576) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 122605479460884) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 1099008066416705644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122437) (lf 3391803) (lf 990866691792273416) (lf 1122437)) (node (lf 129205167055019) (lf 819749693805658128) (lf 990910679236706384) (lf 129205167055019)) (node (lf 1941725) (lf 102266258800686) (lf 1941725) (lf 1941725)) (node (lf 7584211023) (lf 93465468461098) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 3178861) (lf 118758396182564) (lf 927837190347636870)) (node (lf 11289668611578869858322) (lf 1116985074618007576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311307530389) (lf 136355548954736) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135043461982863588) (lf 1004417079266902084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8043618171440365453450) (lf 878294296783290396) (lf 936839988938145830) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 9297933718055750565916) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 891787499385962504) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 122609505992784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1400995) (lf 16913031292) (lf 9002893916859104002108) (lf 1400995)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 105015977410596) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 118756382900232) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 7305739396888977145876) (lf 13355835527)) (node (lf 59927477723173) (lf 1135002771930857488) (lf 1098999269853921372) (lf 59927477723173)) (node (lf 8781650092566125265038) (lf 8043735274921919152174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 118760075051058) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 3424633) (lf 882806686598234148) (lf 14161240211)) (node (lf 30239992635415) (lf 95663954444312) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 1116998268757999680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880279) (lf 1098986074036666436) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684894365) (lf 981891932425502760) (lf 891806191687614506) (lf 12684894365)) (node (lf 68723839311931) (lf 8043645193033766928412) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 1062964973599031378) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100616656707719) (lf 963883583041880142) (lf 8707809062073997606972) (lf 100616656707719)) (node (lf 118211393151111) (lf 6862972516317008347180) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 14496292900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 7231889363602151653384) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11275411590) (lf 3162451) (lf 9002857866071852417044) (lf 11275411590)) (node (lf 131403384971407) (lf 927847081589604368) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 117660227125306) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 1004417078461595704) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558702747780) (lf 107213658325008) (lf 891820483057057828) (lf 116558702747780)) (node (lf 35737953558569) (lf 1080966172666970136) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 1135023662652194900) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 122608834904134) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319063) (lf 1080958476085461027) (lf 1098976173398753330) (lf 1319063)) (node (lf 139101174472877) (lf 9298275991627431346204) (lf 139101174472877) (lf 139101174472877)) (node (lf 942187) (lf 891794096455729172) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 120953259155548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7046766631) (lf 131954482479200) (lf 972891881875308612) (lf 7046766631)) (node (lf 7046995977) (lf 138550008840236) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 7305757404690416893960) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 8117414143935113560072) (lf 286725)) (node (lf 2751766537) (lf 92361661284368) (lf 972892981386952772) (lf 2751766537)) (node (lf 12175328519692063694914) (lf 819749696624312364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 1004411579695415334) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3342675) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1135012667535654928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 113262583201856) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 101162049855544) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 1335312) (lf 1062957271447273508) (lf 12282159251)) (node (lf 66524279136281) (lf 1116998268757737496) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1080983764853325914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 936859785985917002) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269903) (lf 11678277678) (lf 8707709980683172020280) (lf 1269903)) (node (lf 1135012671898730652) (lf 7084324435803647606824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1004417076045676564) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 1098999268176199772) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3162419) (lf 9002902895471056437256) (lf 1597579)) (node (lf 1400875) (lf 774711497837576208) (lf 990910678565617734) (lf 1400875)) (node (lf 1810635) (lf 8855392013067104190508) (lf 1810635) (lf 1810635)) (node (lf 132507057823917) (lf 1004410480452206634) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3440993) (lf 118757188763668) (lf 1171471)) (node (lf 7583834157) (lf 864776894657298456) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158341) (lf 138552693194836) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 1062952873400983612) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107144219) (lf 105564055535640) (lf 120953259130916) (lf 6107144219)) (node (lf 1116998273120780456) (lf 8043537106642709839900) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029609626) (lf 74773166325768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 945870283775557712) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830169) (lf 14631067738) (lf 9002956965054864048184) (lf 6509830169)) (node (lf 96718788228421268288241696) (lf 116559507521576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 7748299118475156291592) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 846758097832935444) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 963864884028997648) (lf 8707854109065387671632) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 11677728814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1099000916034355242) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3342701) (lf 882798990016725028) (lf 1204243)) (node (lf 133603213598867) (lf 927836086473162776) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 864793389479493690) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 118760409915460) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 13087506460) (lf 9002812842170206535722) (lf 51131384569877)) (node (lf 138001394393243) (lf 100066027552796) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 1004417075240370184) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672121417788) (lf 1098992666073096272) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10773348921001831055364) (lf 1080971125167358006) (lf 8117477222917199183932) (lf 10773348921001831055364)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 108864469516324) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 6789149491433807593480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3457353) (lf 8707691946493453205524) (lf 1122313)) (node (lf 129754989961386) (lf 14227767312) (lf 129754989961386) (lf 129754989961386)) (node (lf 5436465169) (lf 1135002771931267118) (lf 5436465169) (lf 5436465169)) (node (lf 7584161873) (lf 97863514972210) (lf 7584161873) (lf 7584161873))) (node (node (lf 46731190542357) (lf 3391869) (lf 1062950674377408548) (lf 46731190542357)) (node (lf 101717107957927) (lf 13825064984) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 8043744299713359953998) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9150697582724241866934) (lf 936857586962661446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615939732) (lf 13087637548) (lf 1062968270724628522) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 8043735265026314502172) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 1004393986301149204) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 1099000918718709842) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322024707362447522) (lf 1080977173353726030) (lf 8707854098070271393852) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 9297942734051098345516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 12818645028) (lf 7315742795) (lf 7315742795)) (node (lf 3473689) (lf 972875385174114312) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 100059182202896) (lf 990910678431400004) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 8855274919476792344620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 118760074952742) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1663115) (lf 3473751) (lf 972886381095862292) (lf 1663115)) (node (lf 3154485265) (lf 116554675683344) (lf 3154485265) (lf 3154485265)) (node (lf 133605361361107) (lf 12885688384) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 882810542942093372) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 105564055535632) (lf 108858631045156) (lf 14429905047)) (node (lf 66524279021593) (lf 119853210615832) (lf 66524279021593) (lf 66524279021593)) (node (lf 136354006221012) (lf 9298276025712291807322) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315055288) (lf 118760813355082) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1564823) (lf 878304193596047406) (lf 7674728341350577111096) (lf 1564823)) (node (lf 1564735) (lf 9150359772062875484200) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 118757188689940) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 129749620686943) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3309875) (lf 8707800026287440527368) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 837761893560287248) (lf 1062958370959196230) (lf 90068884478223274941366282)) (node (lf 1712325) (lf 9298140892434703007788) (lf 1712325) (lf 1712325)) (node (lf 16980484325) (lf 945860936517435434) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3539297) (lf 9003001981259928535060) (lf 5301723143)) (node (lf 7583637521) (lf 1134992876326060056) (lf 7583637521) (lf 7583637521)) (node (lf 51132995510293) (lf 14630518874) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 891820484734795844) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537361547) (lf 117660831105048) (lf 1099008059235991588) (lf 10537361547)) (node (lf 32439015923739) (lf 6420241642551826022428) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 860288693024784392) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 118761215221840) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329821) (lf 786499) (lf 7305793462074738245692) (lf 12953329821)) (node (lf 1153027620231151800) (lf 136350717116456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 122606686879780) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 747672307484622856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 6936723450620822208532) (lf 2617368583)) (node (lf 7315234859) (lf 1135001672419213328) (lf 990910679370924114) (lf 7315234859)) (node (lf 114912858267791) (lf 7084369475098456277038) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1004410480989077554) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3482023) (lf 990885382684229668) (lf 5570453523)) (node (lf 1089973376418857106) (lf 1080958476085461016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704738771141) (lf 1135009369001033786) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020038606868) (lf 878297596123529256) (lf 8707709972986590625834) (lf 10478164998020038606868)) (node (lf 9224227824150620029098) (lf 117658213859356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 990866691188293640) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 122610043732050) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 56628540203047) (lf 102265520914490) (lf 972891881338437692) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 8855419032465845207080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 114362027737124) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 972868788104249352) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3260747) (lf 7453331363877431509012) (lf 1677860873)) (node (lf 3154436111) (lf 16107044880) (lf 3154436111) (lf 3154436111)) (node (lf 7584096337) (lf 116560447045686) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 1098983324385181746) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670547) (lf 3383707) (lf 936852081955274788) (lf 117108525670547)) (node (lf 135801968418983) (lf 786456) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1080977167783559246) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515496) (lf 1004418178912763974) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 778273) (lf 954857689941966892) (lf 9002893911361545863218) (lf 778273)) (node (lf 11658900734477227884572) (lf 8855419025868775440412) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 106390194929471084095471648) (lf 1004400583371014164) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056891) (lf 14967046248) (lf 1056891) (lf 1056891))) (node (node (lf 1384489) (lf 116561319559252) (lf 7674737355146901635140) (lf 1384489)) (node (lf 7047012421) (lf 113261241024556) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 129749620613156) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 7674674271766769500168) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 882780300735184904) (lf 1335429)) (node (lf 57728185999369) (lf 136347495104528) (lf 990899677141106756) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 864785692898099244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 1062954526560845862) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119755) (lf 3539291) (lf 936830093333495828) (lf 11611119755)) (node (lf 7583686697) (lf 119853210615824) (lf 7583686697) (lf 7583686697)) (node (lf 8043744303020015894674) (lf 119860592590926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1004417078730031164) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330320810210796666888) (lf 10939531280) (lf 1062960569982205988) (lf 10330320810210796666888)) (node (lf 106115288719529) (lf 136347495694360) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 122606687084582) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627507527822) (lf 13087719478) (lf 8707746009480191049784) (lf 8191210140627507527822)) (node (lf 516143) (lf 7084333443002902364200) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1004423673115541524) (lf 1597603) (lf 1597603)) (node (lf 1958111) (lf 134155384815720) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 990910674404868104) (lf 2483200005)) (node (lf 129204361732267) (lf 1134999473395925008) (lf 945870277937086544) (lf 129204361732267)) (node (lf 15906611397) (lf 9150666019036560490540) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 990885382885965866) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 3309923) (lf 828753594659684388) (lf 11745222791)) (node (lf 11216124825265393434640) (lf 819747494782369816) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237843) (lf 16107044960) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905641205973) (lf 1004413780731969604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111123) (lf 131954482479128) (lf 828753597881057318) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 774704904257503260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 882780300131205128) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 1004423677142073424) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 352291) (lf 16107044931) (lf 8117450201319434911804) (lf 352291)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 134156258156740) (lf 105015708942372) (lf 134156258156740) (lf 134156258156740)) (node (lf 17249050865) (lf 882780298319003656) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 7748434233061047418900) (lf 11208302727)) (node (lf 4094009381) (lf 95663954444304) (lf 9003002015344788996178) (lf 4094009381)) (node (lf 8781650092566125297862) (lf 8855301942174068244526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 936853737799548978) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3342709) (lf 1062947375842476068) (lf 14161191059)) (node (lf 31339772796951) (lf 819750793317302296) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 981890278326222912) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 1062957277017636932) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684861595) (lf 878307491728326696) (lf 882798992432857130) (lf 12684861595)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 122604674154504) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 115461539561554) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100617059377319) (lf 1080971125838446656) (lf 9002947960054632546364) (lf 100617059377319)) (node (lf 5302181895) (lf 9298239969427482083368) (lf 5302181895) (lf 5302181895)) (node (lf 7047274537) (lf 115455096930340) (lf 7047274537) (lf 7047274537)) (node (lf 3457297) (lf 6567806576947399835656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9195012228) (lf 3440975) (lf 8117414150532183326740) (lf 9195012228)) (node (lf 91277957943849737030778894) (lf 100062001020944) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948559) (lf 138550679928886) (lf 16174948559) (lf 16174948559)) (node (lf 140753663525072) (lf 891813887665029176) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 116558702747794) (lf 3539327) (lf 103361072824356) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 864791188308672536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 981901273442500692) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710125199416) (lf 1004423676470984774) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 188431) (lf 981891932693938220) (lf 9002956961756329164850) (lf 188431)) (node (lf 139100906021037) (lf 1116978477548699676) (lf 139100906021037) (lf 139100906021037)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 134154915053663) (lf 1007735) (lf 1007735))) (node (node (lf 57727112241189) (lf 119857706958938) (lf 8707755023276515573828) (lf 57727112241189)) (node (lf 7047012361) (lf 11543511084) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 860285396503117862) (lf 16040943819) (lf 16040943819)) (node (lf 3440927) (lf 828737105206640648) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 972886380290555912) (lf 1335431)) (node (lf 11342758024) (lf 783712100156669968) (lf 972891882009526342) (lf 11342758024)) (node (lf 1712331) (lf 8855364991469339918380) (lf 1712331) (lf 1712331)) (node (lf 139104127639725) (lf 860285396771553322) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286277) (lf 3293533) (lf 8117513229723985657876) (lf 1286277)) (node (lf 4362444841) (lf 138546787385360) (lf 4362444841) (lf 4362444841)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 990896933999181884) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 107213926793240) (lf 1062964968028782628) (lf 1269787)) (node (lf 105565532897448) (lf 6346436651858344083484) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733439179) (lf 860268901815189512) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1062960569982378058) (lf 16980599027) (lf 16980599027))) (node (node (lf 4362346525) (lf 13087801408) (lf 891813888269008952) (lf 4362346525)) (node (lf 1564847) (lf 100066832859176) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1062954525352886292) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 6789068426640514777096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 9003001974662858768392) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 837764092583575568) (lf 118761215295568) (lf 6862972516324592599178)) (node (lf 1062970472298791108) (lf 105564793733166) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7584210991) (lf 1062954526829281322) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973577) (lf 3195245) (lf 990883183660941348) (lf 1140973577)) (node (lf 11289920813158002606098) (lf 783720896249823256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206611) (lf 138554572243056) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 945863686705791044) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 878296495806578716) (lf 118758396723238) (lf 1286173)) (node (lf 103916399648923) (lf 95667980976156) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 1004411577682149384) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 1062963874087403600) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1466531) (lf 878307492667850806) (lf 7674737350748855124028) (lf 1466531)) (node (lf 1614019) (lf 9150449844055423057960) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 103360468844580) (lf 7047274567) (lf 7047274567)) (node (lf 17248952513) (lf 990866690986508296) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 7453313349478921994260) (lf 11208417415)) (node (lf 12684992683) (lf 12214255632) (lf 129756868477032) (lf 12684992683)) (node (lf 8781650092016033906830) (lf 963865984212058158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 118759201955890) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161436819) (lf 3449251) (lf 891813885987192868) (lf 14161436819)) (node (lf 65424633258023) (lf 1080959575597105176) (lf 65424633258023) (lf 65424633258023)) (node (lf 9002984002601856041108) (lf 1135012667535917120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 1098986069003329604) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684861589) (lf 107213658783784) (lf 8707755008982864412714) (lf 12684861589)) (node (lf 33539064438813) (lf 864776896805077020) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 105013292859412) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 1062964968028889170) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005875314855) (lf 981897981551394894) (lf 9002956967253887303740) (lf 127005875314855)) (node (lf 127007486173319) (lf 7084333445201925619756) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161833) (lf 14967046180) (lf 7584161833) (lf 7584161833)) (node (lf 3326229) (lf 7305676339897124077576) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11275411588) (lf 3195219) (lf 7305793440084505690132) (lf 11275411588)) (node (lf 131403384938639) (lf 954868679756480528) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222141603906) (lf 12483035194) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 118760075100216) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 94568939094032) (lf 936856480001851428) (lf 1237015)) (node (lf 35737953558553) (lf 927847081589604376) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 9298239993616737894484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1062958376529264710) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1319055) (lf 1080958479508570156) (lf 9003074055346641010738) (lf 1319055)) (node (lf 139101174472861) (lf 6420241649148895789096) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 122610311299164) (lf 2105595) (lf 2105595))) (node (node (lf 31338833174537) (lf 138549404860512) (lf 8117504248913009967172) (lf 31338833174537)) (node (lf 7047094281) (lf 7084369473998944649260) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 7453331357280361742344) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p30936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11762b4845c85e70e7417942f7873a0bda17cc39d05f112561e2849486ab0e6c1aa434f87360d3a1a6c39b069907ae0dd81ea83cf06ec0f341ed837607b2122c1bd04890b260df82c8859b06fc166449d878a127224bc3c5092d07960dd81e487d30f041f445078ace141a282c5670a09140e2b3850285e30e7417842f5873a0bd2362c0b30d8949ee1cd927a85a306fc16842cb837e0b2a167c1bf059d091e0de824687d70f041f543e787820f9a1f1c3c107c50f961e083e489370f1424d44ff8ace13fa280c5670a010ebe1cc83ae87630e641d843ad87320eb2294c5650a5114962b285248a47159429145278aca149a9aec3c126b94cf61e2933ca65b06f49965313835e4c4a951c56725454b9e0df92e6a5630e7495853719896192433a536f824a05329b6c11926d7229c3f2c8df0fc94da606b80faa6cf06543ce47f58fea05e29b2c58b0d7920d646f8834a6c7016c0cb53618c9219ba9afc1af0765185e30b86230b3109fe3ce827f032d4d7603185cf07d54d6e05b80b300594d662c6802103d14d5e2ae87b30ad94d5615082a315054d4e9a984ab094e42129a9d09d0966481a24cc3c509314d46092814aa41312ac904534f83424d36457814b0fe3214c3f8534ba696289c1538a34a6970a941588b8ca69304ac38e847d0a354d1e392834e8ae315742b843cf80820f3a92bd211214e12bc92d52198c8a190c2cc46ef8aba1eac2b686ef23bf229c46ec8df11b946f62ae81a10a7615b25d9d1bd17662ae41808ab697670c341838bb2a37b0c3c182830b15ed41f685792190952495a57cc7810f121d8a24cc69909312af657c8abc89bf0f141df84de998b41f48ef84a92379126606f849897731edc975933b0b310d461cd83509033212440c4af995f20c2417f8bb895f32efc1818cc4957b2be455e82fd160d4d1606b849aa68700640108074a683007403a450f8ace143a99fc05703d54cf62b2856709294cee2e685c90f394ce6119834e857f06e415f5337878a035c24c51d98952476299ac72506a14bae3db92eaa6671ee41d85331878a12621a9c39b06a54cbe1cd872506a54cb62ff809504890a1e1cf8286a6570e640d783aca6530a0c993c6510c9a1662992d32524220fdc8f8532587fa0fc49145323a6464c94636830d18e94c9617f830719254c8e5798ae106022b92990c7890efe1c3a98fc7a30e894c761cd868b0d1e0d5298dc1b7010e08c298cc6bf0d1a136a81fc5a70791216e450885a8fbb22843ee503589961afa3efc8490fbd40ce81984b1094a40d2819d033095640fa98bc5890b161cc293ec5cf24f94c563dc8768a6270dfc988c7b907654c3e3d383a6a61b15743d784750add4b762d2803325b922ee2d288baa6174bf43da879ca613021c117482791c6209a983c297055a2952982c0df09390b861ca82e0a26b0f0402e80bb07d507fe0ff820b03ea44d2981c567250600b40968196a60315742b7814925ff22943f6c8e90fd907fe7dd90bb03fe438297ec7210e3e16620f4c1bb03d149f60dd927c876b0e643de831907694bee1cc83b4a5f31c8c2a78768a5ef049c28e445b8ad202ec22d52f58e4e123c29252f3909e22ae45688aaa5e30df43b252ef8086034c01652ed8e3a04ac19b52eb8c861e72974c56507361cbc3ce52e78d32037c16652e58d12166436b86c0a5c712cc06480eaa5c3168c0e352df8c9219ca96ec1b304ba072296dc65f0c191c46392879c8e1b1c443c0870ca5b31edc3b152d7a572200296ac88b11de1f82969c3fd2325230610781c48f931f24460860ea5a3082412581c4a59f161c2c083e6a59b15fc45e88e311614b2e32f860ea5931cf425886a8a58f082487152c58cba4b0e2f3860ea58302940a98159032d4afe1f79192a57b0d0c0cb52bb90ae4ae646c88c0a56f057405252b580b24ace01f8076a5631b9408782f4a55f0fe48d4486990d2238c42a52ad8036004c03b52ab8b5600e425983c8a5531a5c39782cea54f12ac06580eaa54b16b40e452a38dca043c28152a1834205e42b687f311de228a94fc8030fb723243ed529d8dea4a6e3f488ad11c14a6626980f6a52f11dc94ac6470ce54a4e0bf817d050e1e4417b52918c920a1a30ac39502021b3c17186f5106623bc46d40fd8e46149207bc0fd002a03da03fc08d014901f603f801100f9184630a85750c2119de06980f28ce319c43c18676a51f179c30940d381a603440cb528d89fa1b9a22dc65308b50a161cf82848edb15a4329845e8ed71dac3bf876c88170024001840aa51715a422d485f91c621a23e2c7c510bd204e4718812800f001c00185e9045d22ee39f86129107029401180f28f971f2c44147c78f8e22ea416c7cb105921863e388608817179c205482990da2364440480b90162394414487190d2238c45e4281873e0a023e7c7cf10e1205640588e510294a263d486f09013238c4045287877e0f3a40bc8d9102d4a1606b84bd01f51f5e46787d6a5070424086802ca503042c083802c87670e641d9527f8e4604cc292527d80c607aa93dc373035e0eca93cc0d505991b163c38783046a0a1235fc6c50b0a1afa93bc1bb004216340f6527587de0ff480f527385ce0c8a0e2c1b3038949c60dd858b058a07b2937c7870efe04c41a8526d8cc6199c8f4526b80b6017c0cb5269808603ea933c1ad074d) (ReplayFast.packedGroup 6 0x2fea9eac19d279f4f449cbc363272d4f2e3978352a74b32e45ab93a514e206749e593cf0fae22a49e88cc10f6e18a49e9d3cd0ad54f4629e87a50add4f3e23b8c9d01562ebc03880c4a79732f45388b57274a0abc5d753ad84661dfc3c18353030e4dea9d2ccb914e24e9464993ad27954f369b9852b0a621da43918cb2a75b4eec66086290f6e4eb29e5ca71056232f29ddc7b3033a4dcc1b4853d056215bc65e82a505322fec9cb8c4b0c5a320c1198266a74b06749b98af3274a33043dc83af05f60c5c63a8101277632f423b8c9d00de02ac08d93c98fce4f1e3eb80c4a77731d408087af27694e969dd8af302fe05ec0ce93730a7a1e942b788a70fca4f1c65e87bf075e01bc17d8317274a046a9e3d37327920dac1b18bfb19060a749e38c4aa7934dcc1548bfb053a312c9e18c83278f08cc9e2d37b0f160d4a9e1c53d024a4e1a9e0c125277f1c5c19c53bba6e60ecc1d6879f27714ede2fa8240a72316d4943537399724e449b953a18f7e19d2433c86711514dce5388cb92742324c1528bfb0532312c0d593bb19261ecc9b983570c5a15c4457885110a60bec99193b70f024d829dbc1d705ee063493f53a1a7764e849b9837f0f7e06bc97d8cc105f60c5c57987a5276d22de45b93bd911a13aa9ddccbd14e24eec1588c92a7774e841bd93aea7732bcc17d8317276f31d408093b5835601bc9d9c57126d6046a9d8c0670396087a9d5c281050e193412253a5820231d29d0ca7127424ec465e87b7274a2fec314828f27554ec69d293af85522fea9d2ca7127424e9431587b706fa324c9d6c29927574d8462553a9909e22ac2b853a78162111a9d2ccbd27420df464982b114e14e866608b5719722bcc9d08a70a7471cbc29453a18a7a1e9423881a1273f0d5c0b9c56f114a22a43f687d7029a05cc03780c4a73b189c2cc539b87a61b4c08284eaa73318b43385397824a14f4368c1a1270918ee41388b1057e1b4431d88b4a7271ca409a82c706a94dee119828491d704ec29347f58fda1fd23f8c7f111d54de690c866ea6e74dec9b993788a3b04ac28e5373a6e62ebc1bd8bfb054229c29b9d393197233043d28b57034214f42b7937317f629c41508baea72b015c0f4539399724e462388a70a6534ca42b7538f8822149a9c3c1a1270d4e360d18af2a71704ec3978526a713039c0a55387a61a4e1697f814ca70718a494b5381a5e615ba9bdcbaf26f629c29bfc7230a4d4df631e83d3088d4dee15582a119260df45fd5379975e324c1558a70a6ef192414253758ca60a129b9c8a50fda0d5c1b8936f19054d563e58858a6931c5428d5339807a01d2994c747261f234c4525309899a03da983c7d111454c060d792faa5ef014c02a8196a5d705e445c52e3814a006c03a457f919215fa970c7a525a314f49ab52c98c920a0a960c843115d4ade06f8699059d4a96008801d01f52ee60dd8bb884ff0e7c13f52a180864b02949c55d2541499e1cf9328a07f068498041ff80ce07fa2b6c7ab0ad92ece2d292c88c2b0c1c30a4abd853e4d5247bc55f269123d639092ea91e70e7c99c48f197662af2477c2af260d23a61c8930e91cf0edc81f48e58bda4c22471c55f25ed237e0c0929291b300dc95248cf83664b82456c03d256d228601c92e290f7168c96842bd83720af20e0c1b3038108b60db822c846306dc118422f836e08ba207c3bb081d15be2ae856e85c70e5417141d5836a07520e8c1b503a1074e0da81d285cb0e541724277872e09da0e3c1b3038d070e0d981c2839306cc0e442c183720b02429c39124cd0e9e1c883a687930edc1e44483877a120a1ecc3b907b111fe1de847e890f0ef42434481877a120228ec55f0a3911162b184448fef214c3fb485190a62142421c853108520de429883682f322b40bc47ef915a1fba424c8ad10f51fa645687e8801f2124007482590922092403c849100d20c642488308f9b22843e6489f9142227a442c8a11109233646788cc90f3233c43c4867919e219a444c8df1111223646f888c90cb237c43248d391d2239a449c8e9112520f6474883c916b23bc45a47d191de1f42448c8ef1121222e477888a90eb23bc43a483b91de20ea419c8ef1065232646488d2913b232444e48479192211a41cc8c91071226e46c889a90db2364436482391b2208a410c8e5104122c647188b08f87238c3e1487d91c621f23bec8f30ef923b647b877c917323d43be48b791e21df245ac8ed0ef915fe45a857e916722cc2bf48b1916215fa3fdc8b90afd1fe645b857e82f31fe40bc47f78ff605e23f9c7f702f11f463f98178801f1f4400747cd8f9a003a3e1c7c3001d0cee1c9833a866b0e4c19a433787260cda19cc3930671146e2af851a89d3158427444e78ac2139a275c56109d5111e2b1844688130eec204440d87761032203c3bb080d12161de8484a6af15742b6456b8aba15aa9a3c1ad26ad4d161cd9346879f0efc1e740fd8aca03f2999c39926654cfe0dd933ea66b0e6c99a531b878a4d12986c1ab26194c162f6931aa5eb1a6498252ab876e4aaa967c059259d4aa60df92a8a5db0e4c97652918aca4bd293fc39f2521153e2a7927e85070e7c1414289873e0a2222fc56908bd08fe0de823e848706f41214241837a0902290c5650a41105e1e18416a4f306fc93c44598ad2116222bc56908ad)) (q (ReplayFast.packedGroup 6 0x521621a866ea9070e6c1cf9490a76f306c17f8c0a9b570e6c1cf93b69a5734ac6d5547782be0e0aa37cc910532312270dc59d2595385e34782ca9c270d6c6424e0f804603e2705c7330d8537fe1cd839928de03da6fdc39d073237de38183229acb520c0e34d2ba90a37ec6fb947703de0e741cc8e130b46385c6ff803b119e200c46483fd1c1e34ac19186e90e06386c33e86a70966127c2538d651c1600fca44549782c249a2a4ac68d0eba1b0aa49cb4b16920d745ac5491811a08fa70bce130b465214a3b81ef073a0e6419186e90876385aa47c7ff0f8e200495c85a304b2197ca47529f81d24a7c4674e179c2e096432f81c310021ffc95c87c7291f183c2bc85e2a91b00dc074929f038d4cde2769336a9171a1c0678482a913035c07c548795de2bb42978af4a90b0874a3b54798b6a133c1e74dfba8ee07bc1cd839d07320b2c97393fd0d1e382c6b28e1b095600dc2d681c710062324a3c86e906464c8c6fd54838d4e51fe4648802a8ef0e74a3b839918da2e7c1cf947ea903011c943547f852630eaa3bc39d07320c7ca3b547d8b6a0f3aa3dc75f070951e61cd839d059619e434786a71c3551de1cc94731bf551d6346931aa8e751cc17e830315c951ce55a82ff174551c61ce8399063d51be35a8386a8db0e741cf805703c951ae1c98717116951a60de81bb0505124e2498506a8cf1eec33746938d2e1a4aa32c7170e8d08d6016935b0469518e01b81c0a8c31ac435c9326a8070a14143823703b61662447c7810f2219ba43cc1ab0156500c2b847738156223c44588791146111c3b9944ea7f71e949fd53b9834e01bc23893b8a8bf0494a2ec717066d516e37182f8a8b31e94297856ea8af1ecca275455833a514e9e388a8a8a30dec1d9544f835611c42b8544d8da60414171544b863a50faa24c28727561e0c93d544786d608a49e0544586d60d8c60754438a7a0532a20c1030d9a13a23bec669119a1df25e5c53d179550fe3de92faa87b50f410a820721c950f67fb82091f6550ee39e91e4a87315c4a178837906e22baa1bc4bb0a0d4bbe04681bd25dd50d629b853519f950ce2378d0ca70b06840938531270a4d5aa11c307284550c608f8526a85f0c1c08086cf05c52cf625f8528966b2cd4617853116792cd6297853d166950b60878506955f14bc55753298e2a4ca2a15c1a7023550a636686f0a84f0f4c91454258202040c6025423820250863d593b3834e4ecaa0fc13106a54f9e03793e69927090c3258c92a83b194c05d845ca8370234a0cc5f50485505e0468242a7cb0de49f2451d8e3a1472a0ac1312669078605b81e1050d504e01e80a4a60f157408193070ae150462d886bca7e7194c9f9540f80de046aa06c5fd0489502e38a8746907b20f40a554098f121b7c37293370a494c3e29c930ea80f041c1785405a5ee01daa01c445280321e445453ff8a72069c9fd53fd81aa0b2298fc10f0a094c3e98f930f26194fee9ab930f0e894ca63d29328a7f30a1c0ec81e106494fde9ad8286a7eb0f141e18522a7e702ec14353f188b64cb466053ef807e01dc9f6c01d01e54f4e20893eaa77b4f4c08d4877a77a21da9f5c77f0f064fa629393d5830e4a2a9c7c31725f61e043c1938e8fe31fc40a6483d8fde210240dc83d10354f4e3f287f2a79b07a417b53bf8fe21d129ddc043014908d611a8284a75f0e4c41d87d1066e03fc15c82f4a75b061c29353a5820204629c6c1d705060a043c8938ca71f075c143938d831a0bda9bac48925454dce2e7806307d14dc61b893aca5bf08cc660c0bb26e932f63298478997302ec23c4a7180ce072c111477b8ef629c2659c03f25ee00b264ed30f26ad324e2ff928a9907172c1f44c758e464e3a08ec1a101ce04748de477b8ef611c465c4c4b81aa03e25fdc88d114d2ebe073814896af224c45248e38fde213a3bdca710ef6324c47182a517f52bce32487b70ce9238e051877b192629c45ab82b1053232f462593a511c633049dd8cb891c71edc31592de8ef729c49b9877b27c232f405193ae8ef729c49d28b5711c632f43df877b17f60a3c9b8477ba6e632f43df83b315e6060c0bd83af197215749c693a5277e229c45188350ef6312c96f93ad0c56320c9ea8cc08ef721d417d87bf07324dcc1cb80a9052a2ebc18b8c7502021f4409381251966320c397835105724b9c17085290d8e1dec202879d088a191c64e53c58c8e4e829dfd3d1198218ac9e948e394e24ebc5ab82af175e32e49e69373053a312c9d68c8319724e349d2930d11c64efa9d6d3ad04660ecc0bd817f27894dee3c5937aa77f4c3445193a526e647449c393e9023e049c09293bf1965238e45193eb112202ac4718c9ca7d74dcc65c855d072604941b187d119821ee457983af02020c5c63a53e99076089c1198c83024a4f0c19c8cc10e3a152c65953cd8a7a330431a93cc91c7116c32980bb080a10449bd8cb319061c7447153cd8f724f329e5c8a30ae14efe9e58c82825f04949df412d825a04bc01653bf86c64efa9f3c10102354f96098932ea7af04b40778166a77315c408ed36b02394e9653893a526e64ee49f08c93054a4f5a9dcccb914e24e949b98cbd05621ebc1578c93175e4ee499553e38dba1e72349c6930f394f860d793df8f7e0eca9eec783050d4f6e02c8076a7b31cb41a953d78146) (ReplayFast.packedGroup 6 0x36c41cd839915ae0cb46de8cc98ebe09941c24ad787360e746354ab79b66002416a839d18de36cc55b8d5f05f61e1c1ce879507322b5c6f88cc91baa12f4a784cc98cfa002416a839d0732033c15f882711a2538c3534ad789a6376a55bcdb300120b5455b803d1b8e332456b4dc7956e00240fc8039009201646e385c503aa52844084ad7873a0e7c1cc8af715ae0a645074ab7801207e417d81cb073a349410d8115156d347e0e8857b057d153e68f8ead0a9d332608a80771a49317601c839b07320f2442e88570fbe4ae4075861306d20d8c63c47d98f861f623cdc43d085237846e680870bda146424288290819153ea4c8dc107360e741cf839905924ff416580231abe164434782471be236c4773854f070e0e140b282651dfe378439e8dec8a9f37c46ea8dc11abe12a43c7839b0f361e1c1cf83990e663bfc1c181650a9e378427087630852373428c8cc918ba08a46114eff849209946f685e91dfe23143094ee7873616441cf82471b6237546e08d5f095200246de826b07360e7c1cc8c43187a30fc270835d06b631342aa8b3e9dc720240e94ead9a3e3ab42d58dc09d5b347c1cd839d1c2e37c268fc2b91a3e16bc2d694c69a3f347c7568ee300123c6477381f100763c1a773cee71f253c9e2f4860e9aa700ec6a94f1987360e7416594991b123b9c6d284a70b2239546b4803b001207c41258ef89e0f071c4028eff90b64aaa77ccd4303893b9e1cd839d1c2d3b8e68f8ed09d5b0e6c1ce93fc9cab0e6c1cf94c49aa7350c0e34d1f87360e749fe8d1e9a6b1bb43534d1f9a6a354c72a83fd1a3d39561cd839d1ca30b2471dc01d1b9f00f403b4d539a6a00ec00481f7119e201442d92ab007600240fb88cf29320e6c1ce8d531c2e3d8a6a9c80510b612a41e44d43a942201269ad4991d7e0ef400485c103ee06d41cd839d073e0b249fe82cb004635d433c8591006e091c4678e250ffa22c42f485ed1dae10a47594d2b84d638923e4c39b073e17d4a6240099a5653240048d531a5652d472887c907de392a3e4ce3b00123ab469a8dcf1aa6168c6a1842d083207147358e551002197c2f387c89c7734d40048dcf007610bc7254d35801234aca5a8d3529923942714c1c31a774b5c3074d359aa60fcc69580092992395a004cdcf1aa6168c0d980091a6a38a4022842f084610e469d83b90b7e3ab40e287fd10024ae471d83f31e0e3ccc2f3928f11621cf43438f451e4e16d426192869c77354c69d8d35085e10ec71d4d3b9a6a108c217843b1c5200246e78d530b4634aca5a8eff1dce3b8c32e85e70c1e231c40381c503de083ca368d3a9d5b354c1048dce9c5334d46a1c3c71e32373a69ac0091b9e354c2d18d2b296a38a479c8ead1e7e34d4a3681ef038a200495c8d431df13cfe6a98d2b296a53da79cce290012373c6a985a31e723cfc10481c49e7f373c6a985a31a5652d440092b907f20fbc773841f29d64b2a79ccd531a5652d41fc83ef1dce10d477f4e299b9e354c69594b5049252bc79c824b07de38a279ccd2b29d2373a004c0091b9e00ec78cc25929e500260048d2b1aa6373c01d94b508763ab46a1c43507e63ae2004cd2b1aa6373c2d18d4328da07bc00481c29a87373c019803b1aa634aca5a8d428013373c01d88012572002477ccdcf1aa6168c76b92cb0bd2179ca7240099aa6373c6958033007652d43c78189085e108c21c85270012350e6a18d3a80133be46a98d2b296a0e741cf805703da162c00485e71dc60fcc7834ef99a56354ca5a8eff1c770fcc79f400990024ae43fe8d2b1aa6373c01994c3006e00242d181b3116219f434392cb1b3e3e647ae84c72635354e71d8f391f1a3c646e785a91a56354ca3681ef0386200495c86130e660e741cf805703da16e40d994b51df20ee43fe88b10b161604a6587870f2a5324732867d0d0e3e4c7ab86bd0d86533e25d870e9e7334aca5a8ef9087610d476883ed1e7138ee6958dcf0492092c71d4d539aa6533c69594b51df2354c21794da9c7752bc71d54db87ea3ce2a67d4f51da13c662f485e71c76530478c4d439a5652d4a6d83f707e610bc6a14dcfa99e34aca5a8de71b8e370421783f31b9d53ee14782a518ad53e602b92b2a9ef0fdc75654cf9a5652d4a674ad9853a0ac456c54f59a5652d41fe83f11df153ce6958249295e092ca74843b1c7d4cc63469330a9e31c2c99154ef8e7a4a3aa55c743295553b61d18beca9d7179c77154e98492092ca578e24a9cf1ba435354e59c4a530475954e38dd24c8aa70c307061a2ffaa6fca3b29bb2f6414c8beca95f0e6c1ce839f048252bc11f54db9d5a0fdc69a54d996fe0a645c354d782c603d2a39d473173d5356376877aa9a7134c38754d18b221af2a67cde707de371aa66c011003a03e2a65c21928d953261cd839d073e0b2c164858b003a07b2a63c39b073a3b7470b8e4aa98b023412354c3a96a0e741cf85b90b7e07b402b8d3aa9830e6c1cf94bf8bfe025412354bd8066233aa5dc5ad038d52e62b180b102f14a7e064929ea96f221440254b5873a0e7ca59c5cf00c607b2a58c037022a4a7aa57c589295b006c0f654ab8b52072496b928ea95313b4a53c05907d1529604385ed0819528e276850ca943216c1e4549f827e1ccc1c4549d8872059aa4dc68d0d7552661cd839d01be1a6416854918cea))) (q (q (ReplayFast.packedGroup 6 0x15e641888e30ff615e47bd84b3057a3e4a2bcc0091b260af46d281f11b1a129c6c485af007600240e38d710ffa15e42dc85c510be35ec27683e307d2110400e84970a2e147c6c08087081d1fee00481f70b821fec6b48d931ae20af46d24d718b5e00ec1db8009036a19f40e387fd116217b42138d809ad300242e081f70b5e00ec2568da51b1a37ec6b882d5038e1ff44048d688ff700240fb85af00760e741cc84af0966071c3fe88090ff605947c38f691bee00242e08e8305aa35a613581d08ff700240fb85af0076071c40092b90ffa20244098807076e0e6c1cc8383001217040da824904ca35a47cc85e904d61fec11682bb03a135a61cd8399057a0e1c7c087330bd24b6a471c6811ad212bc2598e35057a390a418c83111c52ade1cd8399100a200c3ee88c901d6527c35448e3873e0e646448c43051a2fc2418c5af00762ada340c25f2905183615f82c105aa0cbc0a688e311d109d606782748bcb094c1b6c5af062700ec41842bd87360e640b28761070d09d634384848107013c0418e8f007616bc6af880510b60af475288e7057a3a9401d85af1ae6357c40092b9095212cc74c8ea90d1a09d471194c12906395474a82490b06382c94742759ae60af4752803b0b5e357c3fe8813001206d412982751d2a09ac47242bd807616bc6af87fd0f92388c4098009036a092c13588e508523a5213ac4af084e3a7a042c39b07322fac5f6835b1661020e027854f010602146ba414584920944a418e24810b153c725800907360e7c0428ad71c490216064803729821f2472a8eb31dae17942c18591077616a46af87fd100e209c0a28733010909ce16a8312828b00240da839f0d863b7433e873f0ff60afc0e78c4c810b00dc68c85a904ba357c3fe88031002204c4138847257202147128ead1ca902160648009071e0cb42f4822d04620b041b6836f057a183413a8273010a1a0434287b1028a0b749754d5f801207c40e34ab7849220c66a181c88107020c1cd839918f632241ac835b17e2028c5a64083873a0e640418d6d096639bc72e88311bee3922418cd6d096639bc2548e590d1a12bc73185af007600240f981c710021ffc95c87c71062094455b87330eba39ac68ac5e90c252ade00486bf0d861ba42d88e651cd617042f1865d0866395a418ce6f1cb21a3470f8db12906395473582490bca160c68a86c2810700241cd839d0732020c41884a9096612bc55b82d518d631b46e6835901462fa255bcdb10b5e00ec6cf8d5f04ba072440092b9156d36ce1ae8bec9b631f247218e2f1c6a16c4a4a4d5f9f323a2c7ae8f711c7e1a343818d5f1ca92ade2f38ab69b3f367ca608e551e463c3c73d85830b221c0c3604d9f9c6a109c7154d5f8b061b0255bc6130e662adc7218e211c62317638186be956f184c3998e550b06164436192cb1f2520c62d7803b1ad2520c3e48e550492367c2f285830b22072440092b91176184c7058da4810700241cd839f15ad013e2a7839d073236cc6e08ab71b6e013c4188d5f010612cc6f88df71bb5020e6de8dc100120e6c1cf80831b622b5e1968ad6810736f4064808290630e6c0278dbd0a9e36cc6e088311b620cb4004839f15af09ac61e48318086520c3e48e55049217942c1859110621e1c33e86871be2375426380d726361b0c97c80fa906337b42d383b7001206d46f385c1259a4b2a40cc03d27b5020ea41824901051e6e160838990621fea138c009071e09bc13892ea81071f2472a8ded0bca169c62e404f8a9e36cc6e08ab71b6e020c6ea80cf0d0e2b5c1cd8399009e520c1c283831b62057c0b28d5f07121e6c6f6438980722b5c3c787870c06169c3b183c910b63c1a027cdb3156e36dc0418dd50d0e2b5c1cd83990712357c02780a3070d013e01c82651bda169c39988191be2013c35448199dfe216c6f0438984ca0e6c1ce839902be0e1c1c48dff06450e263c787870ec64c243c3839d0f2a0e64383832281071e3c1cd87870732020c6af804302be035c1c1838701f6099426384c10ec5020e56b80c9103223547838df10cfa020c1c44f07918a0e6c1cc8eff29060e146d887330ebe37b42d385e9049e184a77fc8c507360e64124826504be37b46d885a70bd2028c1c38d158e66184a40cc03907360e643ee885b103237c46f0838504ca34526f0c75f1a2b239c6f6481987360e644508083027e0e0a1c4c5ab00720e6c1cc86a90e660e2409f87db81d61f6c42c83c8810719f42d5803906ae0edc68a80090492099412f8ded1b6217a4135804f1766020c42e83c881070324004838f0fbe2064418800f01d603a411682bf024a066c0808082809f00e402740838fa21fac0a6404fa9422352007c1b50106013c0074ad79dfe375424f839b07322b5c6f08165070e1d846f884b31abe035c9344eff894e376c6fd8df0956f0e6c1cc8ab71dfe3c1c78c8dd50952357c0af83869e333c1c77f839b07322b5c1c381651bc13c1e7838db29dff36cc77f8f079b7a002416a839d07320e8c6364eff9b663bfc6ea800905aa0e6c1ce839f07322b5c6f081650706097c61d826b1b612b5e2578d5f1bb6010c56b4eff894e12846f887611bc13b9e2c886ba9d5b17943094dcd87360e741cc8c6b18da0d6c5a34ad782be4a1255bcdb300120b5455b85a70b5637b456b8df09b8f14642424ad78f92) (ReplayFast.packedGroup 6 0x3c07685671ede12ec26584d31eb63dfc6ce85130e063a2408a8d57076e01640a18efd0a320fb478e841f1e790ede0078ab71ede134c6ce80ed0ace144c3818e89022a373c6ab4143801e2adc7b784d31b3a03b42b385130e063a2408a8d57028615942b480591dfa0f4c64b414382863c7420f8f3d015e346476a4143815e3b540078ab71ede134c6ce84cb1efe12ec7ad80cb093e159c2b285690a3212046808ce7081a3e4421a84631e7902be55b800f099e3dba007cf970f2e1e343c28565001e3b547b784391efe2adc25c8f5b085e3cf4211843b1e3a3e443b1866d0a321cf4a198d0a801f3e5c007849f015d003e007803b1bd5003e7cb85ab07922164464800f0cf61df435340ada3be1bd2007c0ad1f2e16ac1e4885911922154413885d01da34742b3855b0aca3d6c1e292f51cd2003c6ce8d991edd003e33e87df0b560edc45080c90d521a9c0cd8127102e0b0415f85370a360d8c0808895112e20d442187f7285e003c9e040ad9f2e16ac1e48859119221743ef8855104e0edc0768d1d0ace159426c8f5b078a4bd473481b90cfa1a947bf8f6f1b32367445080c90d4e066c0a182bf015a14f435440ad8ace156c2b285691a0233ac0829441015a22343f94d99897a238a352cf9710b2232442e87df0b561a943998d99096e3dba6ccc5670aca0f1497a8e6911c615646ce813f11411a967cb85670aca0f1497a8e690cfa1aa226ccf970b560f2442c88c910aa21f433d847f090a032c6ce84d91efe36946cc86a50dd2367a6d2c7850f260bec3848d9f9ede13342874d9981da15946578103034e1e949b6935689b33e5c2d583c910aa21f433d84850196367406384d91b2703dc04f80f889b33e5c23d852b078e13642d583c90cf621644648d898ace20c641886a690d321a4473440d8bce22043e5886d10b2103400188e6815f12cc25380af1b39360624b933d1af700542c292869aeb130c4c84d738e06143a6b8c5670ad220ba5b5c56516d633e42988cfc9adb15942b48d5f812a17fc20b4d1f8d1e0b3a68cc3ed1abd03b60768f6f156e13346ce84cb1f2e12dc7ad80cb09923b5401c849f25560b7e16f885c9993006c0524b138ace1432057c8e31eb502b605680af0f852abe19e838481db3dfc5878deb1a3e03b23bec5670dd23462076cb131ada0dfc09f8cc91b3a00dc3998f7f155e34743c687851f2e1d8c2d684b115de03b457287dd0f6623543be86cd0d5535b67bf856515de2bb42988aa49ad3159c2b288849abf3bf4695c5670aca15a41f183e50b12006c20b4cc99a5633246958f7f0f1a1e142b28763008610a40798f1d01ae3d6c28c8aec9a8700ec77c4d2b82be2c4e3c687851a3e1d9a3bec6030ab615942b48aed15ce14c455283790c522b8c578871d0c7a11a43be4b0f8aca521a388c7111a562c3c29e8b129a5714c429b8b189a3f3dfc2b3856515de2bb4297852d15ea2ba435a8d198a263dba664d2991edd2ece384851296cf18a423c4ab78ace14347b74aaf8ace2baa554c05700f5238e2b3856511c52646346933c91c7035c24b4885878a4bd2418c6e90a2520be02c83e490572dac2978b66902f1a1438b82c0901b06ec10e47398aba14e4351856d23be1bc2388caa9155e2aaa31dc7bb0e1d18363db87108b8701440e94579910a20ba2bac7bb0e0e1e4433645118e46148225fc1330a510e3e28a86d90a190cc617381ea865f0b9c16642df8fbe03a216ec6e90a210af6372942c8577033c16085c3039109c6411880c84a34d541e4422d83e207120e8c80510b6051601d85af0791020e0278083028a16bc01d849f1a86357a0dac7b30add0516041849f009e153c004839b073a0e647258d75006e03240a282d505ba0b7c73881d10d02389411682511dae094c0e488050fba03ac09f81b51dba0e1c35a8322836b00dc2a78e4b01921a047128253039220143ee80eb01d2066c4008823100623243fe88270bd20d5c68c8009036a0e3c1cf83990cfa0b043548bb3065e0cc439c860d029a09c44c887eb03e218ec15a42518192002413282511dba19f40f8857884a30e6c1cc947a845b0e6c1cc85ad0b523b746648ed683a3392c0048d75028a0b5473880c9006e3a3c0e88d5f0aea15dc2d48ed70f923894128832d28c60b040e6882b102e08b20e8ce8f1c9635d40648037093e0e741cc880510061f7446480eb028e3b2c0e88edd064616b433e94e683a3132c7624145801207c4064803710163b740e88e8f057605140e042bb8192127c3fe8805104e1f7415f80eb0d0e051c75f84bf1d95074601b80c900122adc0e84083809e153c0048083057a392c6ba8681006e032471282bb064209ac0e8480b8b5a19f40e382bf0b87209c3fe432183e200220e8c3210ffa071c2bb8573057e202c0e843219012209c68f42bb809e238c76286811c4a153c72580371a3200240da839b071e0e741cf839905aa0b7c73888311a563b743818989187a30fc35f83210ef60cc415d875f03de1eb476b86f10b5217a446d81c7116a1ff42e188b09a5700243408e25036a12c476581651a56092446c87fd102623942138eb29a570e6c1cc8382956f1a0469548e390620e7c62148318d021fee712826b001115e601b85ad156e071a15ec083009e153c41885791ada12bc2598e63057a39ba2bcc83111c61fec2bc84af1b31)) (q (ReplayFast.packedGroup 6 0x23404482849b4704cc2924d99808201da6cbc7910f161a6c90c4d8780c20f92544cd871512119c2398cee9513361c5448465153536262fb84169b0f11c423784631515360e2e383e69af71e643c88567021a14146b9c05d032d34fe0ee82f69a5b12b425990ac9a3735cc68d8d3f07ee34b268dcd731a3640441f990169ae735ec69f8d731a5935ee68d900e9ae734fc1ff91ee9a5b34b49004d3f87f634fa6b6c3ef07f244226b5cd6b07de0fb49254d6ba4620fe49124d658b82074a6b1ca3b17de11ac5fb4d3f87fa0fc49104d2d87fe0fd48fa4d1b9a3640b41f7901c9a370fe41f69022925f1a4c167492d925a24bc2cc4d199136220268bcb4b1912039c5724ced8346069c54e4ce786b62d4a671c64b0b31325e3c5928a978f02ac236863d088d2ece046824496d31e0c3c5876296af1ed43834b13835e0ec245bc1271055228647b8b570ad522560d0814a906306ac2359458905706840a64817854e0ac452445bd8f5650a2024c0490b7a13641e8880b885e338a38ac0cb1b8d16f60248dcd09b112760af808d04be4eea24bc0cb0192396a1dcc5670aca0b76346849c81db015c03b404d8d1e1af2024c5bd0d4a012476d84d9086a0fcc75e40498b7a1a946e285a30366205c761871505ba13641dc857310163af424b80ed019600dc12c81c50ffa20ac713841f1d6e021c3e18049009a373c69c482b806e205c7618259038a20143ee87fd036635b475b85e7116219e43438e4f006e205c76180cb10563a4c075814708663b3a415c08d067a097c165823f03ae2e02405c3f309b11fcea4083ba8efb20ac5b447158b7a1a941048dc48d4b133c5894497892e0eea2bdc7ab2709125e2698b1285bb136416e842f09b20fcc70442dd87de380a076c4d907de127c24b899101da00dc2d1857b09b2159c76184a51d9e3b246b98e75041a071c16e83f31d7a10c4a478eda892f03b401b857b093e13642b385650b7a380c77084ab1d860f1497a8497267a393c063858b07ee34e43528ced05a6082440546a59dc21e143c9870929aa39d22dec3ef09b103b62bd80ed1b8a12cc6fa40ed81da15ec24f84d913220fbc76140ed8af6127c25480ec8af716f424f8585267a16d421c857a8b7b127c1e784d9093e0fdc5898d4c8af715ec7c584ab1ea915ee25884a51ecd143e2528f4e89b313642b385691a31136644a857b192e143c26c867b0e2a34b4019820f0b46159c24f877d038e200c46488308a1f1c54696820f0b7a0eec450877d09a6143c1128ba68b7b228438a8d2d041e1a94a588d630efa1036381840c8af715ec2de84d88af7159c2b283c525ea15ec45b8bb3093e12cc24b933d1af61fca5d9c7151a5a083ca5e880311921df433e85a31b1122de1dd8d990ef91fce2b385690fe5228624f889596261df240bc4bb13211a9606580c90d4a325c34c857a8e2b35c438a8eeb0ad211e46b887151dd61e5c3c294848e2b1e1423087970cea199c2b486eb9936118c65b46a58ace159406380cb093a325a2eac15f277516fe2f086a68b7b264425d877c8b772f4c2318bc68b730074166457b8ace15a469f45738b7e17042dc8bb30efa175440b8d6b1c0e15ec6968573112a0eea2bdc0410d4915ce2df85c11aca13643be85d5102e345c2de85bb0ae615ec2b3855b0aca00c46738d1b0ffa2014401887d0fba232437588a1192d1bae06584ab090603a424286a70d52040c3758715116d35962ea88170b7e17043be8bb3099e35ca68dc20f038d17562df85c11aca175424f84b3095213644c88c968bab2ecc2df85c10efa175426c87030b7e1704206877c8bab359401c85d519cd345e2b385691a364d7468b4d658b7e17043be8bb30776339c6cc850f0076325c26c84a70bab15cc2bd85d50bae35926bfd47f038d35be01b80e8976716fc2e08bb30ef934fe729935d1bf1325e2b385691c1a4d747774bb39766325c69f803719cd34fe67385c10b7e358c1068573038e201442d85730f0a159c3c985130a1a1c2424f84cf0792205a696c5670ad234fc9ae8d2c9767159c5d984d30a192ece3c285670f262eca6b5c5670ad20f8a6b1c5670ad239e49ae8dfc9a3b083ca5e4ced84324cfa673c5670ad23472287c7030a1d338e79883f31de522ce671853919d9143e269850e8777003c1dd8da319ce10ec6bc43bb801e0eec6c1841f084635fa1ddcdd51b5235bc6b5800f1ac6168c0d98c97077622cc95c8ce71af210e42178d971b0e1cf432e860a9bab003c6738dd50b6a35e26b5c5e70bd2360c6b68d6a9bab339c6bc8045250e133c6c84d6f8ace159433d867d1b1622146b74dcd87de3b220b1c16301ed36de79085191ec136c66d88b7a9a47348c75e4d7f9b0e0fe46bc4ce799ce0fbc6bf4db19a1a14c46884daf81aa03ca6d2c4cd1625367e3768c1a9b3b10c433a4d818b82012c10181d29183168c4604d678b4607126abc5f50489348e1fe83ef07f23bac6b88d469a3b17042df8d199b5e4d746e54ce79ae20ff46914c978ace15a42e085bf1ace4d746bf4ab78ace1594450c4b91b01225e7bc86ed1d0122562688b12902f159c2b485c10b7e1fce701935d1d611df62b385691c224d7477946a584322aa226cc5670ad238749ae8f04881b159c28943b79ae23bda13ac5b3250d050e25080ed96263b22057c51904e9003e0578ed5156e) (q (ReplayFast.packedGroup 6 0x233432982fb06ae2ce477e8ead0cc629040d28ef88e7744ac39d8fc29eaf2a2423c8b391eab197c88c4f45853a2afa5edcbdb053a28f259cca8916713cfe108806f144d3cf61808ac29e73439c32f90e490cf219c2b846698f5219a2799c34301264eaa791c1a51d293c8650482af15611a1655882ad15890cce34285c506661e6a78ec1ad1cb53c6604682809df30ac477c4f0782fe057403f82809dff4db42b84efd958a0ac45044ef99d2a2922775c073144d3b7676e829b055a2dfa76ecb87052e2f7a76dc1ad1d293b563bd8bed061a2b02762c15f01ed3afe51d8ead85622fb2752c3f707fa47da74fd34725e6214a74ac7b32752214a749d19707fa3fe2745cc1b05622932744ca4d17cb0a745f24e7b97b20a7451d4e6f82be220a734c023014933fe2a88762919b233414e829b148123365ef82b114710cc619888cd19fe096c87b4cff866233fc4664e5b815a15c267fd0f70f0633fc1d794ed21c933fe87b825b17f2198c88c843319fe396c87b825b0f161e0c3b48bfc9cb743dc3a1912722461c0c26585149ca71c0c28a4dbb893e156267fc78b0f061d9487b912d0e7e33fa6cfc6cf0de933fe12d8bfc99e70a941508bbc982311ac60f4c0f981e29041568a26981f0abc1588b86981b0fec8e948cba3be15c2334c6cf0cd21bd446e88ca967311e488d48cd866244aa3ecc8a9119a19a2198c5830f060cc41d787d90cbe39ec12d824f21b643140468213048609ec10e934b17792cae3bd8b1f861a2bc250ec29917c51f663c18331075e160c3ec90f921ce093410983a321a60234121827b043a2ef44bec2a914611f663c18331075e43e4873821307462e1c60c82250cce446c5eb91110fb216d4475c3ef220d1f6687387830f2244bc3848d9e8e6f09ec32a45b98fb203aa221c10327650cc62c285830f161e0c2dc8667066223ac39b825b049e431404682430ca60fe487485b5079610e4211876521f643d4876873d19fe33cc25884a3088643cc82390f118ea43aa475c6670b0616043c5878321f21cdc12690d3011a090c329827b043e0fe488385b50872108c3b2912f2252445c3a08cf308864444364c05907cd0cc62dc83310d92096c39bc66717f11b262c187370d9210e421188ea8e6f199c2c08b8d03fa085485c8fb5179e4e5486282690bd2386c45e8813036e43b421186c987f243a2198c66721f20cc412690d3179e430c0fe8bac866343e43c58783171a07f410a90c3143a0cc435987648b73160c72d85b90d9225f412d824f218a10bc04690e90486194c13d8737043d25f672d86c90b72160c87c842f049a441c869808d048609ec4be49818ca6360a364c6c90b7122fe2268d828d931b240f785830f161e0c219842f083e1da445f865f167230e419587432206444c2f38e1b117a204c404930507fa433c7df808d0432090c85f82690ca635949678051221922fe2179107117e25f610f83ef17ae444245fc219163d1cee1fb91108e6f4b3c1f790ea8d9307bc17d859b0f161e0c31c8433085e107c3b490f90cbe26044be8c391b7636fc87a90e921da1cf439b873b0bce386c45e88bf0f8e0ff47da82192172170436488b08b732cac2dc4bd7889a4b3a5e7c5830b0239ba595c5830f161e0c219841f0ed223ac12d824d21a60234121827b218607f47298bcf17ae0dac5954bcf855228dc1b58a1a91d71e2c3c1876921ea43e432f824f218a02345d9824304f642e40fe8e5317ae2cac29b88eb179d0cc62c185811f86015c9ca833104f639a486b90d3065a303c2ee8c10970b441c58fc3fd1f8528762c185810f063f0c02b9395066209ec73490d721a62ce450e832d055a30322dcc78b0f0610cc3b485b9170a2c7c32f8b8d187207f43a190be963f430c89481fd1ca62e4458f853d17152e1687c90b90cbe07f45c645b98f161e0c21987690b0a160c2c08e89170a39a417385b906612e1659c85df1ca62e445c28363163d3a2687c865f171a08547da803d15513a0e1558c189cf7197c5fc46c98bc61b2445a88db0de139c690283fd20612ce661c8c0f16720d749af8c189cdf09ec0f48e6b8036090a734c78b069e0d4413d8a3f8126090a50ed35f16720abc50e8a3f06c6293a732d11b04b643ba731c1fd2175396e88d90ef0cbe096c5fc4e5780b6018c22c8e558846346a59ccb39288a30e2729d34b26be2ef451882a9170d38a62d48e2885771a1c15d4235a8d208d2727d327280539260d393069c7f02dc9fc4d358b3e34d2450c52d11411ce63d087389c6b0824a474e2b8a5e4ca23b9c4670ee5389e01b929e90f311ac43c4e238342510a710c7a527fd387e0d193e6929711c49da48fb929623ea45bc531116d387601b81c68e2b129438a460d87361832708c5a7251d38362ce92c49c170e5ca5c4e098a6250d2703c46526f915b62ae856c9c071eac30a4d3f8f7e4bea460c10b1a7d1b7601988c089271b742494dff86c6517a63ac4bd266d23960d093d091b3152c63a41b7836e23920d9c1b311b1214e3d988529bfb098ca0d4df9898e51d26fbc2570496452a6f8c3f307f243f24a5c295051e252a47dc8fb051623fa6f5c385071a04c41aa4de7802e006490c43138b5e12bc1894de1a87a08141098fc09bab00fc07c47c38dca4c7a0e0c1b30f861ff40e0427383e609ca6e6c1af28a10b8636782e09b8f) (ReplayFast.packedGroup 6 0x183c0a883a103de166c5678a4b034601bc0008be3015206dc112444588e2074e3d59158836f2b3c03781a305f60c5c604810102361f9c3eb8c3108e20312000ca4b0c7209a432982b5183e207c412882108ce02ac4098809118e1ffc06281c50fa6000443a8447088a0f540db81d325863f9413d8fd48c1f1e0c7cb92ad26be504a0a8c1510cbe198433182590c1e089410f82fb062e0c740e58bdb1d121b3c30a8f451711183e65e860e978f300460283d3178d183e0a8860f04b239ea307c1510cbe198c12c859b0c1d2ce61d792fb035e0e2a307c65304d207bc10f902d04f6076401991631b0607143fe8813036e395491941518c1e092c2c18581167210bc65e8655282e11340a84b398c1e092c2c191df282e2ce28efc60f0496477a59cd1650cce45aa307c60f08c232f411282fb062e0c745ed8e890d9e1ea42ed904116722e2272bd04124360fc4917460f8b0616043078e570ca9452e23784731491395e2c08225043e0c5c72b81ec8c1f194c10f81d91b062a24817924907ee488a003c5e90c1e22f44638813100e001c0e25031a22607fc8a5825704b2092c88191f50ca62a2481851f584960964881865308f2440c8efc653235b2a248d650318b063e5c8ea9031229d46b68b2827b043d45660d594530ae1170e2e285c2a2973afc60c8a4b05322f8c5258653183e30645678467015606a403780c50fae22a4a2b8c30a26b11cc2328a42a25f2ffc1588a3c867f036c19f512d90421ffc0e25129833e0da447448939126212a88fcf8d1dba2e323f8c1270fe2502a0b4d15f07ee45aa0a8cfe522b20fc48af414f829e05a40a85115806e0712444d1152211052e0b8814a896b2224283847b09691f3609187cca22f14f447292ff02a1444e8849113222b2fe41508a6ea2270a8c886c2af147544265d68b81055228aa876c4b306d92dfe55e8b7f171a292c14a8be29d0725f46078b8d1d06292a86ac5811302160c2c0865521770f9c05b82809303433403189808ab314a42ac5031a55a11e432982429e0f145428984b70a0d0cc67c882a70552298a0ffc3311f2e07fa542c2a7055229fa225c2a705522a12159c77b141a0c1c52f41ff88960acc19890ed044a07fa5e7c77b14da29ac2bd8a2083ff2af432984790f064bec2c18f55157a194c5448bcf21c23eec88c90992062237c78390bb03fe0ff419e8bb7008a0b5486a50ed8896089487651038cca0a9c1488c3ea1e70a8c5d150f180be07aa876c97d05652e165c2912a9d273a4c8d650d7879616da737c08b1cdd112e22583311f2f4ab401e8e6f255a1e643cb803d115a5012679c0550a0d2af67cb82a905220a8c514497d99e62af4153897ca19f152c3b14f8d9f1a0a9c14882a3172d3e367c68bbd051a2e6a866c06303d143267d781fd1f813bae02f8eea88970cc422582b2902b449412790cc8897433c53790cf0896205239dc6cf253a387a2f5c5eb0e76093c86883f72191433e154829114a2112e65e844aa0632ecc84c4f1981663c622f5cfc3049e3ec2225d031075216043cc879708960c5c10f85eb03da004400d805f00b639bc0cb4bcfa13209eca0b444ba0620ea47aa8f970ca62a242c08fbb223242641fb8bcf0896442284cd11b049e432a818cf550cca33cc2f5c653043e076413d8d830e76093c86890cb07fe3ec2199cc911db632da066c2fb0c7226dc648877b136632dc64d83170aba06ac3d580ab15e231cc43c857120620e5408086cf114e228c41a87d1116a50bc17080cd0bd60cca826c6cf0e7140c63bd8cb719361eac0d5846b088e50042b85027a07249d48094f33830e3ccc1405023a04e410c1f7901aa03b0f4c811500f827604cc1c54f979f2e28d41458a589f2f0a3c1508b9a9f272054537433f867e0b3a7c8cc91054a29ba40ac28f18911996a7d8a83051a2962225c44b0cca20527c6c29f0516315a7c5cf8d146a0a2c7c58a589f1b0a3c1508b9b1f17194c23c83e71a3533ce6798abd1469205632987990f2e0fac89a801b10293dee32f92029edf3dec7b74f81a47e197c920444b8ca6112a332c6530f321e5c27a8d83003602dc3324f7fa11234b48594f7b8cce198c8584f6fa132197c84b4e95834a118c74a4f578f563ce60d385709993004466442b397f20acc3c18f39044a3afc97d81af1e7f4ab4a0948eba25623ac8884f399eaa3ce47ab844d00fa3c8439d8f3f0cbe3f027aec33d176539be0ab80a496ff2dfc14b82af147135ee0218e6e97af04049d94b89941229240d38e5a96730a740378abe902b0184332d3ab257a0a02225cd8307c6006c05b8d7b27560d0c14042b39eaa2e240f78f5d04320acc5eb865f221e43042e280510b0616049568cbd0caa090c22590d1222a09ac0db881503a50ace7aa8b3917123d74033831d062e118417d912b0cca176c5688c0b02024ecc619427183a609c41594f5d9eaa160410f8f5b1ede197c7e0910f07e23d727b7c5811eaa087c7ad873a971301f45c48b389ebb10bc8824eeb85d607aa5c4cb890cbe3f045c78f2096ff289c14e8b7e971f01bc7754b899eaa160c2c0912b1f86085439d85db07fa11347ad83e307ce2e3c88391250caa13b4284801b016e16d4a24911f171203dc89784ab20993d567ae86631ea93d76895866722352ce659c83309eb7113477cc06307cd3ab638183289673))))) (q (q (q (ReplayFast.packedGroup 6 0x614283515b84b2459240ad15b102948ae0738b3ea3eb069c0808a54a34b1fb444a4877816204160828876a2cb4594125911aa3371a8c5d3516786ce3b6a64ecc9d28c93c8e1868f2290ef0f4c3698876a2b7092c12c9166a2ab040486a513d841207c47e950d58f4a4eca860c713039e1e6a77cd1a523360fbc8c74e219eb61b2410f4d6b9ad648741f991f897b72f6c7104e638d462fc2710d11903e244f25edc2091cc52f3e10a81fb040e4302066cd1b1df2087a000c0010c9203345e78a6314760a345284777834e1ce435187771c412f3e06680010c922f3c152828f187d053e073814e979f000432480cd29b928e6099854d0a4d074e3d593b8819b000451c8bdb03a6000486a86470f0618e43c88a6d141a299406681a701621dec52088a71146223443a9163088e29a41e89155075e4bec1ab817d035e1414283851509122f3a8aac1a71482229c46e87ab05f60c5c52f942307ee367a5edc0010c9229440e9c0011472074c14780010c922b5400081d3051e1924623800103a6191c3248bdb0ef6033686a831d01992f6e037828f0f5619946204a418f5615c20e9c00103a628e623086250ce1074e5608bf700de290405490d500021e0c0e981af25f6512c18b84b597b61dea0e9c647096a074c3bd44b5966216043c18791119a0c74a25870f14721a7435b817d0a1a2ff41128bf11866239429e86c9096a229a0e9c06f03a544369a6856a97bf4bfc2b54a55a6da15aa520c0010c922f6251cc6b311990a7e5ef910d14720a7c1458a54947329041498a38a21b2f7c5138a29051a28c25efd10d05420aac14a8bdea21b5364152828f172d440e08782f8a1ab000486a86491f15435600086491e313e2e7c582a1051629427c5ca2b051e2e4a55fca09052a2afa78cca3b17020a545ec400180022bc478c82a900022832790c10509d119a623786689e3300045604e959e324eaa745cf2105460aa45034ceda21a442265ecb5501ce3292619cb3101ce2fc260cc1010fca237408d82151b3d305e9d894229827019c10f4c0ba69e15ba603ce7b05230a441548a509677075c10e4a9d8f061e444c0c3190e11183e5a380e718dd112e5fb90fd17d10e961488b9280030e944c08001019b183c1124001874a2604000844b0b622fe47c988cd0742166c3298a89019a29ba4c0c44b074a00042d9858116fe01f43298479151247dc5c68f8b1a36004400d80b721aa260454e4b2b996e508c63946698bb619a2225c44b16fe194c03e83a5000216cc2c084791a3643544c083e704fa004400d8a9da89201fa545cc05175529de02c845888970e94307844a94b70fbc8454a4999da29346198c2116761ebc2b880ab28a923363c18791063a1c22412c3ed22091fa62378cbc8fb31f64154829d17c11f6652b82911491185608087a9284650ac33387e911c2367a225c3a50002089418e860305f60c5c10f81cb089633b42d986390c2a0a44154882514b62a7432981d908de1f646c18479119918565268c33181601bc0808c04889718e430a844b055229dc2378e8a889728f46038473034632f21d2c3a50896305c9158bf8874b112c1d28af090ef21dc2234665815645621d2cc13089630640008c17151616c43c887830e120c6c03386650ca631cc08082fb034a046c3f2884d16560e9465b8c9b08c64eca595c2fb034a214c474862f1a212a2e60b8c130896306400085b30b02440c3298b2b0d920a945458a9b08f22a2474a825721e735b488c4c1788963242609c44b17f1303e081916317c74b5408d46858a7a0da474f444b8d0a0a9c2258c0e8d0b112c5f18653000243cc3018c13170e18e434285df08ca305c0d387d8a25f11ec847c0e309c129f6084849a902f421484783ef214d112e60c8067000216c430187830f22205c15382a922062a0432987af14fa11a4897844b0e120c6c17d8a7517ae2842897c2a9054e2a04881865314fa18e450884691d17069c65e4c1ba1d60fbc87448cd9ada092c8ad83ef22a9205e60c8067000216c430188cd0ca61e0c31c87911512306c3d8881723ea3a2c384831b05f644bc5eb8efca45f35ac9024d6d9ada43fa60dc7830c721e4460b8ac50f5e11bc0d387d90bb6306c384831b05f62f5c5ff51638206458a915c29f175940fe0b8903ea3ef47dc10a82091f75489608082e098333064741522183420d7c9b751f7a232081c81651f58bb606b43ec51df8f664e0442951ad8f5643f28b1c3d3223f1b3427550fd834e50e2818c7af0ae115fe2bf86a8a04f087c0eb8f97864608927c6c177088d30660008c1914393b7699290268c2b176c30a4c198b66087c0ec86531b0610d468d4a1da20623345258a1d18312f8e88f8f8d1dba30641498be29e8b0ff41fb90fc9dc73eec87f83fd22313a2601d83c89cab4ecc0808c6c997b176c3ec4c1f8d9e0c1c37a47d98f5e1f642b84c098f664eca602c7af08de4eca5edd42317d11cd639a88b497131454244851287b317141ec48258b06160410f822504f6440c1218317295920863d5811b25361bc240fc10f05ed058e26681628c2b1ea430a47e78076071a330c04101d907fe77187fc836f37540b4c01d00ed054690983ef2455000688981ff2062160c2c0860f0002096412581510caa505c7f281b722ca11340b441b787fe45aa0a8c65308f2194c30791ac8003) (ReplayFast.packedGroup 6 0x4948868e4918890a8630482a305420bec1838783075e4bec0d7817d02d600047c98c3b0f222f1c17a898b19fe0e2a150c60905460a846238a510f564b5461d42a18f062404466816b0f060a840d792fb0ee70c5c7c542a182d600043c18791128625041509219062e4bec1d7817d0ee60e2a480c8df027e05ac00087830f223e2c18b92fb075e2f1c0be838b05ea0b146f39219004e029246fcf9302d50a8650f82a1164123365a28b7f035e0c5c97d46699f1605aa225c7ab089518261518c068897069c29d80e7237a4b1c0a4c8a502e21fb40a442a388960a8c3248cb688970a8c22545df81ce2e9a225c16b055229b2151c64902d6233422582a316360a9c58342a3919a1924578844b119a00040b582a3054e11bc55c8929124e4c9c2ef8af706464c8c36785db0f5618e43348e5b2352180c30481a10a2a2c247318aa68bbf176c3298aff0c9a19443c88b3b0bbe0bec7038b0088972334324816b08962c6c1548a16889719244668af10f56194c324847915122334000864d0ca205ac3c186390f220aa47458a710bb6283c91f86cf0a264b3c17d86691cb618240d0844a90f321e428348cd8ef6069c324865302d611e446f88cd1f21237e329864911be24045388a8918e6508c0378a6e920319240cc816a91bf194c3248479034e23360b586390fd2180c12c8f5484f709ec46f48898f161e0c3b2843d0ecd1dc62a48a3c889728649898a04888f24a418389be815b290436680ac83334424151888882d700040b5844b0ee24af4a6f86450c8e190c3c186390f22512c18e88cd03321c3c49f86af0a122474480897912d625d42238972927f0c743c183af06ae1e44387880d289606bc0be817b119a1434735896f127e25e2735c7910d5a1a341c58507263a39ac1f3493f923a24042cc8a49127d25d6231896a92e725d44b992189eb7171c7ad50a788c60f4c8538570949314ec07381a300de11c42b58a49114a05c48d250a7a8024e9a082c0b108c604126b5cd6b245d23a621d8d1a909b06ac2358570906710f433841218de2167c090414b81ce06941b4853f11d2213442787e50fde052a090c6cf02020e5c3d0819b10661f4445a942f05c204848604bb996620d6c5f5496d8f321e2c3cb879124322ee40de81bf12d933fe1629218947f0b141a78a3f06a125ee358878b0f0618a467f496da14e0be243ccb8f0a091dc63b88bf8889728ec225816b29b9112e225877a866f210419b444b97ee2b0451d92db257a1dc43c183af25f606645fc864702fa05ec000844b0c8a191c32183570f220bd415c816d12f61eac3c5863917de358c5f5887914821014451852910764bb45fa491f8f5625b2225c7ab1ac62fa448f844a92f70b144bd52db82d62b0478c82fb0f560c5c5f48a3b25ab04044a552cd82f60eca95ec16b1e3144361f382bca14f06141aa4e638f161e0c2aa8ce38d621d8a39cc1a70e7130ce0d386cf0f5214f49ab88a711ba176c37a4c059cc62ff2601c04301e530062f78636978f06ec0df82f2966717e4a0b4acb83364d5c45388a50fca1fb40a5c14b023120f66ff8363024a20f2564c5db0de52a8e3278ce28ee70b1417a477182d6301a223c10301560f4c3b9844709d621d43b893ca82d705ac95e4a498a76039c2b58a47a6d6045a46dc10f11b60af2521d0a90cbe429a51ec48f1b4525ee4b389650b31236e34c82f89093176c96645df83ae177c08786c905f205b415e416b82d63afa2efc1d7043d0f5e0eb831b04450f5628184ff021a0f9a171c3c5078213fa138d4e1276d05b60df83c50d3216620b5cbf70bbe29c43c1864d0ca2194c000863908de05aca25831d02fa06bc1d7897b06ae05b45638ac3123a282455180ab04e2041456442718f5e1e442838491270a2b2a0b6d44b03321ebc2378571114e228c446887502da09c45218a3d2736291a138cbc717e64e6c5f7416da89606643d7846f0ae2229c3f28783063a0ebc1ab81af02fa1e442828509186605b408b806f147505b60b8810118022ccc8868c0282d71e0c2ef86490ca2194c0b583e30a2605b45638ad11592176ca13416d8a2611bc538942502da4bec23c81af247e487c2ed83f7149105b63d782fb129628ea0b5c65100021ebc23785df14e21e0c1d081ef0c9a194c13486390f224b3c17d8c05158e2b4456185db0d9e367c72d88e111b605b40b581ab109220cc22382e307ae0f5413852cfa5f620340be897b0a0e14141e2851509161662602c1a70f5e11bc2b888a7106a29c417d8be902023014033821f039650bc3bd4a71862e4e3c0eb88de92f71b241f381d9043525b687e891f94e2508a48ec91d123e16624b5c96b12da16624bcc97912f616624b7c96f12e21662703c6cd0f5e396c37a816d11c2212470352cd8602367a963c1a701ce4db48de515ba58e46a228dc71d0256146a676d10f07e244125c7c48b0a292e3623380ab0209177e324915b171e01f43298a8908f240b45c685df17f12e363248ced17194b2e1039122a58b30cc56052bd8c922fe237bd2830a091bce37b87710de5240648088ff0b31456e7458ace9bc33784108943ca133456c84c529f8d9223aa94ec28f14c51d163518744a53302f40cb52758a96149a368c6d10ad5443623181a10a76443253ec50514fa13fa934c0910485490691f91fd07de487a919c52922cb)) (q (ReplayFast.packedGroup 6 0x1eac2b888a90fae26140338224930b06ac062811b015602a4629830d15b524fe2978b5c923b1dec06086470e360bec0d587ab0ae222a43eb811b00ce087c191864501624e643168e21123a2ce208dc1ab018a046c05580a915b51f360d685708e37338c19180c10c8e191405886390f9a373c3648021003e042c31682a30f861c6a3e6c21f0646030432380b1127e4e64316842f123a3b72375ca5d150d03060608ce282371eac2b89421115205dc9e340c195b230cc17d831718b606ac3c180b11b9a1dec3d5878b0f9a030c0608475023519a61be8a54823715746248c730dd62d541cb8101023a046c3348ca50fc232c43e88545082250c23e6c7cd182e31ca3e6c1ab1482229c46e883511461eac2ae829d1312261459f8c3b072a040430a90fd244a367c77f80bf00d201ac6c080c90fa21f344084c3381622b643bd8a0d062e0bec3c18dcd0f561e2c5108a5f14de04049638c3314ce336c5394c51982e297a627cc4f0562314260bc7ab182e43f267fc7990f2e25e49b181ec99c7089410e8ce1807a03b266ec4612731295631a93148293069c2b5814914a9336e1be86350aa24c52661d4530add316e56a829d15e102b63d580ac943f0a6c50f4a6581be126a38dc77b14da298c5288a6514d21eac38d4adf8ef6298c1868a0c95b32b7c56c4c4f989e330a5a0c6090a0d29e614e8b4094eb338414e8c5a87b301441ec4a5394ea294c53c4c4f853a313a66cc1a300de311c70f80a9279132763d68f1c98cb29cc1b48a2098c7311c14e8cb698a30a646284a538536294a56ccad914a12c161ee806495bf51bc158829d187d2b66537829b14c52a863d5806f08e2252c0bb915895371e2c3c192f094bb297414d8aa094232a6c50882b115bd2a6e64e8a9a942b319414c8cdc9423336c14c8c629417285456c8a110536282a56fc29d18a928565828a1505322b7a663c299188d327652b829b1501311613383b3011a05ec4b64c418e860dba603c5510d81113622686471282144c59c4b6188e2119c64c4b4588c6299259cc671164310bc76e4b1b8cce380a226c44d0a262c244b54b0d94de11c465b4b09a6e6087a583c78b0f06338a226c42f08f211342898edc96031e2c3c892328da304943684aff888e0c0449149d9a33a4afc8d449c993b20bfc4e44af786460872553c53d19391ec63d883a690cf0bd410c82f88803219c2004821834e208251fc7ad074d28f65af8cc706c6337a50cd1d50cbe474a50bca170cce197c8174a17a05a198c8204a0f8d1e0b324dfc773192125b63c5825f06a225b24bdd1ab0cbe46a24bcc05f089525ae4b5897907fe0fcc80f4979a0720fd491449759f02199c331925e92e706b40d081a7154d25be8f091b507fa40124b6c5f9048d25ae815923f07ee487a4a1d02b23fa0ff491f49418b8e0f8a466c581119924fe0318d8290f31e442838879078a2a8a494cb610a62336237bc2e30ded249e4cf877b061a248248ec1bb0a260bac15e83c505452406581819b16bd17ae58585eb16190a8e28a85130f2221e41518507097216dc90c48e98f161e0c2a3876891bf068488b48cd8b06195240ec6b916d1206e59f836918991dce5aa835b1901112e3cc878b0f2e1e0c2254771a45a0fc490b471b835a429a045c08b0112065a38cc43511d1182602e83e68bd71b341e98f8d09d515fe2f5824b04b245ac8af83f71fc9112e99d81ec8567136c271868d0d790a8ea1b8512854300ac014939324310a2e6fb90ef049a432a0e7c5450a4102c6058816b039e0a3c50642778a7a511c42087ef2441073e1518ad501630a8c0b580b1039e09dc1528c3e84ef073c1518a50839f02c40b5828d253902c6058877a824314ec52a40b182d60a841478a6d0afe191c09093130e6605ac150828f054618e42ae81a70f5609dc058837514420acc22581ce81634c4c0b5828f14421e0c1d782fb04ee1eac0d3855d0c8e1ccc0b5828f0c72112c05881cf920a24245328a6114be08a40928101039d02c63c183b302f6191c32183970f160d4c99a8a6514be090c04a92e701620404294866914d509de323931302d60a3c14580010f0618e43c886090ee64bec1d7817d06ae0bd417b8a651442298415c81cb016208a4092827710360cd2304c6430f161e0c1ba83af147e0c5c47e896c8aff182415188de839f1b3c1cb80b11c16207447088b904ee367c37887190e36073c2cf857e82430a84090816b051e29b2090c2a30c120a8409088df0c86191c322816b051e00043c587830c72233459c82fb1f160c5c53987ab034e157414783971442298452f8a65120e242c38b86cf0202413405885991172299c0bc8771025629aa466c28f0f0649ec510412182420a82334c531024e4a4a090c13f02d60a3c30482a300021e0c3c88f9302420bec15983af178e3e2c485838b0cd24862090c6470f56069c2ae816b051e000431c8a731f16241c4858a65120a242429e921901624d5c33c88a71146237441d944714c219a452f86cf0242367a334c7830f220c5c16292fb02fa0bd2150c2a3188e0a8498982a3167e0a8430482a30cd223341838c3a919b2334322864305460a84000844b130e262c621897b0b3123361518609189119a662486450c8e190c3d580010f061e44334831711824bec1d7817d06ea0bd40b68a51188230f423580ab0726) (ReplayFast.packedGroup 6 0x127c25c8f251eca179c2038829216942de85a84a508723e2203cc803038a07bc03c50b58abe15840658480a12f217c44c4cef9f2a33bc84f8edf008e42dc9434cef99de3c9484f8edf0ac6157c2d98df31f36179c203885f117a335a677d0b9216a42fc2088f770ac615747cd8f950cba33bc23085150f76425c1f9866d1ab6333c78150bfa16a3e6c2af855d08c23e5432e86711a0d42e684f8edf216f13447bb50b5a13e108476f50a7a12e356a84fc3f91f29425e1ff8f94a11b1a1c15f4bfb8f720eba116c5af045913ae8188bfb09d5421e3d7856ea0d306b48ef50638d5a1acc5515041873a1b6c3ce502f8c364e72816c6491bed3f960318fe49fbb1b643844fb9a4d607b27a2d15322ae0fdc7ee4ced9f723d14676501f945601bc55a4fe58b9e0f9a7dccfc11f6e0fbc7dc4fd980e601c45064fd58dc214127e8c34528193e36324927f1f1a0a0a7e7c69305953f264de869513453e461a2838a8d2b1a8c3bd46918d2a1a443ce4f8d8166091215ad12d05693e0634586890f393cf610c807c9d0303bc078935a9cff3a0473f81969e3b1b5c36a85989df3192431594668c2f1eec30b86d50d5a1c22773c6d90a121c1a75fc103223d2ef60d1940e97371ed43b14b9789f601841f443d58b0216141ea8a7d093600741f34a35972e2e6c51a829917793a2e1f189411cd7172c3ce4b97972e0ac414d8a28972f2e5c14e8a309cc74dcc14386531281334ea34802d26b6015c143428983760a2216ec4e305ba136a668ccd1212d305690b84a524152a4675f8bf8950b162c3604a7f8b623b9c31b4a4587860efc2c985870c6e10fa153c2a7150a0ac41528c26854f29fc54882a714892a1660a8a8519a5396e2c586089c9316042c48636971b18f45c64db397d636cc5fe4e218f161dfc3374e1f8aa21daa705c72314d5381e3c5877f0ce5380e024800e9bef1eec33a4cdf8b5e12a4065948c99af179c12c8e1a99a342041f7908c947b0f0466849d593aa28f25afcb5f19be14dc66b4de79a0e344429b8b7499e72f5429b8b2892e73be44b9919507da467a39bc5f90e6d2d6e2d78b5a8983058426049858346261266ec3072449236e37288da903f1b9440f479b8b9e4332249c10909250de61bc9414837306e43cd4cd980b233ca66ac5070a2533462e38598948f069c523434981260d2406d813c999f01646c14cc787da0fe48e14c69a8fe1aaa628c5c708a21b2242bc89b10ad313e6288c4f041e07d48a14c678b92079a39bc5c90e6d318e81c8fcf03ee3ef2090c1a101ce0482619cc33228a44ac0fa9040986730cc7e181f71fa930ce1078c32978b468c7f983ff235116ee2dd846508de2f1262dc3fd07e248c2628cfd11f7e07dc81e4c4fa24e080c85f4bcf979e44f48644c33a186080c8954c17a0b641a42539062961710e43b141f3961608340f98fd296172c2c7fb4c0da16e080c8724b5d841e07d489b4b5b8b4e16848954b398b4616a42d7921a963317240f44b0b83ee3f1a57fcaff096612a48d34affa33212ac8c844c1808613049b44afb9fc607dc7e249d79192265633d86a89327264c8048fb503ee3f224c9c99321ee080c85c499383ea083c89c495792ae26544eb82971325265615682931329255e4b0894f0536255a56ec2bd0a252b6e56d8203041e42d256dd0d103ea44c2555caab20123fec1fc900095572aac1ff83fd23612aae60691b894cb1a645324a878b52071a50acfd904a63eca480ca15120109c61388ac494eb06843684a5d84e23cf456849739df20fe41f9918a920325cc48049398f22171c1ea8940888f111c49c4a55a13e129c843444795fe0c342234a538822116250ac973034a067c55549d593aa0d741b48b5a93ab333c1ad8b7893a71454246851293932394960812e9273272449c48cb8b6201322dec7ab119616f238dc71b056229d24bcc5470ec50cd615c8334923b0a644cf44f189e2044243ad2ad043d075695b82bc80a301440ea47d58532319a3e9c53f271117ae3d092d0889b14f4949444b989e294a060c0b101460302151ccc7191d0306226844b123a191c06080b10f061e445098add16162aac0ce80a90ac60a8c18b83af044a0d5c132837106fa019c3388afb163211840928717018a4ebc3e942a3818211345098add01522aac0ce8933126a2c5c48e86470c8a02c431c8791013602849cc862d08c225e40338dcf0d92031402a82a30faa1f4c37b888d10ea17aa4bcc44d0162030448e862d273210bc4998935123a191c322821f1c4225e41518edc889b02c4225891d27321184060844d1b9e015c10e82fb062e274a226c0b10896247431693990142026c32386450f22089422683171c42087c0dd927712f229524e9ca6d19b231c2225c91d0c8e030405886390f22112c04d80a1273218b42308a1514ba275458189d319a231540d180ab00de03143ea87d3111a21d48b193a719aa0f449418a5494bb0304663844a94ab0a8c37b4a239b9e087a4c4cc6314d926160d2819b1445247622580c118c51c6e53a829918d1112e0608a6c8237468c92186ed247d030605880c119ba338c38d831705f624740d580b10182191c3bd87ab0ae222a43eb811b00ce087c0dd844b24ee25e4031862d05462ce248ec0b101823374671871b062e1dec6288a0c8e3702c406086470e36337448e81ab0ef6))) (q (q (ReplayFast.packedGroup 6 0x1a3c34684ff0a0611440c28f111e9a397c0678487110221b401784091c6602044b6941688271e44325849f001a29f464b85b5250e005c51e418f893e00342ad8461251611740c783db192e0f0c2da9287002e104a043c3c30b62021a171c46105c614020c7cf810d1a1a240c7850285c733ec006846118be1a343c882e30c96193c53d859899f70034666c5b5192f3b1c1fc8f6c98bf1e4427f850308a21cea53dc6470aba33ea512c58b0b1e0f6c44f48d1826e00b244fcaa308ae117420a818d1faa166241ecec707f6352a39dc185031a325c294450188224a2a229c18708a614a227fc50109fe06343c8845c80f30c1c39d400d801a01e47b6441388261662006c55f0aba0034657454388ae11643c881cf831a141a006ca950a8600342b0855d107a227c1e28a25039e34144ff88d0839f2a542a18461039e152c61541cf913e073c24f94a2944b15842ae84612516115c0c384ed11b2341244fc83d152a150c006855d08c2289443783c114f64a2c44f818713fe1c8c2944a7b8a86118454a883d1602157453d84730a962a7a53dc543152a191c41e8461160215742a58d10944b118458085610aba152c682483d8ac2157465485431a0611840068a950aba21bc1e0883d135a227a41ec00d039e2a54230854318be14ac681848f10de0f04279878b097e20f42398a24907b191c3c5816f0aba27ec6668b75154620f458a4a258f1605bc2ae8917144a29ec5518a13107b1a6c073883c9a0711840068543152a15741e28ccb09da124422b8647154633ee48b847313f5332e2b0855d1951317e2b0855d160230ac2768ca89857115c22c878b27592c0629085230f164f5254ac5630aba3262247c13b2745073e2af855d195e158c2ae8c9908c200342a1848f0aba073c9458457030e0f04276889f0a462a3e2a289ec839f150c247878b151e12240e74a8f8c8e15744f9ccfb08e62a3a468c4911545123e2b0855d19ea15842ae84610a86158c674845b18be157c6808079001a123c9458457016a02e454a83e908e61624681854527164fac66582470cda38f431682291855123e2b0855d13e6158c674855f1a0227d43c58aa3091e073a41ec2b91079227e22b928b09da0f6c0c387270a5121be58084568e4f1c9c39585988ff3191c94547cf8b5a128c3a089948c173bec1f68ed28baf157c2ae8cae8a8715742a1855f195d150e2b1855d08223262207c017005203d21dec7b70ce501e603c886f07f20ffc3e7407988721fe42eb83bd00f2167c207854309723d4c7ca8de28a87175c207800d079e150a207c3ff001a01e4305849f09620f3c207460b80f2167c1de865d0e7a369c44e889f11862354305857d0d51226e02093da8baf21bc3fc8079077a0fe432e859f1d9a346439e8ec110e23ad41ff85d71a6d21be43787f900f20ef41fc800d07e60ffc7578ef51a7a346485b83ce90df1fe41fc800d07e60ffc7578d3d09920f3a3fcc3f91d8e1fe421c8f6a8ff301e41de83f91d8e19742cf873d10e2108c78843bd877a0fe41f983ff1d5e1f3e40c8d368e2b0fcc75745ed87fe34da2ebc55f0ac21574276882f082234022dfc4ad1ed50ef621d83bc8a870ffc6a7440fa90234821e6c86f113a150a1dec3bd1ee6003403c8045079a21bc3e58f031ebe12e494343cd88723e0c2118f1f008a0ef47b980790b3e00342b1855f080e15f494384d1097236847af8715110e21f440388d10b7e37ba1e5c045250d0ef6006849f079e0ffc6ac40878be61662017c5630abe021c2f6840e801b01e42c0802f0b6600347c783f307fe3c046ac8f7329523d7c2d98def1f1e166c1e583bd08723e0a1dec67b0abe15742518f03110e220443e8807113623442a185bf027e03dc6d0400d801a37a42c285830b360f2c1e684231e36179c677886f10be1f2c44e88bd1eca3a8c1de8f5908723df439e8da7251e12c412482531b3638f498d938b17650ef62af85610cf6346478184871efa12ac06394d71b3500362cd83f307fe19742118d41079a34641e5800d08723c52006c67b077a157c2b085e719de21c4439886f0f9e1cfc40387cb1e06121c255800d000a031c3fc85d7150e378c6df94d71ac1350632e85830b3616046eb8e371a8221c439e84391e1935066a08f1129523b92438c5e719de21c43054f0d9a9e3bd484f94a69c6f19742308f0d1dda179c67790a710be116c45e8e0d0c160924129873d0872505c71b509799de425c6d350b789723bb26ebcd271b923774a548dd6a14f0f8c3648d4b09da352284fcf5309da3daa7cac49f0cf63c0c443887d100e234468c85bf1ed613446ca45bf806e16fa7bbc7bb0db21c1a7b2c25d117500be01780789b4f157c2ae8da69e07157c2b0867b08fd00be2cd85810abe158478183fb07f20fb46aa8f6d1df60164a5384ed1eb2129c33d847f0f96216403b802f07913c0e2c0855f0ac23b4c1f983ff1d5e34dc7638059294e13b4760867b00fa01dc0f7802f007e35dc6e184ab08fe52dc46745bf8b7e233a68cc55f0ac219ec2518f031a3211fa781c55f0aba1cf42518540811f023c0164da78e7a1502677c5630abe179c2034829841a387203cc079213e3b7a03cd0a719de369c020843b1f363ddc41485810b363e546f983f3006e3c0c02c94a709da3d9485b87cb04b201e2414c43b1f36158c2af92870846) (ReplayFast.packedGroup 6 0x2140a385e4810b03ec1ab878f07361e1c1cc8b49169625241ac87690c6a021207dc51f0c2610e40238d8d06ae0e6c0c0818907323da40b381472925011e6ed851f0c26179428f8613008e135c2da878f031214ac26280fb0e8610ec7b844c58a3e184c1ab878f0f0e10ec3b440fb8a561b0c6538cbb0d1a14b42928cb4808f0e6c28f8613008e0d5c3c7878707323dd43e78f4b01ae131407d88d71ed21d9c3a08c85192a0d640518bfc91af147c30987cf1e96131449947cf9eea0e6c1ce80090f1e1e1c1cf83990f9e25247b447cf8b5a0d5c29587410f9e1d9c64a8c77189a235c64281cd100e0d640e149958a3e10ec30949498a3e10e430945e588723da228fc5e51cba147c7b8800907360e7c4ca8dfd1c62252456b8e9c92930e6c1cc826528ed17961e3854e8a3f0e6c1ce85e51eea147c70b8e5c8a3f376c28f88130ffa273c71885a70076094c0e4451f9bb6273c71885a7078e00ec12980830392200c423851f027e057c0b08e9d1ed20cb4620451f939e38c412985a70076072440092b9078e020c2f28f751a2a094c39989491d3a0cb43a182bb260a3da47a58f0f0a3e37e24e7c9cf0076376a4e7c6811d3a0e7c1cd94bf1e1e179c00494831bb60924a558f6903e238a433184331e5926561e3808292930e6c1cc83868bcb179424f84b31b1a12b47b484a71e9624ce06b94968bcb1794718948304920db46ed45e58bca376a46cc37d076523462b393e2810306bc040489f821e1b9495882f903ae0ca2069c0d301f122061ca81010fed21de00481fb1a4921be32384770ce920f63df83ae8ff71c9498a47c386fa2fea3bccfe50f851dd62c0858b0d85063e3de818e8eab0c6436d870e8e772bfc60b472ba3362ec238ac0cf2119182e8dc91b107e646ba138c60b04e11b762d785a323290a260de82888cf34a8c93e464b8f760c6c38746138c261fec3258ed70f321e1c1cf8ed10cde197c6244613801219e46e081f10d023a3c124864b1dae16a40e1880125720e7c1cd94bf1d66179c71486130cc61d0c75c84331d9519e6a41864b1dae38943fd824f0cf1192e1cf864b0dba36ac71287fb049a2f6236ec6dd04c61fea36ec64b0dba098c71246dd87360e7c2a78e4b065a30f2325ce8f04ca192c7474679873e2f62325c39b073251dc041460b874229722f6d0a9242612a492845d7834a06a450945018c8221da26ac4e10a190ede6f283b71d9e175c00784d5076e3b3c2f68ef71ae2354436e88012572108c78b8e0d0a0117b600783b71d9e0fcc2ebc42f1e6d0ede1db855b1aa10ede00783ef076d156e1fe800e89ab13541258e388a0310ec7c244d58f2e06542b3856909aa37f4143843b086a4d747678f3707da3bda27fc5ad1afe265226ac2591f0912fe3cb8785090b19bc216867488ab1ad45ab4453819612ac33d848488a3114482c84a720ad114625984a922ed07fe0ff81c4882b1efc33744138f3602ec7f244098a7a06849fd43dd80de045a1d8c17d25f50b8e35b86af0b3105d61cf86510f3905be90c8674827304e4468408f807a023a006c00d152902061bd93de801b05d467d84610102175c0b7800d27a61d542a286c282eb175c040800d08c21bfc9e98755206905be2eb800d0d1a02043c1877f08c2104422b845325150206006855d08c202040ba82e302de1a2c34686890762150c2eb873b08a6140c94584cb0c8e27ca1d8c55f0aba1044657416f81020034171816f09961574651416f99f611840ba83b107ba0b8c040855b0aba2a3c0b743dd878a0f0c1e0886e82df2a8c512889f0e4e166420a928b032605bc3ce43b185c60204006855f0aba33dc26a84cb192d0b8e2eb8175010200342ae846108222c0461583c50d1a12241ed84ed13da0b8c9f4872b0e4e13fc2d8843e85c7003432584ff192d05d60ba80810aba158467a855f0aba158468084110abe15742b08d01001a118458084bb0986325a0c7c319162505d62b0855d010233d42af85451a0104de09d872f06a102066658081032604dc0ba800d0abe156c2ae846113f227dc54b8d090db211cc68386471f021e7433685b10be216641ed84090842115a0bac55f0aba04dc0408a97093e003423084731a0e191c0ba85b10cd905d60c9855b001a157c2ae8a9708e6341c3238f810dd24e0c35d416f8f1213e42294137826e02040c388d90326156c0068f81093e05bc35d8515199905be09b84610822115c1ed83c10102061c46c81930ab600347c080b902fe127c2ae86d925d21e7439584ff02de373c41e416f893e0f6c1e084ff082213b43818b010a9a373c0b78aab25f60e1a0b7c3570762275209bc081031a127c00687910c9e192c22a8507078a1a3427f84088103175c23085010bae1e2c040849f0cf213b42288529026e04e42478461160212fc32986470c960f741e08413001a1a743bc817502de1dd42ae854b0c1600b42f6947909fe011c0c782e307fe2c5465e8d208c1727fc49989490c16273a2f6c3c1005a028401e8001147a063c1fc85ec8cf31184529460b8a7e0d8c9df87d289ff16d494380170b31104e32783db08b9102630583f90e29063e006868d0d1e19e40c742e3801a1a3434786790cce063e2af85611e36399c7ac80cf090e22044368cef005e3e3c6fe8e3c810300342b1855f0ac21184171818f0f22192c32984130cf2)) (q (ReplayFast.packedGroup 6 0x2682368c357033615ac45287ed07860f14368848f116e26a2368c99b06ae066c36841cf839e117a2b7c4770a8b0f041e18dbe829314341c78506819b267c066890b029215142b7894713721fd415789528feb242c4dc81af0a564c4ca2589bd0ef61b3c3fa82a912cd1fd63d18e13134218f42b19371133626c4a3588a326191fae1b989e88c5729046e687bd064915be3df86491b3a4d822a2c149133e03342a289208a9706bca2545459216384c1e083c5128e26844cb82bd14e226944a985450ef605940c7454580da068c1878c0e8293267c066890b0292152c9b889210a8a265c2ca802b059e384c1e083c5057a29c46a8856f00da254a2b7c19d1342266c4d289530ef6158c0558393024a040c18793bc8a8b24842a593711216384c4de899b02020e540ce812506c626842b180ab11021f4445787eb0fa6268c2a289b1106226a22a5c13f04ff009c00c80a4829304fc0138019014a267c3dc81490c564d820a4c99f0f720df41d9817d0f860bec9b880cd121606742958e130b2a161c2c9858d07820f142a585510fea15744f3827f01560524498893715d22494450871d0f5e18f498683930add05260a489eb13e227344e181270f5e0e4c949414981ce05223fac19d13c6274449a89ef0ac602ac1c9812512561fd45d7492b87820f140808103138a0af44fa456f925a228c28386c7116909fe1e083c51396278c4ef892b13b6228407389dd23ea0af44e040cd819a242a0e9c021077e00641e0847900ee346a066c99f0ade4c4c7098dab13fa06bca25898304fe0efc1e285950b0e1af427080e303a600841df858d003211e403b80cc83a706bca2582fb0c921efc9f0835726c2180c33a8461148a280450181d3127529164d881ab1c5626a24fec9831b560e7c2ca8021004e164c2c689fd0c921efc040927b048a1cc47c6828503d60bb49b349fd8146384c23c8a44930709fc0d783ad0b2a161c1df83c512e21af47144971835e50fa415c1af06fe4cca13fc971014636ac0d785950042009c2c9858d262620ac32487bf24f64bec12287311f1a3bac14281eb030e065413f482b8146161c2c993130c6e384c1df83c3105525c605181af2626512c4fe8fc90b2a161c98981af28961aec6d5802b003203e44b889778f7e4d824b8c3bf078a25c483e8e37130614cc4bb4e37855226e24b8c971055227c24fed3130b0e164c21a86370c924e824aec5151db920ae23c843e8f3f2574298895e8adf267c0138019014a251c2b78e130f3e0efc1e0934308f2346a3cfc7bf1a0115be9b889b11336384c4fe8e330ade14c44de8511135115be092855d14e20674709882b06ae1e7c2b788af132e268449080ab11011e7e3cf87ab075e0c743bd482b824a06749c3882b0fda22942b787ab0ef626e477c89bc93fb0efc1e18461087e18b44f389fd08da278a4f3c46b08ea279a13fc2ed04fd14461e183c50a2138ce9cb88e49c631ee41ba92cd266938a60af84e09c4b476c8f284a12371385e1b194649c27194c1e083c30176117a6fcc021003201da0c2c18502fa059a481cdf905560a4c4814df991fa0a644a74de58ed21e2c3374ddba4aa12a48564dd787820f0c323845e9b83493c90784a724b936fe32384569b5704cc9fa4d8d87ee47ca4e1c3c1078a040408189c29aff02ec3b649e9a4de4d7a4e1c9c3057a27a207ecd1f256e036c07e4d6586320eba6a8c3190db60bd40be83b49a8316042c59378906f069c2f5883719b9349693e93f2982330445194d1986d2524a68ace132925340e23b8fe49a0318b49b04cfb8e46115424d4cf58aa21382618d3f31b060a1a1a3d00f068e4c5a5e9cc3117a510063d785db0801333684d84a9247517862f0840099971ed4384870f0d6a143264bc5cb0db2529a62fc0592671315e3238cce988316c43834c3194660a745cc4c2b8bde17c43ce4c1782020c1ca154c11854a2eea5f1c08b25312ace5d18a2b05322e4a503cab3053a281a513ca2707652ce65f68a3b05562e0250ccb39192228645374b5b974e0abc5334b399672298c1578ba296730ab41588a2a962b18cc310859895af2b5c4fc842509b52c0665e8af095ff1dfc34d4ad7884a138a54bca4b152b30446184a8f8b065342541cfd107561e7253ec0df254529ee6398af105fe324251ec109147929763c887830e1d296659c8b5b220e16748824a538d5a1acc2cc4a4186f64caa331c6630cce3dea331d2010cc6486a3aac7bd0ea928661558bac8dcb49b450c426b8db21b94192422f8b961b641f5400b849e09ac2f48d65001608ba51ec6d90a052896143927f1427000460040918bea0242477c8ef144a284a513c17f050d289614a82931505284e52c82ab18ad27fe33e82c093f31a3404349f78c9203024f9c08d04cd27b63c087910ce902466ab824101220a1a4eac213040a448a4e7d2b7256126560818be31d7d25260d085310add24ce2fa82631765235e0d58a408fe318a43e7c7b726c11a060b5866e8cf319e45138073141119e6038806f1561179637291028a3f19e49ae44c588923f920eac1d7050d053609283630299060629b87f0828f075495840fb8b06164436140858562299a023d3190d79001e4ca8f711bb6011c74e86811c62147c3098009085e3cb412985a903e209ac3318006808f147c309818103120d5c0238d8d293a) (q (ReplayFast.packedGroup 6 0x246423589e48b2f06ec5ed446d93f60abc48b4469930e06042368469122d11b64c3818108ea11b44f0446988d22442144c6a323ad060605d8653051104ee0de82670c06060207fc13b01fd164e00b801f00ed163618e807c8ad713b49b9435186a20d342fe94168a8b080c10790bc8a231be437f879c889b4acc956805500a64a821e9c7910f061c1a1e0c62d0ce50efe29a853f0a76342a0e6c363192903fe0df81bd0e5e0d52066c53d0e8d01ce4778a34804f009c7fd83f72371009e1f883ef2011008600c86af0d6e393a00cc021019a0064485829d1315008600c82b11215006600c83bf078201cc0338ced00420f4c230802712ce26c412b8eda80e700841e98461124207340138997020230244d8402180e6073407f80210b1a03344cf81ed07890f4e07f80731372006401383bf078225cc18e899f205a37dc0b5828d13150ec618e87c2803326e403980ff00320c741d8899f13160a64485401981fe1eec6808073039a00842c6801903da01dc11143c5863a08721d8c27f01fd01ee3dd936080e7008400c807b039a01cc010858d03d62f3a039c073039a25844aa88fd07621184233854512b10ec6013891b02022ef40d187e5114e257c01390d5181215ac4b1899f0a564c4c288879f127904163208104839b03fc1d8831b039a01ce03985971235073607f83b1063600641df802100f60f046768319133e0f1415e8953134a0734104901d13410736709890280e701cc0e643b1889a0ec44b08937004e00841df8019078201ec039856f1fd50ec622683b101fe0f041e282bd0b26123c9ac8e1307a5165e03888f88b2706346eb83c1078a0af41e9d343004e0f041e9891b11fa24b42c943d3804e0f04155891511f20f4c489459584be3f421e9c07307a5164e0378fec87a70f4c7f64587a31646541fb8fea8adf3fb41f78ff68a870fc41fe919e876303fc4cf87bd019a11349ac83b1091d137e50a8ff8889b37e411243d78c5a099a1e1c45f08f1009e013892084ff1eec680402b8f761c22013c021003201dc01383c326b200ac5e788fd129e0a3c4a641cd80de23f2015c3d7022a009c1e1935905f603fc01583bf00320f0413f899f0f7a4bec520817d01e6123c0e6905120a60fbc82a43d78786009c010801900ee0f5c4ab935905f603fc1df83c10f7a4bec0be848f039a3f347e583ef1fa50f5e01383c326b2008400c807705f603fc3dd827f133e4bec0be848f039a3ebc102895284ff009c13f43c3804e033413fc30912a5009e1e182fb004e033417f80cd01fe0f5c07f85950056075c13f40279316009c1e180ff0b2a00ac167890b1aa22472168c3fd22b909fe16782f2804f242c4c583c30a86267c4cb8101004216340f6802b0b2a0b4400c807700de03fc3de80270b26091c26f82fb0ade09fc589837b133608a44b3427f81520bec13f899b128e1f0c09289b1137a1e94226456f9fae0b547e2454385fe243414c898c87af0f5c4e387bb26c2243431682a512d10f5e158890c87870f0c17f899712160f0c1848543004200644a9807707ae03fa2a1c3c30532262a1e1c2fb01fe267c3de83c3075d123e36d82f687870f141e1848f133e0bec2a180ff0f7a15bc1b88947137a26a44b385370da238dc485456f86e62c4a2aac7bd06e20eba2a1c99f06ea2fea07fc0ff0042006428a855484a31b3c12844478d9e0c043784251860e1ce20e6c98b132e07344a940798f52176c03c41d389ee1b9a0e7d01520420fbc81e40ff8ef626c43fa8251039e248407f84611eae229c46e83c1078a0af43d583bf03a6040418385bd01c61b3c378869d19e9074e037890c81ff26c41e083c504a20af407f81cf12421184a11856f121a11843d586651381073e07f89830fe903fe1e083c504a20f0c07f854303a503fe1e083c504a20af44d887ab0fea00ac1df801908c2277407f899f0f7211e422385870b2e229c46e86f30d3a13840e7876706fe03ca0e7c3c107860f143c4878b039d165e7ab88d711f1161e3dc82fb25f5111e2cb858707820f0c0be817f10f2117a07fc9dd08c20f041e28251057a26c41d0844707820f1415e87ab077e1f3445388dd0de61a7427080e301fe248c424893681ff06b41e083c5057a1eac77f80ff0202141c4e886c719391bce37886f30d9e27422dec1a71dfd094612889a48adb4dac2b6455580ee24aa26fc393072e263a128c555003200ac07984e50a260efc1e284df04a2136a2aac7f5124220ac2aa84611362242c23a8983137115563fa85551362040c1df83c50f56069c2de8eff0d3a423a415c2fb1056249a4eec5510fe9260e1df83c30c52154421f47f5937a1dec4c183c1078a24843fa830715ba265a3fac9210ef626c428987a107820f1415e89970202252c48546d19362251c3fa86d093b70c3c3bd49d786c64d424e8c5db138d23663dc88d8939b115c54449cb8f7a4d7a128c5950b0e301c35e40af807616bc12880ae8fcf16bc3f342f38db60bca4e2c80900a1230e4eb88c2938747041f791e0934749041f683f92451121e2b0855f090d09ce3748272930737e4495495b8b5e350a49dcd191a2924d601985a91a760712498c7bd075d24b64ad83d312b124ae1e083bf1db9192e36d864a8b8b16bc0e240518b8a0142492d353242a42ac254925291431c24418c7890ec91fd6230854508c6) (ReplayFast.packedGroup 6 0x126024840d1bbd012600784bf028601242678463085e3cc2231c3ff07e6118a206c40d097d012625f804903ee159c45d87030a2522ee2d18143093e354c764446388c63532442c52f164d21ee5fa8bf70a5e2ff23f9c5670aca39b44428f608f1b1aa42be88ba8a1f1e5c3c28569085e10ec6e9866d151112fe28784be8d4b07dc6a94535900e1f9a287c7970f0a524225fc1950f2e0a1c28784bf001e14d42b484788a6b15a45448d22897f003c295878d0f0a159425f842f08761d8c4b68dd31e86096432f873d1872344468680a30a622dea287c00f0b3e37d42878ee1097e15a42178a891e91143e1048143093e3a2401d885d100e21ec2e28e4704b237f47ce44658b4200e41e442dfa55600e416f44639ae23bca1c0ce7f1a9a04546c841d183a21f9a0a1c98308c6050c2da8381094a1fca0a1c1430703118c4c8838108ca3b0c25780f71b15119623189910b6a1194a408d8a88cb118c4c886a50a1d118e3c2878d0a561194231876288cb0e04232897f16d511962b283bf08ca14b42998b7888cb15941df8b730a722db2231c3810aca260c471846512e614d423183bf0a7618a468344638aca118c5b645358a5a14cc29a8b790c522dd24b9c9730a6a15942b48b630a7633aa232c98311c615942b489870a6a14ec2328cea930f260c471838108ca25ce2b2856916ca14b45b148e3931a261c471898b096225ca4c5cda91e9212bc4c5498d894612847a4898b885a3b824c3cf671e5612b42168ec293070e042b28ca3194214c45a643818aca260c1c0853908cf14cc65743818702119c4c3898b19760dfc647498b854a29b24c3c9830aca14b45358381054a14b42338565196a0dfc646498392fe0e04233898319120dfc6534983854a299a4bfcca30aca25e62978ca092e736446d484a3095a362c55b8d78870325fc233897307022fda4b9c97312f214cc4bf8cba92f325e44bfc97308ce159429c852d196a0e045fa49738aca32844b98ca708ce0e045f849738a5e328a459cc290a5e308a23ec5390a5a30ba233c97308ce11f429c852d0aca32d223ec97308ce11f42978ca688fb1594650446792e6119c23e89790a66328a233c46712e614ac0c1818b02ce238c0518e9b1e5625e420f84351b6e1d0c61a825d1bb1119e4b988b312f2119c65149798aca32ba233c5690a6633c42338a9e88fb159c2b28d051a1611f467e48b38ad222cc296852f19ca11ac54948b38aca15a44bc846b116525e65468539153125ce29581830316059c47180a30f1a1e142b48769086a10a4314843b1512159474b8f0b1d7a3cac6e985190942095c611496d8ad22a224b4cf130a323d3a4b3c1030b79167e2cf85a31be91b5e36b86d50f222484a3349658aa21ad457c49638f4a252a4b0c6d31e41257e30c86250b31256614c82ab1731164e12f815d00fd01d606584a90905007e5a98537195d005e2c981ef003e06ec00b8075179d255e39190ce8e171b6438548938a6e224a4aac7a50ae1254e0308d72812b02542ff824292a302e40164301860228fa449c1272692224c894494f88b63f924a6c7230ec9140661f8c8718da140464549478f221e0c38445c78b8e39aa00cc01914a5251600c8b14927b00646a0493b80324fda171c01905c5023e00c808e8e4f0064393493780324de209cc019027105be00c816e925b0064669492b80323a02096c0190259185e00c8616924f006478e49238032418a490c019205d247600c8aa2923700646cb49198032518211ac0190469245e00c8e4e922b0064977491380324c9a488c0191965243e00c9218921b0064933490b80324c2a483c0192605240e00c92e491ff006497e48fd80324a0247dc019250500b600c802c8b3300642cc48f98e7a18420dcc0c90cfa06e2477cadb15f63ec246bc78b0ce911b60d0846c8c2b0c1c30a40af894202ba43cc3a1127508b6391897883e700ec116413b827607ca147c08d051d0a36245828c8b8b00ec2e247cd8f661f3243bc7bd1ac90c86190887683ab19240ea48298e4649d22ebc5a3105106b60d685d68b2b02342ca400d801a3612425c00d1d7521260068d449057003479d47f5801a3cd23e9c00d1c591e9e0068dd08f3f00347a04767801a3c223a3c00d1e511ce60068f468e5f003477446d1801a3cba351c01904d206049ad4641860630622f5c1a11815165e0d58cc288db1e9455343d783361f4a147c96d166506661248198851b162c88642299be235b209dc20b16b903fe0cd85ea819b172467f4025837a0f5c0c0846d051a08a48628025019a096409d4025804a033498981bd051e03fc0c088ff053a25fa1ebc6a308da19041ac83d712c911b60df81bd019a4d144cc428f84ce18d40664025804a0a363688964827718a48a7402584920092066c0cd08da03fe0c0828d051e243a066c9650b2e190440689bb01461e9c17d81bd04ce180c3978945033e44a409d884b11a6269c07f89990e2e03344d6472f86d22512320c99d08db19044da83d708d91bce18e89308b2f165c368c3d70d4726d4320c641120d19961b193c28c830a740c0459791f60602012c025002e02921ebc1bd07ad11b6012801727c20292234c78302fe4bea0c0c987030211a4236847888d311a42c9c9510376164c10f446d837606f49644469930e06ec0de92c9130e0604236859708d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9de13b82590496095c3118249086a453c8f48b33282e08242d185890bfa10bc8dd892f082a2af418e8433262a2a3c8f686a51aa524be1248a1d07fa402c23b842f0d9246ec1f791c484ef254c12c82570c46092413b831d062e02c49d0892f012a37f404691d51512324c22b80b92966288a497c2590496095c497914e92a7092c12b8249143a19c46fe892f88760a2c8a683f9229109de497824b04ae2af433893df27c24e846fe817b0f160a2c8a68fdb06a618a410480c3145e28dc5148a3304ee286a497c03d04922af49f092e2922b0b9ca5949119f6a0ff487b490b88e2323a311cce31215185e3dd87250c46249c0ca86450c2d242e124829f107a2af247ac05314ed238e5338a0d01ce288246ac65f248d230e41e88c31a7d149647d8506827304e429248c3a55a22b245dc23b0c011c9e3938520912f0a1c0298dce84ff29cc13f8c9490170a541558c3e8fff295c1498a808fe716b470e47df877201da3e3d2d711f11e765a28a6c8f2f125c16644178bf6105a3c9c7270a4d1e162d2873d118623e23a2cf8b1e3113f60ca876307360e1a1d1c4fd190509fe13f877b197611c43a283a315422bd23a2cf2315e909fe1588299054a32fc626827f17f917863d581ab00e217820a1c53f02851aae02f805b03151a9e21791d48d4b12cc83d84a7095a477426091e68d27054c0c541098a06042407c46918d221a4c85184ad21051a4e25084a321151a4652a90ae8cf71e6ca59831b256119de32384772516116c934460d8f56307c94d8c168bc71b6c4c044098e2e0d8c20445c7863a20f22d0c5a90385003e00789528b3f003c2e3444d801e1132288c00f0a2115ce0078fce8ad3003c5f14567801e30aa2b2c00f1505034e00780d282eb003c0ba455b801e24ba045c00f0115146600786908a1f003c7c044dd801e3a2a26cc00f1f71135e0079040897f003c3064497801e1a4a206c00f12290eee00789108773003c97b43b7801e4a8216fc00f11e90806007933a832f003c4854195801e1e720c5c00f032d060e17d8de082871e843a240e9801e054c33b407588b6324a018c00f12a60f9a007c1830316159c2868201001e15a42b380e9105e0fbc2d08195077600e40c5806700620edc24f84cb096e11947828eef10aa217442c867b019621f43ef88c91a6a0b7c03a92a702861a9a0cac1950317062c798438186d241a2100c031076e10e41004203a5ae4b0a100c0e91ae23ac400783f303163af20cac0311b4a0eda0c8cbed1d3e2fda074c031076e060c07484331a8d03a60c18031076e10e400780e9031700c421983b6830711843cb87850ad219d4544414383362652074c3fd1d790146264850c809300449f640318062050c02884d71c06003c024849f01d236e473a85a30d4903a60288e030062050c269800f040212fa028c03101d2159c289803101d2012428c800e806300c402884dd0f2601243c287090316003c0a1849f0b3e276c3bd86ed112e37d425c8d531dc1014601883bb031604540078573028615a470182010306133c0288307032235c40ca8dc51d62168c70e87ff07e61f1c75e85e30cae11e20cac00f0286127c2d08d53032906460078143093e34e469485a11aa501460a18183099e062c0078e03040200c41dd8115093e0644232885510ba202440380510bae372c6b88d28832308046e28d390b4638746b887fd138a3ac20c1c18b001e380c10083bb006201240a1849f0ace15a41c081911d92060c23282d510aa2024028882f1de5064601880490702003c6b8880a831701242878e75001e0ff469983ef031500c60188e03001e080c0fb814303220eec26b84d3081906460248793032200c470181cb05ee003c10181f70b46050c24f8e1d291a201406387dd0772125c34784d88063003c101855b041a00c43c980490f0a1c242d18143093e354ca6a8ee08ab700c400782030b4601240a1849f1cea3a3401d8e8910ba201c10494ba806300c4287c0490f2e1e14217843b1cfa19b44b640318ab60eec0a180311ae2003c10185a3093e08342eb8e27291a200c06588c90a1e1bb421d86ab0e7a1fca2adc1430f2601243c28709001e134428cc8970ef500c63c980490f0a1c24018800f1a6653546ae450f9e0a003c21783f31e91080e101850f1b89080e00780311a5235c40cac3ef1b95062e6b88e788307050c29584db1ad23982018c031077603a42b385130062003c1dd81830b3e03a40248143093e159444b8b11162e377c7bc852f18d234720c1c00f0286380c2698203097d03a602481430f0a1e4ca698708806301240a187850f26038c28c855b0062533c384403181c614642ad8d69030606440248031001e050c24f81950ace062c2898e611cfe032407483fd0fba3b2446a8d751ef219f469a455b828613742ad8ec3099e3d3a28cc0670092038c00785670f2611ec26e8e03040622ec28c88e312d2332c5874969801e159c2898d2b07ee3bca471c1430ab63adc26789689177012470181cb0aca088c55d44dd8092050c29587850ace1e4c384851309b9007e00f853d0a5e2d4226ccd6f018e0b3424b44bf9bbe050c26b840c88c7028c50e440d8286127c0e88ec8870306540c8818303160e02024c0491e7a01240e5800f09b210341fb80490396136421783f31a8d103602481cb001e13641fb83ef1a71) (ReplayFast.packedGroup 6 0x8040f5411197820a9451b4061822219242f8841500c24b249bb817f1a7e08649d0842d131917c6088824d049217c44cf93610f6e0e124cfc5f10222093412486290709265e25786908e531a44259907c8be3044403092c926ee016c6e785f10222018496481d70c92519c7cb45f18222018496485f126ee016c6e745f18e52018408892c903ae076c9bb81870c9209a40c0839f044a0c8c3dd85f106aa125c4af45f18f1231042f847298222018496481db26ee061c324826903020e7c11289970be20d544b692728be317c43948598932f189408849878c92260620a8973886a4e8244bcaef060e31c2030c0610222225c4cb80608eb7298c50682ff14bd1b562858edc80c3093408886490daa105403083731265018612481110c921b5420a93a1085a0934049839f043e09e411283a903161efc18e875b032a01844c38edc8dab04443f8839f049a09241c2821f03ae04443248225068a25cc0ed826903020c8ca3387bb0e021c1c36a895e8fd71dec63791ad19451db63bd8af5285e31da3adc74f1f21193628c84e08acb09a40c080b10c9a00644a345478a1a1ed47ee44f78eb60652277cd5f087d05960b2807e89b712cc258920e86870d0c8448fab07e242421a1c34307fa0fbc7d243439f460fdc83f41d38dc61b7c2cc4111822208744cb822482230cc4124831d016238fc6e7821f03b60cc418e8249016238fc12683a914e21fac1348181073e371c08883731332267c2b289a5176626542c88045120e1b9a088c24906620c740588dc7043e076c71f824d075229c43f5839f014a00544cf82850aca074c08886e70316164412cc3431765074e3f58331063a074c12682491af609641cf80b11b8e087c4cf82850aca029402284ef06ea154499684db087e13e43b644ef8fd60cc418e824d04920e7c0588dc7043e267c1428565014a01141d4838b0686062c030899484b3260412c41d3843e076c1248331063a02c453887eb049a371c277815706e6074c4cc44ef84920cc418e80b11b8e093410f80a5002a01144d3898d07520c741cf859504f2159428984ef09ee151a4d3c331063a14522a3c18b06860e2c09e932d0a8e14824d2c37302ae0ea41cf82790aca2ecc0c585912519074e1d4839f04f215945d9818b0b22074a4d0c2690302194432682e307a5267e05d827908f22a2484c45fb8bf606524cec8ad0772373a12cd0a904b241220b4c1691259266e5238f38933333047f2857e932b33b412c88ea8e031bec38081948fd71fac4ca821d132f07646e7499586621fac124831d016238fc6e74991a1ba43941f790de931f448c88083ef22151db63b684788fd7087c21d87ea931b33047f28ced04960b423f5c4350fd502460488282931717d42cc498789ee144a049c3430126355a4c1cb1b2359260647182a9160125fe3a78759032925ce191896d8dfa1c140ca4969a562144a1d1c0a500364a5c1f3406180c20e8a4a9d18323c21bb48f149118f0e1e64337460b8c16331c8e983ef237d23ae72b8ea520320fbc81242d19e8a23ac1688fde91d70fbc1f88fe28d4b274c66a43f587ea4024475900087eb1a948e183f523a51a9635288eb87e60ffc7fe47df924e1c22013c0270fbe46ba352c3f7237d10361d683af02fe4f721a8c5d111fd08fe0468351047d0ede32883b68517251ca3340018f6e19bc00080b1121e1ab44a3425b895a47aa12bc7b50ec909361268257081a254c352825b085e43a49f990f712220fbc14590eb199e0a1a352c24d04ae1a94206842f12a62e14475828b00b230c24a9c257081a10bc4a990e919c224424a9c25b04ae1a94206842f19c22e12311c73d21f5103612689530c4610349f98a89112f0a2c93f440d8d4a09344a98257081a096c87b83f907e6225a206d12b07f20fcc883840d2221254e35282571cc9225e874840d21d5222628493728c471a9412b888904b6188c87b48899f86446c1ff912a8d4b093412488890d4a10d421d8257112d222621a8888929f061c0bf816691133384444492f8f121dfc38448979dc6225c7db83ff2209225e1fc83fb1f81222621d824d0fd710a422d8fe51a35017e046805f27750ede3c88783000202c42f78c0100321c2213bd3f308f1095e12683b727e6095c13b825923d21fac21791bb07de0ff48e2900b199e225a3f5d1e923aa0fcc1ff91c51032402a206c423129d0ede12c825704ee47a43f5842f23760fbc1fe91c52016018c6e7405f811a0edc0ac805f08191fae12c825704ee47a48ea83ff19c2402a3efd1c307fa3ff213bc257049a092421d8277086a2aac352c02505162894143862f0162244c3568888851702dc6e7427799c210ec12b84351555093e3dc8a26849b09dc145824d049e096c352842f17091a9613b828b049e096c895824d1f860ffc88d424f84ee43dc1268fb5049e10bc1fe90e8849f09dc87b8623049b09dc1458249049e093412d90d31bda023411f87df0492505c2c48a1d0ce211dc217929e849f09dc14582491b7a43e412790c5011a08fc35287df807a0924a0981af02621f7a352c2770516092487c824f218a505c2c490f7143a19c423b842f0d92306a197c249282e16442c4808d047e2af410f831703da004400e807f065e1faa145c43504ee37f421d828b0d4a0fe487b824d21a11a96874824d218d188e87783ff1f69)) (q (ReplayFast.packedGroup 6 0xdac1b28c9493bb1ef46e649d593aa2eb4515829d172527564ea8295055e31224eaca6f052e2942182c30515c1274e1ce86db0acd18c67bf8d2d095e498a150c63105412746692941c935b08dc4d6491599824cb46bf42ff85fe24545ff83031589273e3c4877f0e0d2086367810110411a6e3c8878b0d3624724e6c4a124a5271e2d983ce85431ed415045858b0a18da4e2d25b241e0fbc91349c193aa456a4dec29d172926ee48e845c846b078411a49b9a43a12c490b49ad83c61662490c01526811b7e36f86e31242223a02fd4af00bd008600b80208f5b1c7c4d6434f869e2ee20b2c25f02c90ede12f83b68bc311c42f044478f5a111a49dd46912751a060188680936b00c470d4917802e245a486c01712190ade01882b686631ea419849b183424b824afc01712bd07ce01881f28403072c10049ad8f1233ea15ac0310569100623784009353127c58049a78976526a0b5c03102d5269695881e302d902f605e818a9347483c90a84b12109267617a8bc711f91156965903885e311540dd82f0932f12944cb920c93333fbc10390e0851b144c1468514932b144c4e982bc931b323c6738c7e839b073463c497da966087a281c8fb0a0524f63db893d0cde190c00c83d28e5341f439492090d2125ce3dd893c92232ff44888bec88db0d8c2364965827630347d9493f8f6e1da2150c92705421d240ca4925842a08247de491586120bf4561491186d22cc246bc78b0ed115166318545227e07d48914825a00a47841ff91ce903b12cc25591b28fbf438c8d4820f1fe50bfe5c38ab105fe2e0a3bcc81d0ef11e5e0e581e7040300241004779960e243a38ccd870f36516c1f146f58a6630b235dcbcb164919465a5836716b10d7e1af8b4a86a716c435d434f86b20d945a4413586a604d43cb834e8c9b14ec29c8b2c8c1349044d191f107e64842185c30b0ef5178e37085d086170c3c1858ae48b2b009400c87648b2714b45b9457f899e1afa2bcc5810b161aea2b2d22324060fbc92444dd8f761c1c3ca84dc820b2ea45cf8b93175604145d244dd8f761c1c7bb878909b913de3bc85e489e3448c10b8fbc88ab074c17a43b7867a0b2c2c88bb2876b074c17c43a58a1e19321d1c1af1a7d0dce3d486f486631eac3d08d10864f48ac56a427b924a2ba2126c11519bd090e6d8853d0a5e2dba0aeca7d256102c62bc948a81271e24121403181260934124827b00622444193403184f618a41248093049a09ec018815d016210d433a8787064f00f473792ad133906668c786ed2409057601e8e6f002e1eec21a867502ba1634461415d8f3200f41c2838d02ba0ee40cc42a1924e1c1a0a8c15124bd0a4629e893e84f700c414842438c02074a114c22921e6209488741eb8f6e19ba0ccc6251bfa0264150802c82af16c45478636819b143ca084093819a055c4888671002e00c4126824903321eec49e866f0c8e024c14f81eb0afe22fc008801b1cde0e8c0d7827a83d700c41248b32812703340ab87bb0cde190c3c58017127a19c40188249043e024c7ad801b048615fa0ccc031049203340ab80b1082a0a7c338821f08ee3f941934093843e089404981ec82af055c0188f8a82af03340ab8249086a1efc33a81eb0161055e0668629043e072c0048225006237f4066824d04920e341c2815d02ae10ec0cc8fe5122a4dcca598355021e0cbc227818a865f1dfc46b42ed939e4a8a148c2911f250b2618e87de83d70c7411240cd80620cc406681eb15790a963de85e283d70c5c11240cd849209341988031157a07ac10f82250752011473780cd065e52cc217843b0846273484c427b801e0fa405e890684971aac0f241eb83d6092c5e78031074a2eb2125c1eb00621e6c0cc41eb8062087ca598199806233b44ca824b1bfa0b42049c1cb00120bb418d80b1032901863a884f68063018403e809319821154030824901260ed40f587b9049a33041cf874f04f6066432882a507520dcc79980310e3107ae16481ea876b0ed4164c09325920b241db43b5812633041da8455876e0a0c14086510c1215fa1dbc09313310ed6049824914260a0c1b9c093059310ec4c6427b8f72024c1cf824d04921d3c3af85e301620a0c142819502fe0bb497d4199873e0a0c142805b0be104464b284548127024c030839f049a092404688ad007a4ce45548f330771024e088824d0b2a0b2413d80610492024c0588415033109ee3de83b5063209ec26b42c98222024c164827d082a2692164c2c900c249fc0cc42c9849a04440498061073e092413c927d059201144ca42c980fe164c1644327885e2652164c37302ae2ecc0c5858921e104460f580930ce21924030807d022207842178671049a092423b899507ce0f947f285891eba1792088c06103d6024c9b087bb11e20c9c3db867108c237840888c1122ce2ae45df8aa114610a96328856483d701844be4093849a0a943af874f0eb2092404985f500c209a40c0839f0c5218bc4b983751aae006c01180b303d61e4405883b712260f4c54e83a90592062c278869a83d709a40c0839f032a0a1c0e985cd03d525ce03082a50c5225f2152c9a5054a19244b949a580c20662152c24d04920e141a285f500c23a0c31289a7134a0a924d3c64904d206041cf87bb124e06524d2c329133f01f46f042a580c22e8c1528a2a8be3) (ReplayFast.packedGroup 6 0x5d24ccc1df064519362ae85610ac633a2102c205133115be326856f17a92c6e14a8c58956710b452bc62d1585281600c892702e9269610081ec85cb0404172498b834603124bccb0f191d0cee092833a92e7046c3bd480b90162aca149ca2b14c60a4c5284941989a0a6464a4467a41e40dc1fe925a81f303e4a448a048057249c015412d92f2295c2338cba81c304b407040e9831203a2005c1fd001517e62c7897284fb17e413e481f837a262a164c7bd059103a60bd80e88efb269440f45958f6a16522c9c77d0b2625024bcc9791945221661a8c2d0a6e2cda297c88516ee2df42978b70952f44d454b4b1980622f9c527829d187111a62348b0681e32ff4598853d17ed03be07880ef00592c5e10d8c02910b221429e85311a1d2c560188e7b17f12c4e8a58bf8940b0344283435f834e281206dc2cd0596036c997434f869e31e41af8bec952300c4548427d84fa49a2588c1d7103d2c3e0d58a62961b0664900495392a61dea57dcb1f192129e61588a7880b749f46bf805a951f116c3cd8a8e95bb10ec561cac315ba01f24e1c9c323692b7656e831715861634586863500ce0bec5828afa95bb2c3456c415b897a2b720aac15b02aa0ee2586cac3043200f41318e3b15710c361fc830c960f02d422e4b05961a11ce239846f14d92bee3bd83310e361dec57d8a9d16552bee5368bd714bd2b6e10f8328958b2434a594a778a262e2453b4a9d853a01e461d471b95e2283414e8ad48e331c0c76e43fb8bca1c620f2ca9d03ca0fe41fd90428dd71c6c375490d998224321f2ce63016e02ec1f24ac384c62b0c4ea843504c62b0c56c897d1a352b0e66084791a3624364868fe50b0242ea523c159148d2af600f8a728c9b193435d4abb968e2a948d68b5295731a8c1404885910a344a55bcc6b15c646b463f47eb8fd62ba24bec31712f926f64de8bb68de31eac3784ab1843e0c6ca594aa9991e0ac465b4085994a02146444097812e02740164aa7a6e64a8ca594aa3a3b246da547c45908ae02e458c42eb99123b6c65140bd8d560bac05e490d99823f944868e5b050125462089316876b2a3c1da832290f3072c00444d9843e0c6c26c42f9802603e447e80d505f1079680d83ff2439016e3cd81e518ce016c22f41cd90f20734a4948b98c7e22e205ac0b512a12a6648e8a98953b39c49254a9987b6178a009c0131c1d2a4e9009237094e492a0ffc5c103fd1a5e9fe92790d2e507a546c8fd05f12a0e2768a2894ef4594291405d91f604f4016850700ba062a395c72b1b81096e12d91b8939b4aa46d1497992f2329a395c9cd095a1caa4e6c9cd2429295e296853919691aee35d8bc892cb04cc291494196f214cc5b643c3883a0f0a419ccbb16a60d8c63f472b8946481a394cb55197e0d8c64047098ef62fdc5f4891f158119ce8118c5b23f20fdc90e46178bce28d22d0c72b0ef5161e3db8de48adf14fc5944543886620ca184c8ff0ec90bfe30892d70b41086e00a8e688117022c9dd4213928219ba108c5870a8615ba0fcca770ce50246048862d03f2088c10d87bb002e25cc447866f06121c2432182e304220bf440f850c83f30244316821b0f7602446e6883d06e20df4111821103f2294a108c2230436259455a8a2b0dd23a4c0378feb1fee3f1c7d98e3503e50246111803104361eec00b816b0d0219d42308211053e1ca41cf92c90122063411e8617091e0bfc4b28a5684231eec97d817f24fe2a0a0fcc21103f2084c7e94a8384461d12485c90b14c5258e3a685108bfb04044b1434b869617f253ec3fd20f1295e5c1867915622e2c8aa8b9094a72ec45d08bab12862c8a086c10d14ad1b7e0378ab88437086c3168a530446086c36f88f1103e144c18446df802e34fc0be83050dbe0bda10dc21b13f528be5198a1b146e11b45174a77a52a362252bc0b9160929566328a6294a7086c4b28ab5175628ac550877a948f03bc0a9800f005928160d581a11409221629b8d088c7714f444243098ce20c246818edc8613223c31d867106120c1440f82f71dba11dc6c34a458d621ae42cc4a358b5234ec0e44a298a321252512c23b0b3128565d58bb1164627245d047c7977e0a645ce4205840a08447dd47858b521f1c0e242fd85fa51ca398c4a30f0917f62fe87308fbf3f943ef4a139dba10b44b54a03a83a2a224a1d3971361074e0e982f68fbf207c1f18d870b960bda278c94309e240e41fc901289e30ffc1fd921086133fcc96991a8860713c43ef42fd86062b9417e8ae086070c241818c6c92cf259c6514a018db218ea4fecff323522f141fe842f232527ee6f089fa89e3081427849fb80622e024facac113b62e024f8c7bd1625164e1df85390b2527be842909d094242922c2c5910b09187e25291b286a32da41a845ad8b5a4992150c61f054127ae3d787a319f927a63918cda881f00940af840e81271e4404949e78b024d92182c77b060a1dec5cf83071569265e4af85d18c8a1742394ce8324fe0a7a348c7290d2212c44cb42ad99122e9c1568ca4860b0c3c18244b597ee12d456049e58b62159c3a4863693c725d45d649e18d2a2ff24dcc75f17f518c67bf8631137117ee2fb85fa93bf28ac5d68475175511a63c1935e882f105c6c484d687db2d6c652436b88b211a422b430d87da4242185c30b156a2e8c186877a86cb))) (q (q (ReplayFast.packedGroup 6 0x42cc13e8a5a85771124364427d885e426c85983f3212609f444d8fac84fb42cc1ff842f213509561fe90b2848710ec5b141f183de01f20adc41b1afd04c671d821e821b2504539410b96c21e7207ac083074902e62d880630b9e0fa427983e7296a06ec37f85670b321a2c34788d10ca619ea046c4d31ca500ae021888300561344266804f02b2054c00b80990086291c0af93d70776346a045c2431bcd00ae0158043004603cc04c802b809e005c9dd80ef02a605643558043148e175420f802b089a1344045809102b64f84191408b802e4eec077804f02a60564355841f00561134289810d08f1022600b804f02fe063404480b901de022a015c435099a35ec58b815927ae054c027844d09a6134400b80430b6e0aec07a8947125e27c404681f10c0202d4015408d802e023401686ab0122088474140f589a613346bd876b097a2c5c4b2815927ae054c027844d002e010c37e870501ea023401686ab02164d7c10f831e82171aac0858a8d031609f41a540f58e0a133458b8d7b02b24f5c00b804301ea02d4340847881eb0aec26884d30b6e133425e8b1712ca35ec0ac93d702a6013c22680170086062c04c802d11fa1aac34b813104aa0c8423c82fd0b8e03d217ec2fd063d0c8634d845e85fb142423c8977020909563b58c4f04aa21ea07ac76b01e90aee58b804f002e010c04c8a4683e3005c4a3892f08be1804015c02b08f106261fe902882c7013c04c83ba81eb0d6401340e9830e03a2063c9bd1459013e00388d702c6235c260800916be184c02781f3100a216c2d7803b064200c446b81610a9e0bf43c787870312031c07a81f11d520aec1968e430f9253047cc87650a5236ec47340f5894e256a063c00916be184c02781f30ffa209c0038e9916be153c72c82fd1ec6235c0b0878f0f0e062402184cd01ea031c4ff832d1c5e1f24a6087650ab1235e17e8b651f0e2d7c01883210c26010c46b849f094e2d725b2cb5f0c260c8402782fd001207cc402885b0062010c46b8b03093e12b4a448f62864307bc03e832096bf12141cf839900e62d7c00384d10a292d7e17e87870f2a1c1c02184d1299a01dc43c44858f321e1ca4842fd96be0e741cc8b6505fa2d7ca388e850f321e1c1cf83991a5e0ff403984850c252d9603e8b5f8012072c0038dfb04392d76a448f508deb134407b447d88fa1bd461a47db80721f6a1b3cdcf00ae252a1b0cbef14762fa45fc8b8d17e50d661b08c9517fa0d6464243618e6636cc1b0836718f104c60988697069923ce1f2941c8ccf46048e986ed23ad110e3bd8bf708862fca148c29116bd177e2ef8b228a7f4dec47945338c121b2427844518b6a133c1e5424d841609320f8c1f122ea45f4228917d03e22d72228c3ff1fd1080e2d48031040607ca0f8c1f108a1102e01f928483e3107c86c840b226610bc8b781f310024ae43fe885f03e200c44ad91731c2210cc8bd84af0e8614fc299905922da52940af914704be2cc2205d17d0816199c8ba865f08a310d48bf440ba2fa4364104840b22de00c42e283ef22e2173c402885b16ca53e42284b65a2fa102c5b2916e8883098c486440b96da45f4205917108820fcc8ba4441885e1102205c44116d6108c8b990d922fa08240188e0d117a102c4634441a1b245f410485a3006245bc2e2880125724b0c1f7917322e245f41fc84c522e9102e42f88071fca359c220840a96db10ec8bf4b6b885e45d25b2c3fd1fd12d8e217867088a34164232845107de45e4a54917096bb45d41f983f922e2226c8b74b5b8092014c00880e902b20ee25a2c1e10bfb0bec018845597d22ff45fb8a3b0bfa2b020f0c745222605ac03e93a1179e078c23b816b03c20c644af828d08a92cde2698dd48a3b31e428e8c8c93eb24940f548318f0220c24cfc6ad126d215e42b83c89297087403e46cd925e1d8a275c1ef133d110e56081a70f561b34081894b17f227d423784eb08860fdc05649f592962fe437489f51daa2b041838be914e239ea4a5c7ab15821ba40818a3b158211c4037944f129612d417d89f51daa29c41d18bd9166202a4a2a495386ca254a43cc879043d06de01f81b681db00fc03e80ed04392cd611289fa96670c94427c09911f90e9e42783a6965f21541e4434186820e2a594c06d061e43522b6c103177904660d3856d02312c9e25e94888a4b1b6429248d78c26256c02748298f06235a35dc82927160e2a127c37d049d15be2b786ba961f01f44fd4b0b883235fa581c4a1028915ce0ca82e90ae5017e13c805e8bc713b42f14aff87b61412543c95b20290fee3cd83fa950b1e0457f4a81887610e43b549e588762c2a1dbc3b71589264e36c8b56856f197c15b492996a6039c577434b892e0d2c0ca43518ec62be41a849258f061e2c3b249118b3e0fa2184c0250b6e0c2230fc4af0c3d23be2c08a848f131ad470f436586ca24422d6c7890efe279222ac92508a9071e0e38a870b59221659a88848e6b196439a41ad835a2c3a405c1ad11de068c540429390160a4a477c1ad161e2c0a148c2911251095661988ef04aa264a51ad39701fd140e01b8a34891b008c2468502963f02640774a4d83ae4fca328cb1f14990d961b28650964b05ac50e839f03292c7e0188be5186d038600b802d01c20292371c03129bd11b65f38b2f17ba11b45f041758dc6) (ReplayFast.packedGroup 6 0x3d4c6f180350ffa217c1f88cef1dea16a478a4035a5ba3b14750402f884e102c1da803503ea0f340b2841f005e3e0c2608f14805f01fc2d583c910b2227442a885f02ca157c2ae85fb0a823c7c3a0802f1d4e127472041f5884e102c1da8035079a059403f864d0d560fc443e868b1e06107c31f92ab0b4a3d7c42e856b100e38646f781f50fe51aae20583b5006a01fc2d58b2e8d17059403f8ef50bf63c02326c16500fe36542fd8da08817109c1e6816500fe3b643268ecc876b109c1e6816500fe102c76c8ecd076a193684b841f1d690ed62058d37084e3b3403f84b109463b1c6bb83b51d81102e213807f0c9a12b425382630b7e353c7a983b5a566102c02a80530769193621383cd02ca1a2c7c18de300761304326468b82ca01fc34580390bf635640b2807f007217ec7c7803d00fe00e42fd816507de4f6c780468b8d16059403f8def1ac2349c6d392b329f2226402c8dad0f8a0f646e4468b82ca01fc01d85fb1b423564330c68b2565193620f8f148bf716ac2fd463f80fe16ac1e48859113a0f342608da71ea63c5477a85a91ed517ee42b8da68b4b059403f8f731b1e3c4401c84b3098321a4677442788660f3603f83cd084e16943a385fb109612cc260800c8bf710e41e645a5894e1692213c3cd084e169621c884a884f0f3403f81650f3e16943d3803b0792215442f8cef084e1d9a1e6c07f02ca1e7c3fa85fb0c7e212c6d3889d10b20f3231fc7f50bf605943cf807f0846425c3b345fb82ca1e7c03f873d0b4a12b4425882b08461d9c32f887087b3158c2b083d88be30dbc03b45a989da112432644079da60fdc69b42178412256a105c20b1a4e085c6f4420b841a082c6aa416580fe059421a8429087a10ec3e9876710961fd401784ad10be21541e6c1450f4d098e25684b31b29081e4ac8bbb052a31520b2c031086a37f413185630abe10a422d8c1d126610f49c5407f80fe3e6c21a873880ff37cc39c807f0ffa217c677816480ff01fc01985a9038b00c410381c480ff356c39c807f085e3b7a03fc73900fe059620f8f2480ff00f403f85630abe179c2038873100e07c42e2407f8e72158c2af855d0492094c12e841f1c8a3aac792807f085e057c0b285e7027e3b7c7c4840706420f322e0c9f70ce914a629e85288b5b0bec52044978836125a0e3c8cf038d167e330821c8b272b6c17b44cda06609542668fa88ae7321c6488c6d171a322a2b4d04b007244120aac69d0ed5001e00381548acf001c2b9455b800e2442207c007081d14fe0038a8280bb001c02e44d9800e1362150c0070541146600389628a23001c514450f800e16b227ec0070bf5133e003897e80c3001c03040cd800e033224bc0070be1121600387008897001c4b6424b800e092a20dc0070d55003e003800e8783001c2cf43bf800e14421dcc0070ad10e7e003856681a7001c069439d800e156a1cdc0070a310e66003850e8703001c24b436f800e0ee216fc00705bd065e0038196869b001c4834195800e06520c5c00703150cb62c98e09077e33e429e8cf6864312bc19042bb899e4e42151c18d1681036e06d9344853f10446bf4231854629b2101c19b274907fe2d181fe837314f41c04193862e1f0a08cc9b1114e237431f88ab114614f42ae87a9060e20dc36781011306307ca359289032604642e085d90e2606e200ac01505862672027c1cd009e0d920e4c1ef00fa2f3a001c32d0b521d0c2f4836f108a211c40988030462000c0e441fda0f2080c83881fd085e41aa101c20303fa41ac1f9889b20d9080e1ff8fa083fb41e40fe83f920e107f6823907903fa29f47d0829f20f600c432f820907de171483688010b9e0aec95c867b20dd07f68278a7d1f420a7c83d803120f207f432f83ef20da411c101906f07f241c4628907508920aec20d882f0bc61bfa005c8131012002a190c4ad04a90a7e21d8435064241c20c9c3971171013e119834d030e14fa004c1d91571001e00481cb053e08741cd80070732013c3cc8193073a0c8ca33839f113611e420c845e873f21e414f439b800e10b4027400787320e7c3cc829f0f0e19d4505839d0896040450e839b009e00240e5878f0326284400384c9099e087410f82fb15ba019c44d876308ba1bac54490d4853f0e641cf87990f0e0a7c03983c1085e013a1cdc39f07321214039804f0012072c10f83cf0b06010413a947d07320e7c242878f07361e643c38795143a4ab412382670872028c27e450b8d9e1bc2041c4ed0a15013e02780828f1b1a3463a476589da4cc237fd07720e612844ad46fd93ee105222cc0b508b11b8640e8cc489b7268c26d84af24b91a6e39f85a50f191a5e25d85148d272a3c544468b809e2d6a33dc5a72585123600a848c8cab0dd43fd46138dc22bfa0d6c1ad1015180602180a5076b05640278692809b01341da44d989b2089205ec39d017917564be8224881f010c52342f9881e0be22e3cab1044904d61cd8134837b06f44d6455980322e6a2a7c8e50a5322943f6814c89e7019c2cb44d19c42005c3db87630d6224da266c4a31f4d12f639b8222889b1c344b943df8852116a1ddc4f307c90e96938859903be0b321acc5ef0ca90d2e7f2821c864341ac1fc907885fb193c22b83df0b9e288c03e427d887a253a12ac27d21160bf412a8fac85fb0bf440c909285fb)) (q (ReplayFast.packedGroup 6 0x108c049408f81c2000405b8377043633241ba8761087e3a0c0df808f0d721a3c1668757043e0bbc0eb84fd0749038635c868f000202dc1bb821b059a0dd419e87570e9a06fc20f809381262c9205bc0e100021a3c16780b7083e10bc10d825f06fa1a3c167801d05964adc3ab874d124204c408382e90ace22fc15e80730d1e06fc16f890f0c8a006435c86d482631d5c4868d7f26c211e2083c68f059e248400e80fd012201ca07ec20103d1038634782cf059604c41738e3b044902de000868f059e086c1be825f0596041c00e833f037e02dc2da84230126082c48e80b303620ee205bc0010d1e0b3c10d837d04be008c3b080fd05961d5c3a6843f03f202dc105856705de0a0c10e8072816f000434782cf0436097c1be8761087e03f401181bf05960384083801d0f2217dc6c4864f148a330406080b681c31d5c3a684d71246105a06fc017121d0356007822e816709a40c0891280034c4c00b80a3016604ec03e800113f60ca449e8e8280034c4c0fa80b31d5a04ec051801700023a0a05bc32911de4f32059c0b301be4c4c3148462816707d406f85b10ebe1d243a9875d0146005c98980d5016602dc4a780ef0c5218744818b2481ab05d49f281f501be1d7c3ae80a3002e0a14070891901a9061610e822500ae2692070c5b1002e06144a782851d2a244c0ec8099013e1a3434780e082eb07d406f85b10e921d4c00b93131bfa24cc2fa8a0506f21a3c40f81db02ea2bda002c0050e690c0e00292ea85ab00144404273800a51aa0bcc00502f1098e00287d0849b00143fb4221800a23b2107c0051169082e3ab874d0329037e10581eb01bd08361b78dce8417028c0b541f58aae037c09d81f39c424b6209dc62901bd04863da86cc81bf028c9898a9081bb106c10f40d780aa4aca06ac04302b2034a057c9a309b60c84852408d8f5e40fc090408382d64e8203fc0350f761acc00b899e806b10d4316802f82d637da006c2e70f2d0016002800d0e5e00bc2178eae805f001400681f31df5003601a802f0da220ac00683fd109500be01a807f0796023403f8083006a019c01785630866035406b8f7d1d0e3d64105824d0942366c26980af1e3611242628221178502be01a8e87049a366c02180af1896399a06bc1f300fd035603f80d50069023603f8035011a03561fe8de8811b00d40338083011a0c0c2b5813a811b01fc0418035011a0ff4743408d80fe00d4017808d079612ec3b2408d80fe00d406b80df0fce200c1fe88391eda366c733856b01ba04541398e1480ff020c01a8067005e15841da800d08663b4c6e18e731d9a083c03f8ec1097613b43b2856b0932088470094071c9a0b545da407f876a003476980351b86083c2d180831ce602346bb81f501aa3934106807e83eb00bc1da800d1aee134c1e6408d822a032c252948c810700d40178083076a1c0c006884b1da6370c219808d1d9a35dc06e8ec103ea083644388071a390376219802f0d1a12ec27687650b52125400e80dd26fe15e41f44083806a020c1fe882a810700d41e5802f0e0610cc04681f31efa366c10680831eb108366f483530f96216458141f387fa00d6017855f0aba0f6401a81f31a9621246938433011a353c69084af028a215442c887d113a0d4c2a08d490e6612ec62e41f3903207ca041c4bb010507ce0f98005005e3bc477687030d2d07ce002802f10321cbc7788dc91e7a10cc0468e051dea35f40fa94b703e500d600280351a62206473b403587b2001401780351a9634f44248d27041610cc6a787e7100a216c0a28b03093e12bc6a48d210d1a4cda01ac3d907e2098c6ee820d006a14d443940358da2107c7888cef0069098e01e800504c64f6c3974263800a00bc40c82631afa0fde26981b684c70fc400283d9103237242eb880510b60fdc257826287ef0f6423283f1800a3bec40c8d5487b3001401783b507b251e440c8eae87b30ed401784511a6d0f2e1fe8f6c876b1b442178ec68577131c9b4426388663bd201ac4351ee5001615d8035086a00141314035879600141da8eb5006a0f621dac3f107960fbc2d38f1b19de21cc435880710c2109c03e83b51bd10fc62058005080d098e1318ed88797107c15dc00510960fbc4154005800a00bc2da83cb085e130c3a34005800a0aec21786d085770014006c045057600ba002c005005e3b1c0068d7709a611fa006c00d000a42d443f886107b30f647008ed307ee338469b400d800a212c24f847f001a12941f8447f800a11fc03f887f10c20f64700848129f234da240c3f71da511fe0718e4d01aa0f321f8c4331d990f366c9800d9aee10bc0064005800a12841e686d108663daa1e6c005094212a41f8847f079a38ec243447f909210cc6a743cd801a10cc6ca4005800a21543e2887d216a109a002c55f0ac20f34240847f000a15dc1e44487966e00ba1e6c87f10c20f34213c3ef07b2102c6cd94f91c29102e1f883ef1aa90f361f883ef1aaa0fbc44388071bd201f42d783b583de38721a9c4a92169098e1f78f8e83eb129485a41658eba132c1df835280ff1a1c0678486806b218c4368cee805f00bc21783cc805f0f340b2807f084e0ed4017849f006a3b6476684b11aee370c0fa87fd25ba3b1474841f590be107c6778eb4806b00bc24f83b5084e0f340b2807f095a129c13185bf1f06) (q (ReplayFast.packedGroup 6 0x7d2142c21d050a01f47f942c3885e0a3a15ed1a9233a0fcc8d1842f13b10a7e95791a2851f468c8d482851fe60fcc44d919c850b019c4fe41f5898a46820d4c29f08f106964718d1705622c0206cca7119220e445888cab03ae2bc40d2810303522d54537803117f24fcc06c938d1936089c11980ab19021dcc09281f502f21dbc1d34281997a03dc0fe41a981460812095c001197d03665378a4d193602ac5388c9103524e341198c81162232ac11381d7050a000465f835d15f60a043bd812b05e6123c65892b701b215344e6428594de293464d80ab14e232440d4938d046632045888cab044e075c5aa8773024a0a06648839115e22bec081877b02f20bcc420833484d700c458a81e117f22b04538807917d1096665f89431901092e0378ae4845b1ed411642459fb2407a118c8d51ede3d5432f924d01e648e2117c2e7076d086e23e88b31849083689a8a94816302c438a42078a5226c20fac12502f2210419c403b83ea418421a820d20ce4114018905b00764194103820925ae359a103c1f520c200c432f8206841b07d4217906083eb083482d846103e9084e0b682f0841b0fe483242078cf6107c82f41f583ea3e7c832906107e6226c82e41f5a0ca0ffc83041e183c2195c88941e180622e0401881e117f200c456081f5005e1dec0188a3b0e8a081c0fa87bf02d6118433a420783ea1efc017816b040e0dd471884bf107a289c1c085cd05de09ac373420780622ff40fa87a100da00c43df927b17ee03c459481770b2d07860fa802f006205ac1038b31040a0e8c19281e10829081e889820703ea00c433c8a3b00621efc09f8295041a358c5fb802f0062084c0bb80ab18420c3ca104213805e262c3eb88a91eae1dea103c1f5005e00c45688a09040e067456687ab04262b1c055846b109a22a433c93c6842724541e885e0841b00c423b929727e2180c314846c840f00c455f420580622fe2046c0e70a7602320fcc07d09e107d60188b3883cf11bc818405b8df6082c35686b3122500be3de81ef00fa00bc0e481f903ea05ac102805b24fa37840f383b302fe107c22e41e7a4fa0ea40f3891516fd079e02d8375040e33040f3824b068e1e5a103c5ff04b20d1424b420583ea05ac3de86db054a0c646a8887709ae082c980834083eb07bc03e81f5063237820fac02f03de072402d820503ea0df43de820106e225420fac02f039207bc93e82050c9e1ef41d9817f03ea1172102c1ef039200bc02d81e7083e27420fcc02f0f7a21ba0fac41f00b500be017815b03de01f423c8a8923ed00be0f7807d006207d401781f9152e47da0fcc02f03ea07bc03e8add15120812017c62d005e07d62758ab303de2d9c5a2414785f6051c11282fb06cd052e10e94f90449051e0a3814b02b70124338414b8c5a01f417d89fa828f0bec1d1830a823f028c015410d840e1ffc519410582b611e207dc653121a333c25e40e98bbe2ad2024c04900f71eec01a868080cb00ac2704049813602840518477086610bc0248461028e03a401a87bb0cde0f4c03d80650a120a4c1528c6703920412032c0350f7619bc00b85b7121e0f4c07d810d0d3201f42fc8e210c86156428688fb092600b414982a518ce07240328187051e0d54529410d8a4a135207dc017250a16dc6d7891a81d300d43dd866f002e17e471086430ab201ec0fa85b7121e06c408680fb01d2136207dc2490cae23ac3398343023e009c12f8ced01f60b4208fca550e7e2502086c035051606c418d82fb0f7619bc1e980170bf2388432185591b9e0dbc08f810d0a1214041188edb10360a6452a410d802e1434292847b09220cb40d6810d04622554451889126922bb46468ca102962d420a3c017006a17e42198e210f7619bc3218559111e026c05080a3083e10bc02482e3028e1c0c37b8edd1c764cc4290832d1389051e671814683eb0c746714147802e00d42fc87bb0cde190c171807b085e01240fa81f906321d5443b850d06e2051a0fcc07d18ce1c6404841f5806a01ec14940fb8bd2140a00ec01d0739012623b821b003a006c00b80fb1b26103c02440fb841a03ec381842f086611dc40c8fe503ea13b42848691179e087c5d341f588ee00d43dd821281f707e423b8fe500fe083437d87bb03ea10cc20f821b003a006c17d8035050203ec3ba86c307c60f549c58d1f0bca0a140518245045d0a16217843308ee0a047f2807f1032151410f856f08cd0a063dd81f5006a005c35b8936845f205422a421b806a1eec6c1866e83d3027c04c81e8841b11dc7f2842f103202420fcc47709b907d61cc868d0c8e24e20f4c5cb07c2123401641bf80a6117a06bd2ad01ae4acc0298600830344944ad921282eb47448eb91cd21de03ce01b87f3100a1f743fe887d09fe114c29b92a6800f00fc959800701e504ee66c8dce826300f49568e6f115a0832083ca79143d03863e382ab163502de56c82331521024e01182c3048d023e04780b70eae0ddc340408f816e0ddc1ba833d011e330450e408f811e000405b837704361a3c16683750eae1d3404982ef1649024e359837704361a3c1668375067a024c1418a1c8127086c3c888cd15720a0401e818d0b25023e047868f000202dc1bb821b059a0dd43ab874d0d821b6c592408f8d1e000405b837704360b341ba833d0eae1d340df86b9011e) (ReplayFast.packedGroup 6 0x23243bd831700ce182c58285150aca127c4ad869b0cc603520a7d2ad1c76005c3c083ab0a2a144c01e826711f62c1c09d8f07025b1224277410995860bca077caa10025038e2c882c5048d0376a3c822481af049438b830281ab2bc463982ef196d001e71d800681a71ef47ee40d18cbe0812061c077037e11e205ed323050902661838202811302240618bdf029d022607381170fc61fb40a7405f912e1dea029c9270e1d00ae1938c42804b06bc099800302cd004e5778aa50a7a2bd2007ca871f7d000e015800f02b2054c20d801302be0094021809901de034c0018cb908c5000e0ac8153001e026401580030432004c0248323204e11dc05e402b813200ac009800f0006057c9f0815907661e0418e81610002054c20d8461004a010c077842f2912042417d8052801f054c0ac80430be2003a029c6bf00a5003e10f80038006003c06b4003801e02640ac81530026057c01280430146000c192847911fa02240c5400382c200ac0a980a3002610d40af813f0086312c03e8479000608fc02f93f2801f00ac009807d16420264009802b02be00940a981590086103c0078c4b1b26034ca4480d1089e28f41f5851f01aa516c18f87bd0e0e00043ba405381c652243958ca513d6327c4b38ae8802700ac009805301ba0ca4096831f02be05640b093d7004a054c021830f109e062a06ec15f02b2058400993d7004a054c0b1815902a6057c009802501ba2c7a096c7bb006a15d433686af0d6e037a029c15f002600940298099081d014e0af815902c2004c9eb8025008611a40af93e11512014c18e815f27c2028c08fc03f1629014e08f801302be0094029804302b205849eb80b527be2a2208fc07d00560914815405382b2054c0af80250086062c08f8b328027004c029811f82be272a029c0530217028c5484013808652240298043189600ac0af802502c2054c0ac810b00260ca41918001023e148ca048a8d03ae104405e410b825a057c021802502c2042c3bf935e825b00ac02981610002047e0968b052479000e40a867920763ef481b8fe71fc2000c80240538ce200ac21d805309e1035e0ac815f27be0ca2015c11f0a1a028c015815f01ae1454382935f08c603e601a815a81af057c0ac80d707661ef428a40d78146035c0218c4b02be00940a98159071e145404c88fb031602ec59380f905463f94190945b063d0c8618d821f0b8e09e4562430f8d4601ca185cc9106ba320217cc02d03b224ea179c25314390bc6376911c85df0c1c41042bd8e5a22ea079c4a301e500260088008845b163c15e41c58d6a08b2011c033038900560118014805300a424641ff80ea187c55140058cb600120fbc1f703fd0ba64178b08857b160454c405588c22092029d2b300a6015400d8a570c010a2614490ad211212848504289982a12bc6ed41658eba1614287816484eb1de41de41f5870a00041c141d58a121c2a0d6c0310ca104e6852925d224243b4907410b9b464a9409c40a78a2607d201fc77b00622fdc018803f11c222ac7ab8ac0807f00c417d8275035a029c598803f1475029e0dc8bec807f09d40b581e10646075c1418a4d051200c417d826b03aa042c55787ab014e00fc4a7852b09e6087a085c89f088500fe0f081d503ae005c018892b02161bc436382f9007e087a0d6c1e104ea0c8c526828904d6075405381d7035a00c45698a4f1eae22a43eb8c1301890a2613587cf16ce2bca13ac1e104d60bec01883170dfa09d43148bfc84eb1ccc22a426b83c22a4418e82538ef600c41358a3a841b0944560420780623bf456741c78d6a154409041b38f0631120bacb551902081c65f410b93c22fc203ac43b00ea51e4085817480eb06cc03a80a327dd06ce06b807580ea042c21d8175836611843388a8880eb07f4085843b00ea127c26484b903e210bc3388a8902e906de2cf807c836710bc8e7410b885e0af2045c08b0bb614ba03ac42f008251f403a889b087206dc13a86e50ce2108c018876b1c7607f401284590216028c580410b9872292c61b820d0512309a03ac89b087201d4020810b28fa163413a876b04fe06cc31190f4836706dc0fe803728fa010413a876b00ea163437481f1038e38d413f943b23d5042e0208275021501d60208275113601d4085d1c523d20fcc3534075887206dc0fe947d00ea24bc02092870b06160413a85950dd206cc12991e5230a042c87a42538e7a12c465341b3a3da46248f590fb021738d42eb4075836e51f40fe8041250e166c13a877b085e108c21c92ad0cce06cca09894f05d247b487d82ef04a6454403a810a85d351f40208275250e166c0db81fd084610e4540877b085e199c0d98031180906ce12482ef05d211cc17888c7100e06cc87b94d521b50bc696188f9238d0bbe8f691eb21f6472c32e80370c2d0ba68f494d5230d06fe02c81be85bf0f0c22e42d18b920d62166ca2114e6298434a84088597072434991f685874b1407b803a82e31454142411382e2044c44a429f8d7e1a5412a429b987a0a6c640428f85b2083a142c28f085e0a14871828f232646a414f91ab006227044bd83ef0b8a467440084c5257219ec8d0429f886a0a3e147829f23250af621188f51b3107d60fa843503ea0a7c21d919283eb0b0c8c9829f21c60b0c8c991ab049227042e2880125720a148d482bd19ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5640b59081010e03cc6fb820701ce47f400493730a120a9a079c031240600d476a918e810f03cc0ab8139240600d49008159037607840b580311a7e0eb4a2592fb0eb21614724804102b606642d88a7f02ca12ec04391ff0e4e22120adc0f303c2512c3bd40f3a40204e49018035231e43fc84085d7100620e40ac81e10062055c59881ef02d6056c1d093a102be0c5418880e705a647f407980770a124dcc004415f806205ac0f08139240600d4900815b27422fe40ab8b310dd2066407989b914fe47f453884cb16321f6429e91fe81e704e49018035231e00c4079415b8362055e09c9203006a463c0a38a91000204e4901803503c20e8c2a58157161a1dea0acc1e10272480c0a9c035043904e630192010ce20342096c7af1ca9046e0219488821300d411240f58c5227d2057c0f7015d03ce3848304816b248c0cb409f86f627c203bcca3013e1bcc03b8ba6813f299c04f80b506e203ca05acb4d194a02d4653837d01e700c45f840b588ea38cc63d409f813e06bca258ba6813f07bc03b40958d9e0c1c3784077805e0ab2032c20b070d013688c924b246e03cc92240358876046c07a8435065e10a451c8035021210a403b80f5086a0cbc04a81390236000400b864708ae1fe4001809f04fa02d40fa8deb045e0b1c10f82fd12bd00d6084803501ea01dc21a89ed0236189430c80170646013403282e90011019627b810f0a0a4a8c0b681e914c901360848035064603d408d86250272000403b85130a2a154c026895f01be50440ef85e300c901361918513021e145400b828d091607740268064821300d421a80f5021201da01ac03501e9025607a811b0c32054c09c8241012a19ac93d86e2812b03d409c8153283201dc04a86451bee4e844cc8874812b054c09c941900ee03d4197801b0c32025433b895f07ce05646cc8875025a07b4146896a82b303d409c861902a6025433b941900360f9c0044153886a03d403b902d0c924e8408d80171b8e027c17c8e3b204d053e2108cc10bea19da09cc62d01e904ce2fa809524d21fe208dc0f50c5a046a096d02d0f760c6c4d2411f83b64fca08dc0f50c5201dc08d83170bf9046e2fe811b00ee0c6c230803f807e1b8a08dc11b06ca0bec01880f10321046e07a8077063a04263df85c081eb03d456e8a9081eb01dc18e8add04a5035603c877a818f162c0ef822c815f168407482548117286c519853d146d016602c855a81071ccc14f40538f6a2282020c04100a60c7403bc43b14ae0782029c435008e18b4041404780822b7402080311626047a020c047087a18d4317861d13722fec3dc874f002e2c3c112821d1c764ab40038057040200b42cc8041006205ac07a80af17e1011e023807700a611dc9e2405380a6089402380770116042460086370be606fc6e74053961e011c03b862d00a603541d64053808e01dc31680d5075e1e0c0bf817d008e01dc00b86210c6618b402982df014e072414381d3175a1dec0638a07060e0a12053c79b24fa4dcc3be92a2808f16042c4858f00a6011c08d8b0f0c5a163c2c5858101aa0eb41d7817d02fe1e0430980a7025a173c17b8304825b24741e189ba81ab098466089d4808f022c72487bf0b1e16042c5816f083a10b469f817b044a20f41d1843d01aa00c435d8046823701dc587862d08f22a242c785890b02014c3bd89e7023501de03b8b0f0c5a11e421d81f900ef00c403b8421083a14ca03bc0d5044a10f403b808b1186055a03bc08b044a0424406807727161e4c0bd813307160eb203bc21d00ae01dc959804109c6086c09c410981aa022c2c085b30b6210d4312853300622c4c08d83df0359035606a85b10e190356a25817f002e1ef4045822500a617cc2f7861913a60e7c64b86d908be00c41b0408b8c4218cc04580c3802e014a023c0070566011c1968138811709941d7877f075a05ec52086350c5a08940618421085a10dc44d852706d62a2491f808b2479030e112843d018618cc31a862d1296015c9598047160a1132061c225075e1e0c316841d018600446e740538f7a014a052d2ff033e14c40da400981aa0294004939914062b6206acd1b02a60d9a004cd1b06ce04b408480a50492182406a82290e0635ac05190ed001104b63308d1a8213042466840a5825a346c956803d014a053c0b581e10a9605a450e414f825a346c956803d014a03540b58e3b026224b49958a1c825b346c07c80d506cd042618681088013346c01e92ad014a04b468d803d255a02940a786710cc62d5465f815915b2286464883691c7601dc305825f0011056665f8a6f1a36019c65b87a504b214f49b88597015231220a9c1531a35053e0188d1b0e6618d433886630aca184445e8809029e1f0c0a9c58d01a9053e8f78d1b15b2286413481ef0b8601dc02b913a825b346c03e93991586338a084ccd120fe0fcc84440d5829e0354a0e8d1b0c123cf4084879102d62b0c71d85150a2600f409d8ab9096e04b2084cd1b255a38ec06a8017021201f20a7c0d5002e346c03e89f71c764ab4084c03d05f1035668d860900fa3cf406080d50ce24e844f685130646236c4cb40d595b2346c304807d05e6042406082fb00ce0c5c0a78dcd01aa0df41b8871b0ef62c14198898906be05d45eb8a9d14bd03563048d1b03e201f452c80310452070c40092b91006) (ReplayFast.packedGroup 6 0x382a060c0c1248901ce038803516c601ca038c04d001a01c414a829d175a20f414c802f0ef602a408680f3088901c62758a2a801b29445c981c913aa031c02681e11c4201c43df883d082a00340d9407193aa031c3388c4717260aac01780e108ee314c0558071088903fe2ee860d03f6260a026c203033601340f080ff05260df45d84203809a0784149820186f62c8a0cdc04d03c20a4c1b88ba081ff0134017877b156a28d45d5404d86ae00bc0f0829306f60df41b8877b04020a545308a73144224144848a0d13b629b40cd87a10a7a03fc45388a308122b2c320883b009a1a7c35080e5025e37fc36582bf04560e22100c1e105260dc41be837b167e30f46268943188d013638b83971076083c136812e805f03e44ea820104060c643de81e100fa082c0268edd24fa00bc141825f144d00be101820b00fa013476e831924fa4fcc0f080f9005e2eb44ee8035134203a407b84791edd082e1018201005e1c0c15282fb173e2ad4080802f156a03e45d6824515150136101804d06320802026c20b042a080c01a80f903c227740178bad04361c0c37a842f283a3dbc074849f099212e4544804c843703e40178215040600d44f18b0b01f2080c01a802f13c603e423c4215840600d407c927d27e607245d6820b042a11e44ba421583c2277407c81c9175a080c01a82770dea0f947b7850901d1082e18f8202840f10646bf8478840b11e400442038402080c113802f03c24dc43e18a4101f2277c50a4203840200bc0f093710f86290407c8cc10b762e845d88b231c662eaa100c0f91431075e06381d683f3446417890e082570c2c09589be83ef2cac57841f5997e32ec57a861518ed07ce008837d143103060a788d51759005e00b80c0811f005c047404b802e012a05ac017016907c600b82f880b7005c02d4097802e025a0f5c01706a1017600b805c83d3005c15041dd802e29120ebc0171279074e00b82c8839f005c36b41cd802e27e200cc0170031070e00b8944837f005c17141bb802e249a0dac017124506b600b86f6833f005c48e4197802e065a0ccc0170699059e00b88fe82af005c47d402d802e00b20a4c0170b3100962a4802481fb055c5e8863b1799034659e852681831eec49b408f923a030434686af0291021e12c8b5480eb031ca33405580ea270a022d3730439009ea518026803b00740228fb5004608240188055201600742e288012572107c66b8ffe80ab10d400e4045885e3fea00ecfb50046007410490011556051404382492016197402a83f5087211442b59007201a1cc4801401d829e008c800814501a2402a00dc14f175900462a180c703e6067c03e80c70b0e1d34063808f003a1fc40cf87b7008a024407e87970022006c447899c808b005c0638045085e09d49c8401d82ce090c00e4167833e01f200ec19f03320c943db886f0fe2031c0b385810d7206b4414893f0e4a25741f3801d07f506b63db886f018e023c0d6416783321edc43787f1033e031c0b3808f09a206b619283fb12b9067e06381eb13ee0666063804900fe381c5cd4191818e223a0c3c0c7051505d606382de82df19fc341820e82d31c3409085510a8d008e0b4842f2372008c0b4c14f160a474a0a2c0c71609008e21a91e90b4e10cc8f283c7004647ac12d816f257605a2011c0310866479401181fd062643da011d0f7086a47a42d38433078e008c01383f71385008e1e38023100a216c0a28e250f1a4782011c031004617140f8900882df00c4219841f086a47948e494ef23d105a60a290f682cf031c2c3415d9a06053a0a9cccd094e12cc84a41438e2e050a0a7c671018f031c21a814788760022099c1cf0ee20ff46c640c7826601f4063803508763f940484133818e00d41a540c7806a0d9c0848035018e1e6c21d8090818f031c01a83bb07ca4fcc27a83db24fa0bd423b939927e20b144af40c78c5a00d45878035029e1f7c0998477018d04ce9b98152818f00d40a787df0c5a29340998147002e031c95192b102ba1a640b385990be61fe40c393d9059d059e01a86470cea1edc5268133065e192c41e85b112a6507c176414f828e00d441e862d02a6173c03193731fca52cc50080bb029e11dc3fc84f1002e00d49598ad7264605c20a3c1692732051c01a8b0e828f04240b4803518ae4e840a99373028e28049518167050a00c4138416d88ee20ba0b4c1691a06054a0b4c07d006a18b44fd414789f6173c0b48fe50c8e13e42678477274200d40a3838c82d300d431381670c36084a0b3c035043a09845624147828e0a12026c23100990596219938a82c71f0c1be803504cd058637081fc82bf323428d8c7882b70e1c0e681fc82b303dc01d89291945055e28b8cf30c7614c4596413d95de3b6c5724139857a04f2071c65f1759021e338821f142e2eb2025c0e3144a0b3a019c0872732002440c808702ae097c8d890ff009608cc90080090882198c09c81ef2406167413490110066008c15a880110460adc0378afd06b60d7455680011639055e004890d009504e60048c5f175a0854808404b95b2002402585d510320022025d2010012021c0188c5f0f3601cc808913b0392012c5d686630cbe00d43e18a4121fe00cc0fb829d0bb628bc2aa877a81e71b7c5184087810e078409c9203006a0894a7c8158810f00c40ab8b310272)) (q (ReplayFast.packedGroup 6 0xd6000805101ee009c02380350096005c3da895700a6005c3da899307a6144413d40538f6a005c01389cf13c90146013800f0221012e008804f0002261400c8357002e11c4007804b0f660ac476d82fb030e0484295817316a9012e0008b4b005e003c238806f0002261400c8357002e009c0eb804b05f60484295804d0f5e3242026c47102e5012e142831b025a3242013c031004d011e007801702d1009e0178047002e003c02687b50ec61c8c57c804b00220ec400080270b6e065c028805b03d50146028850907ca2b62028c08501ee14fc3484027802e003c026812100320d5c0088b0507620bec09e80010f6a1bd4013889b00a20f9427680531dce0baa029c4cd00de013c76d8a6280a3226c2e34027802e003c026812106360bec00883b1000200641ab8ad9160a0ccc0078207283a009c02785091db601c2026c04b002200643da875100c2112c36c821d009a4dcc08280510011013622584d70309012e007801716d200441d88001003215444a38b05001e0d5c17d8333004e11e43298ad8808f00040078bf7147611c4023807b1521011e598801906ae005c0088375063a2fe45f581210f5e049429585eb038e4b12019c0e726a1009e07b81a51edd006600b80f5008e005c01a883116ae013400b8047006a095c3928001005e0c743b5883116ae4c243c487b5129a1c7c28681b1009602145828027137e24044c681e71146224439089250032014c0198ad9023e11e2029c9bf0a5611ec29f815f0012041414d835b00b1009e0138160809738ec956849b007a0172023c017001e014a00bc04b00fe011c00b808b264219a459a408b80960c74017407f809601fc28c8703126101fe05a804b805e1acc0258167008e01fc10f805b83b62b62025c00f002e1ed43b4807f008e00bc112805b15b1011e023804b077e1c8c37c87030d5a1ad471d8ccb093604ea025c6ad0d66067c06f84790f16011ca3c808b0011011e0238a5d008e1ab435980df0166163456c40478d661ad41e7801100021ad41b380f70126005c2428e3b0f5a27bc144800f0bda197c58040178d5a1acc00b804b014e1d2c3b087b5085611e40da8195077e1b64023408b8f6a0f043648c970115012e01780a70e961d843da804b032a0efc4128c9700a9012e053876101261ab435986b5000202cc07b81fd1352000435a88e30552012c1d892c4816b02d401740b9853a2882053c6b30d5a029c06f80b3005e2b6405ac3b102d5029e3b0874b090a029c3da83ae814f1d2c3da81950ec202d435981bb09ae1ab406d823d014e1b8a05ac0b50e961ed40ca83bf0eba1ad4000834f039e26fc0d28a42816b000435a80f6814f135c0ca8135047606ea049c6b501263224533807f05623292049c01100ed005e0638016811f0d8c0a1408b8d6602d2041c49f0105022606386fc8103003c54d40718ae6298a02cc3a1020d013621c84510ed5011e4e1805912dd006636c8197003216da019c03303ca2a4c2538188808314ec0898088801f003c01a81e1044a00d41b3400f808202042d88035008e01343e188cb12d21af434489e7134e003c0388225043a144c66c81ec801f01040408035008e01343e1857f001d020621a80c7160a011c01a877b0082145424f824909d607e44ad843b006501360638ad9018e011c04586350f8210b421884790102010401a804d27e6194c2b580cd02961a4427080848117020402380c7006a18d43e0808b043a076c0e1808f01f6051a047c1ef008e092406380cd0736042421d8661160a00d4019877b02a6256c0fc4081818e2862023c047005d01ce0d883490315013e5548a6c808f18cc3108035043a01040638073128e172405c81bf008e013c1688ad9008200d4a1f817d011d01ce3198621006a087402080c7010250fc0e9817f01720f0c0394081806a087402080811112022c21d804e8103011c040804f0117031c56c4081806a087402080c70ad64dcc2e780b91fba070c5428ad9006a08747f28b3b25be3944112404f818e01341024047806a271c1124041808e00bc01a8225006a08740238a5d0e1a031c02086db1676077c02784790102070c16f868f031a219a027c03500822cec02381b70e1a02043044041808e022c71d8035008e1c3450780c7086211e40db821d00ae4acc0208621006a087452e81e90e1a031c56c81db1982070c0df82610d1a0214051804f03fe27ba045c035036e087402b92b30e1a16c406380091fca173ca598ac50176116c2fa8021039a109406180a3034a27bc0424047818e011c01a80bd0c66022c049807d1425024e01a80c71676010456c408b806a1f7c045821d1676077c5538b970c42084a045c0350c42029c9f9800c810300d410e81df154e1a340e14073806a087406e80b90011013632980bb02e9012e4718d17053200aa007c43508820022006c02f03c201340388035001a27541928293082a1914321808b001e099c4f985b70126012a007c9d5009a0a4c038803503c2020403993df02f601f400886711c42003401780310d7e127c20f843301a203f4122800e811727540388035052610540f0804d036501ce4ea8071006a0a4c20a81e1009a00bc19281c905ce06ca006c071006a2d8c21781e1014601f421182cb13be01340388035087201f4039800d23ee03045d68bd3053a022c50d93150a62) (q (ReplayFast.packedGroup 6 0xbec0398091007d000e1ab8003003702241334009802e255a003c0c5009e00e400d8c99000e015c5368aef001200f402f8a71053a311a01ec057000e0bec3e18cbb007a2d4c01c8a6d28961bcc3de817f06e231fc0668c71053a04046238cc1044e04bc41f88410fca22343f780c3194600840ea806f19520f9447986d309d2022c05a912f022d00f62d68006807329b40d18aee803729b405580570c7a001c17d801b18fe00245208b530f8632ec41987a301a21c5c092839300720b6c16c8179066d00e638b8393044202bc42182d71bfd006e9b8803c800f001c004c05717560abc5364007800e015c536803d009e29c418e8c7101aa2bba003c007003629b40378aee800f035c00493ef000e27c4027400981ae032c033800900760a1401c80c681af015c536877b056200d402b8a6d15de01f403c80d198e20336538803c8197033424f80ca819b127c0b840cb82b225c402740c7804e32ec033800900ae26ac4d78a6d001e328c2848ca915de01f42b6810303de1f8444583c714b21e8c0e883c9132243948738db510aa0f442e986590c0a22c40b784e6818b00c45fb40c386561ccc5a98833017b04941eb40af833a035a04bc37d0031020e24f80f70dd2020c4718733012e02f415780ae817b127c07b86e9010624a429c835f11c61a54377829d0d9e00ac53880bc812f127c07b8733012d030657180e7169102f63078ae0812f1dec2ed80970106015200ec06d00fa0072043c08700ad010e02180548007000c09540878006021a05dc00303e902de00181f6816b000c1034077800601da059c0031949029e0018bac8137000c5fc409780062c02049c0030501024600180d88117000c0824089800602da042c0031629013e001804e80ff000c38d407b80061ca203ac00307d901ce0018a7a80e3000c39b406580062d52031c00318e501860018c8080bb000c624405b800629ba02cc00315e1015e0018cb680ab000c65f4053800626ca028c003136d012e0018cb08093000c135404583e60114023c0031431011600785511052387c35886b904ce00643e1931119b61954192817f0e4253140de82868047000c0114043856229ca01fc00315b100f60018988806f1a5413f402980062a42011cc4d14e60a7465f4011960a000e001807d029e000c0088987001900460248003065203e40a784770022090c0488fe5000600344c3864903c2084405088f1132a08d2008c2430022000c4fd81910122003476e898724fa4dcc031890d08264dd49588029021e025c0394011829e11dc21780911fca2572005caf514e601b45d8400399c6000c0a7804903de031c32b8433085e002c0518515008e2064098898f00aa271402581508017000c07b814f008e3cfc1248219085e031c52c843300060124008802303de195c40c8515102e263c4e28151009600dc88a80550f0a1ff412f86bf2282002c8b44003829e01240088191007a010c0228225043e0bec001841f086610bc0ae808913ee00fc04d8052808b198401ec047007a4ab40a7842f009227dc0448191018e373c1b38e3b0a26206402b8cd9007e174402c84bb171216dc0a480a30362107c09c836e807b011c1b3814f0092011c01e808900b600c401f84331c7627dc24f8191004607bc0638657085e028c0c0898f05ba138c4e2804500a2012c03291b480b705b40a7403d832200f495688190359011e0a7842f029e11dc112814f0092107c21989f7011200440c882fb007e0284051809b008e014e76e813314ee144c38882910a5e2af40ab8aa105321a9428381f108f631840298893168501665c7851280a71f5454f4051883e0592011cce30486008a025c25d0e860bfa023cfe5043d008e01f81ef018e195c124814f0146107c52c8023243647ec88285e7258624d44639017100e4fbc88a90888047053c21980a3014209240f780c7004644ac930895b095e12b425090b124ca0aec92c4023818e29640a7841f0866092432b80471e4e4b0c308923522c21d0c12f8022808f09240f788c7100e1714023815d043233b2023c14f086607bc12488c7100e1714462885b0146087c9f780470ad2239a023c49f24ae394c318403f829e11840b5898100ea00fa022c031042d0026023801b232a4374104800f232e197c025814f175a087401886dd00120a1495a856b008a00ec272911510024ae43fe887d0076464406591970cbe437401889b50c2238d42be87330dd2120c24f86bf0e75012e8ca800f232e437410480310dba03b401d911510024ae466b841f2319011e0db801b80363fbc023842f1fd5006e23081451ff23fdc32e82251bc2006a023c047001e3fe2023cfb3008e007412e836d078e0142023c0531f66012c7fa8603078e127426f80471bc2256c2508211050a15ac7f8404b878e012a029c3c700623ecc7f5803b00960c4c7fa40519fd601440258ff480a3127c25784a10076046c7f8404b9fee3fac21983f91fdd011e0488ff70392088c0714035806a012c023814e80972b94531806f0095011e23b8c86806b298c1258ad91522323c023890b12f215c402588a3190e224496f8cc1044e00d40858b4a806b31e4648890b12f2323c53189c9192a00d43bd840107a250746bf81a9080a3234298851c8097323c023890b12f215c445487d714c602ac062404794c61eac3d2877b192a) (ReplayFast.packedGroup 6 0x5e5388708801700c451d82b10005000600081e10062005c0008bd900162cc40038025006a152c9898a710ef62ff41068be8804b000c0188001056228ea011d38d0eb500060518003000200d40058028800300943bd802f0146002c00b8b3f26e22d2401880250ef6008c5ac8717000e2a94000800314424c34453888d0fca06ac3798a71063a0d5c5a3930f02021a741ee84ab12c2034c5a74025800e002c0518aa50002000c510930d114e237400b8b3f00220abc5918a71168e2aec12883070a16072c5ac869d0102093a000c00b000e14ac29c852d000200ac01280a316b100ae000800b000600d4051802985622882000c0070a72002c0188b3100022ff2012c6690e4600045a84017802e09a40428003001602e400180250ef6001c14b829d035e28ac5068a4111b2069c17d831714e6413452f40258006002c00387af002200c400e8a3b14420dec04f8a0d0de6063c17d8a5f048a2f5a011c019012e0dfc598400b80461dec0058269002e009404b8084804b002c001829d004a001c29d81a10006004484388a50fda04fc24f803714e50096011877b0016005c0018031004a28ec1b886f3004f0a5c51540258016007614e8002802f09a401f400b800e068400180110a76421c4578851001e005c00580350372214c158802900370074021400b802e002c0188a3b00461dec09f849f000e000c3d782c315820c7408e806d1701002e00d801700461dec0038003002214ec3d7809726e2009418c831d004e039c08e91f51596002c1b18c6a804f001c0088af51c662b8a012c13f093e008c3bd801b01ee4dc404b8017000e068400180110a76421c45287ed126200ec1ab80c1279e00ca00dc0230ef600c45ec80970049005e17d802b002e006c01a8003093e0ac409f80f705f6238c3ad815b0072011a00dc2fb002e008c3bd80070342000c008853b210e22943f6813f093e006c9b8893106ae00cc013803794c2238c4eb4033990a00cc57a4027804e29c4011877b05f6006c498835726e2001c0d08003002214ec84388a310761ebc01b8a4915c22b8c5738395024a1c5ca2e863d051d00de011877b05f6006c498835726e2001c0d08003002214ec84388a50fda330411389c900822b8a013c0230ef60bec00d893106ae4dc400b8037004e2ec201bc07d0305009e00381a10006004429d9087114a1fb455a80bd1741006e17d801b06ae00c451d800714922b0200dc02312621dea00bc0230ef6001c0d08003002214ec84388a3112200c400780190f6a009c00b80090e16006c04b837517ea2fcc47b8bea8037001c0d08003002214ec84388a31122003c01a82b10052006c5358a6911ee2982015c0230ef600c45ec8025012e00fa012cc4d0006004400381a10a76421c52880230ef6127c45287ed00622f641588035005e04fc37983710056275c61e4023807a00dc17d86e9027e008c56f86e9093e000c3e186bf010629ca011c04b007a00dc17d80250dd2001c0d08003002214ec84388a511a604fc24f82b1006a1f0c35f804f0106008a027ca7126e231dc0478c6a809700f401b82fb000e1ba40d08003002214ec84388a511a604fc023800d0f864dc416682af1762023c5d0403d806e00940188be903c200c4374808514e23b5201bc025000600c401b8a3b17d20ac401a81e114e2021201bc037007a001c0018011027e0234374849f0d7e012c001403d806e00940018011000e1f0c01e82af011a01fc55a8a7115c100f6012800700061ebc52f8a0d062e091408e4037800e068400180110a76421c4578851001e00d401b8a3f0562007201bc011000e06e40214025800e068400180110a76421c45388dd027e1ebc012803d00a200dc6cf82fb009d014600180070342004429d9087114e237409f849f0d9e0b4c37480f7060a0c941b9803b0bba03a2027c6e9093e000c00880070f86247c35f804b81062bd201ec0070342000c008853b210e229c46e8037000e000c3d78031183e2b0201bc5db0005009600386e90342000c008853b210e22bc42888a711ba003c01a844706020ac40148037003b006c1ad8a608007004400180350062026c003803d00aa015c00e804b0de600943bd404b86e20dec0308e3300c9009600380310136000c01a803d00b23d5c45487d7004a021c0278007000600d4018809b007a015402b801d00b2016c012808700ca3d5c45287ed03de014403580690af6237c711804b022a0394091813703820ae441b8063062e436a012c007000600d4018809b007a015402b801d00b23d5c4538835115e1e9402d81ab00a6014409f8a4105f60c5c3bb8063016e02cc1ca810105c202fc0358069004a16f412680c9009604a42dc401d80b6029c006937100c238cc032837b003a016202bc003006a0d5c02e877b00ae016202ec6f3005d015e02d806f000e3d5c45487d70062026c01e8055000600d402d804f00f6290417d805721a9013e02d937100ba02a44c5403d800600d4003805b035600c404d87c3012e000417d877b00b201943d58f57114e22a445787e50fae00f402793b300af05dc4c5404f80b602fc03680a7062e018c04c814105a900f600080650062026c001803500b2025c3bd837d000e024c2bd89e90095006e1bb801a807302249c64003800e0e8402d80310136003c15580a70072000c76d40398742)))) (q (q (ReplayFast.packedGroup 5 0x40038b4d0a6214f46508017194d00ae17d800f001200c41338227001614ac05193710006004401586391052194c0388013006e1dec1578a1514e2000c00880071eae229c46e81ab159201bc3f4873d017500de007800904ce089c9b880110de6072450a402b80620174004800f0062099c11b800b0a5600ac019876b049e0c940f181dc80571dec17d80090016028c0778006802f1c8c334400b8006005c00493710056002c01b80a314a500de15780028057002c000807500120114005c00b000629c400b400b80120004007800b18de00ac63b8031012e1f0c192803386fa4c440bf8cdb1c3e1c7c35c89168063005c001402b801600ac5a3802f81460022015c0070006002c00482b1006a4dc43328c6a8017000c0058017856200d2005c0090016005c0148097064a1f0a014c003004b0abc5d840178012002c3158003002e0abc5914017801600249b880070006005c1578ba0802f4c3445287ed03560532002c0052359002e0049371000e000c98688a50fda229c41a81ab0002004400b800b004a1dec3de83b113ba512c03b831d02fe00840ea80290da632b45a7854f18f900a60049371000e06ac001930d114e20d445287ed002e002c012877b076227740008077063a512c0bf87bd004207540148cad169e199463e4029800e000c98688a7106a005c0049371035622943f6800b004a1dec1d889dd0de60d5c014810105ca223400889610056321453a8b588057033c0038003261a229446988a710ca228c00087af002200ac5a4946504e601bc4cd86070cb21f6c201402b800e06ac00187af009900a60038003261a22943f681ab15c62bd40a68aa4804b07640048011000e003c8d68025035e0dec5208dcd04ce0bec3628279289a02740cc8aea804b004400086e90fd600249b88ab703b6003c55d814d0eda0df43dc8163046e07743b584390611002e00b800700064c34451800b078a1dea005c3950022001c36791ad0015005e0e583c503960e540038003261a228c134800100221dec3678005001700249f993710002001c00187af001e2b8c5748ae70c7a09cc1078af50e3a0df412788e915d900163678395261a229446988a711ba20d43f288a30f5e0c1c66e8c1723ea025460f867d019201ac2ec8d811022203c3ee88c9105a03ac35482c1000a385a004c03114762b040378031000628ec00482af1702002c01a8011053a12d45388bd8801300c40038a3b0006002400887af002e2cc40058035158206ac0f0939f0de500260048017801600d4008803103c20124042854b002d00260058035002200c4003800f166203c429887b917ea00240f08049010a) (ReplayFast.packedGroup 4 0xdf43bd8ad5055e3d5c5c988a70326237461d8005012a14ac0aa40138026002c006401380160024003800300261dec4ee86f306e2007459f86651879004e004800b000e06ac00180110026290400b8f57123e22943f6829d18762cfc29e801f029a30f200fc009001e0dc413383af047200563c088c1002a02840164017801601fa009c00b062e01fc00480170146004a00bc003000e14f414e8005801600040018011000e001461d40138016000c14e8b3e801700240038003001600c4051802b06fa005c00f853d004229c418e8b470ef601e400940218012002c018801f000e14f401580370005007e018802b00120df400180250012002c01880a300560df45ac9371190a04941c98017000e06ac0088a71063a31dc3bd801302023d5ca1188a3017e098a00bc031001200ac1be800b001e14ac05180170022001c00f8b590a6232d40148a71004231dc3bd891f15e900a6018800900560df4014801f80620024015800b0006001c29e801f006f0abc100401f801e0024005852b0062028c00f80070a7a00ac1be8017002229c45a380210ef6247c0094021a89605ec0bf92910042435c48b402b801600c400780090146005c9b880030022001c133822700561f0c498840d00261dec0e582af235a28545388c770a7a2aea00bc52b0012)) (q (ReplayFast.packedGroup 3 0x560028009006a0004533801314e600340078032801b00140098a730012283400380030f5e00440178a210002299c4f48a6b129222bc093800b0ef60684528800d0326297c8d6826f05a9004e005877b000e00140178a21121200240018011001e38cc530937106e2294414b8a2b04ce08e4506811914be0c5c00a83ae8017001c002802f144200240018011001629cc7198a61002600d49b883710de6009c5284013800a004400383a10372011c01f808905f6008a005c005005e28840008a6700120044003800f012e00640e2803506ae29ac05288b6800b002c01f801d0026002c00480030022001c0078c4d012e) (q (ReplayFast.packedGroup 2 0x1c002802f1442068400480030022003c3e688af10a21a1400d87b0801700041d0800b000a2b7a000c00700061ebc0088005005e288400480350002299c0098a7313d229ac4a488a3112220ec298837d00161dec0d0800f0f86099c50682fb044e00349b88a610e3a146c19d8015145603fc2ee80ad0161) (ReplayFast.packedGroup 0 0x580010742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30936 : (runProg 6 (evenMask 217) (s30936,get4 s30936 0) p30936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h72 h76 h82 h88 h90 h100 h102 h112 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z6832,(R u1 Z3 1)⟩,⟨Z979,(R Z4720 u112 112),(R Z7751 u116 116),Z979⟩,⟨(R (R u36 Z1843 36) u44 44),Z5344,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2750,Z6255,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3701,Z7130,Z194⟩,⟨(R Z1176 u88 88),(R (R Z4855 u72 72) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,(R (R Z5529 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u49 Z2927 49),(R Z6476 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3988 u72 72),(R (R Z7252 u44 44) u82 82),(R u15 Z518 15)⟩,⟨Z1401,(R Z5006 u76 76),Z1401,Z1401⟩,⟨Z2237,(R Z5853 u112 112),Z2237,Z2237⟩,⟨Z3110,Z6595,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z745 79),Z4303,Z7636,(R u79 Z745 79)⟩,⟨Z1546,(R (R Z5194 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2525 113),Z6138,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z6694,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,Z6852,(R u65 Z27 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z7779 u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u102 Z1956 102),Z5395,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2789 102),Z6302,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3756,(R Z7160 u116 116),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1194 24),(R Z4902 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2141,(R (R Z5567 u26 26) u90 90),Z2141,Z2141⟩,⟨Z2976,Z6519,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7283 u44 44) u82 82),(R u15 Z619 15)⟩,⟨(R Z1442 u90 90),Z5058,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6624,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4392 u26 26) u90 90),(R Z7662 u44 44),(R u15 Z762 15)⟩,⟨Z1606,(R (R Z5223 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z6163,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6737,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z6881 u116 116),(R u65 Z65 65)⟩,⟨Z1071,(R Z4788 u72 72),(R Z7825 u44 44),Z1071⟩,⟨Z1977,(R (R Z5423 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6343,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z363 24),Z3813,(R (R Z7185 u82 82) u116 116),(R u24 Z363 24)⟩,⟨(R Z1260 u26 26),(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2169,(R (R Z5586 u26 26) u90 90),Z2169,Z2169⟩,⟨(R Z3015 u90 90),Z6547,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z677,Z4130,(R Z7391 u44 44),Z677⟩,⟨Z1480,Z5091,Z1480,Z1480⟩,⟨(R Z2369 u38 38),Z5999,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,Z6647,Z3196,Z3196⟩⟩,⟨⟨(R Z885 u26 26),Z4440,(R Z7700 u44 44),(R Z885 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5267,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6194 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R Z3316 u112 112),(R (R Z6761 u82 82) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7111,(R u65 Z129 65)⟩,⟨Z1111,(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z7849 u116 116),Z1111⟩,⟨Z2030,(R Z5499 u112 112),Z2030,Z2030⟩,⟨(R u24 Z2874 24),(R Z6432 u44 44),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z455,Z3863,(R Z7231 u82 82),Z455⟩,⟨Z1364,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1364,Z1364⟩,⟨Z2187,Z5751,Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z6568,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4244,(R Z7465 u116 116),(R u70 Z715 70)⟩,⟨Z1509,Z5147,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3222,Z6668,Z3222,Z3222⟩⟩,⟨⟨Z960,(R Z4634 u112 112),(R (R Z7724 u44 44) u116 116),Z960⟩,⟨Z1811,(R Z5323 u112 112),Z1811,Z1811⟩,⟨(R u36 Z2667 36),(R Z6218 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3432,(R Z6788 u44 44),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z6836 u116 116),(R u1 Z7 1)⟩,⟨(R u24 Z983 24),(R (R Z4735 u72 72) u76 76),Z7755,(R u24 Z983 24)⟩,⟨(R Z1893 u38 38),Z5349,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,Z6268,Z2768,Z2768⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3710,(R Z7134 u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1181,(R (R Z4879 u72 72) u112 112),Z1181,Z1181⟩,⟨Z2110,(R (R Z5535 u26 26) u90 90),Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z6484 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z3995 u26 26) u72 72) u90 90),(R Z7258 u82 82),(R u79 Z551 79)⟩,⟨Z1411,(R Z5011 u76 76),Z1411,Z1411⟩,⟨Z2271,(R Z5864 u112 112),Z2271,Z2271⟩,⟨(R Z3119 u116 116),Z6603,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4315 u26 26) u90 90),Z7642,(R u79 Z749 79)⟩,⟨Z1550,Z5201,Z1550,Z1550⟩,⟨(R u113 Z2530 113),Z6146,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z6863,(R u65 Z31 65)⟩,⟨Z1025,(R Z4769 u72 72),(R (R Z7788 u44 44) u116 116),Z1025⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5402,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u102 Z2793 102),Z6314,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,(R Z7165 u44 44),(R u15 Z308 15)⟩,⟨(R u24 Z1198 24),(R Z4916 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2145,(R (R (R Z5573 u26 26) u90 90) u112 112),Z2145,Z2145⟩,⟨(R Z2990 u26 26),Z6530,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4080 u76 76),(R Z7288 u82 82),(R u15 Z633 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5069 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2347,(R Z5964 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6631,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4404 u26 26) u90 90),(R (R Z7679 u44 44) u116 116),(R u15 Z766 15)⟩,⟨Z1644,(R (R Z5229 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u49 Z2548 49),Z6168,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z6744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7048 u44 44) u82 82),Z88⟩,⟨Z1076,(R (R Z4795 u72 72) u112 112),(R Z7830 u116 116),Z1076⟩,⟨Z2004,(R (R Z5428 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6402,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R Z7193 u82 82),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z4946 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2173,Z5688,Z2173,Z2173⟩,⟨(R u63 Z3019 63),(R Z6552 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4174 u112 112),Z7434,(R Z693 u6 6)⟩,⟨Z1490,(R (R Z5103 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2381,Z6007,Z2381,Z2381⟩,⟨Z3208,Z6652,Z3208,Z3208⟩⟩,⟨⟨(R Z889 u26 26),Z4464,(R Z7709 u116 116),(R Z889 u26 26)⟩,⟨(R Z1737 u38 38),(R Z5294 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6199 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,Z6768,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3661,Z7117,Z146⟩,⟨Z1129,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1129,Z1129⟩,⟨Z2038,Z5507,Z2038,Z2038⟩,⟨Z2880,(R Z6440 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R Z483 u26 26),Z3875,(R Z7238 u82 82),(R Z483 u26 26)⟩,⟨Z1371,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1371,Z1371⟩,⟨(R Z2212 u44 44),(R Z5824 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z6575,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z726 15),Z4264,(R Z7482 u44 44),(R u15 Z726 15)⟩,⟨Z1516,(R Z5174 u112 112),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3227,(R Z6674 u44 44),Z3227,Z3227⟩⟩,⟨⟨Z966,Z4652,(R Z7730 u116 116),Z966⟩,⟨(R Z1815 u100 100),(R (R Z5327 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3437,Z6817,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z6841,(R u65 Z19 65)⟩,⟨(R u24 Z987 24),(R (R Z4740 u72 72) u76 76),(R (R Z7760 u44 44) u116 116),(R u24 Z987 24)⟩,⟨(R u102 Z1899 102),Z5361,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),(R Z6276 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7142 u116 116),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R Z4886 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2121,(R (R Z5539 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6495,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4018 u72 72),(R Z7263 u82 82),(R Z562 u76 76)⟩,⟨(R Z1416 u26 26),(R Z5049 u76 76),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5870 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3123 u116 116),(R Z6611 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z753 79),Z4327,Z7646,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5207,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6152 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R Z6704 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z6868,(R u1 Z37 1)⟩,⟨Z1048,(R Z4773 u72 72),(R Z7795 u116 116),Z1048⟩,⟨(R u102 Z1964 102),(R Z5412 u112 112),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2797,(R Z6330 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R Z7170 u116 116),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R Z4921 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2155,(R (R Z5578 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2997,Z6536,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z647 79),(R Z4104 u76 76),(R Z7304 u116 116),(R u79 Z647 79)⟩,⟨Z1465,(R (R Z5074 u26 26) u90 90),Z1465,Z1465⟩,⟨Z2352,Z5983,Z2352,Z2352⟩,⟨Z3175,(R Z6636 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z4408 u26 26) u90 90) u112 112),Z7690,(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1655,(R (R Z5234 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2572 113),(R Z6174 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R Z6749 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7058,(R u1 Z104 1)⟩,⟨Z1081,(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z7835 u44 44),Z1081⟩,⟨Z2015,Z5440,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6414,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R (R Z7199 u82 82) u116 116),(R u65 Z434 65)⟩,⟨Z1287,(R Z4950 u76 76),Z1287,Z1287⟩,⟨Z2177,(R Z5728 u112 112),Z2177,Z2177⟩,⟨(R u63 Z3036 63),(R Z6558 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4198 u26 26) u90 90),Z7443,(R Z697 u6 6)⟩,⟨Z1496,(R (R Z5110 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u102 Z2391 102),Z6016,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3213,Z6658,Z3213,Z3213⟩⟩,⟨⟨Z939,(R Z4500 u112 112),Z7714,Z939⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R Z2645 u116 116),(R Z6207 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3327,Z6775,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3668,Z7121,(R u36 Z160 36)⟩,⟨(R u24 Z1136 24),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u36 Z2048 36),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6454,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z503,Z3883,(R Z7242 u82 82),Z503⟩,⟨Z1388,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1388,Z1388⟩,⟨Z2219,(R Z5834 u112 112),Z2219,Z2219⟩,⟨(R Z3094 u44 44),(R Z6583 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z731 15),Z4288,Z7604,(R u15 Z731 15)⟩,⟨Z1528,Z5185,Z1528,Z1528⟩,⟨(R Z2479 u44 44),Z6122,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3233 63),(R Z6682 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u24 Z971 24),Z4664,(R Z7736 u44 44),(R u24 Z971 24)⟩,⟨(R u36 Z1822 36),(R (R Z5333 u26 26) u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6230 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z6846,(R u65 Z23 65)⟩,⟨Z1004,(R (R Z4750 u72 72) u76 76),Z7765,Z1004⟩,⟨(R u102 Z1951 102),Z5370,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2782 102),Z6287,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3742,Z7156,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1190 24),(R Z4897 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2133,(R (R (R Z5562 u26 26) u90 90) u112 112),Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6510,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4038 u72 72),(R (R Z7275 u82 82) u116 116),(R Z588 u44 44)⟩,⟨Z1427,(R (R Z5053 u76 76) u112 112),Z1427,Z1427⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6618 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z758,(R (R Z4374 u26 26) u90 90),Z7651,Z758⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5218 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6158 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6710,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R (R Z6875 u44 44) u116 116),(R u1 Z44 1)⟩,⟨Z1057,(R Z4784 u72 72),Z7821,Z1057⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5416,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7177 u82 82),(R u79 Z344 79)⟩,⟨Z1235,(R Z4926 u76 76),Z1235,Z1235⟩,⟨Z2164,(R (R (R Z5582 u26 26) u90 90) u112 112),Z2164,Z2164⟩,⟨Z3008,Z6542,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),(R Z4116 u76 76),(R Z7350 u116 116),(R u79 Z659 79)⟩,⟨Z1471,Z5085,Z1471,Z1471⟩,⟨Z2360,Z5992,Z2360,Z2360⟩,⟨Z3188,(R Z6642 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4412 u26 26) u90 90),(R Z7694 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6188 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3294 127),(R Z6755 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7106,(R u65 Z118 65)⟩,⟨(R u24 Z1089 24),(R Z4810 u72 72),(R Z7840 u116 116),(R u24 Z1089 24)⟩,⟨Z2025,Z5462,Z2025,Z2025⟩,⟨Z2860,Z6426,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R Z7226 u82 82),(R u65 Z446 65)⟩,⟨Z1345,(R Z4955 u76 76),Z1345,Z1345⟩,⟨Z2183,Z5746,Z2183,Z2183⟩,⟨(R u127 Z3050 127),Z6563,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4224,Z7451,(R u70 Z708 70)⟩,⟨Z1502,(R (R Z5114 u26 26) u90 90),Z1502,Z1502⟩,⟨(R Z2397 u112 112),Z6023,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3218,(R Z6663 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z949,Z4548,Z7719,Z949⟩,⟨Z1791,(R (R Z5313 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2658,(R Z6212 u82 82),Z2658,Z2658⟩,⟨Z3412,Z6781,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3684,(R Z7125 u116 116),(R (R Z190 u72 72) u100 100)⟩,⟨Z1167,(R Z4835 u72 72),Z1167,Z1167⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5521 u26 26) u90 90),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2912,Z6460,Z2912,Z2912⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z3976 u72 72) u76 76),(R Z7246 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1393,(R Z4989 u76 76),Z1393,Z1393⟩,⟨Z2229,Z5846,Z2229,Z2229⟩,⟨Z3100,(R Z6590 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z741 15),(R Z4298 u112 112),(R Z7626 u44 44),(R u15 Z741 15)⟩,⟨Z1536,(R Z5189 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6132,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R Z6688 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u24 Z975 24),(R Z4696 u112 112),Z7740,(R u24 Z975 24)⟩,⟨(R u36 Z1830 36),(R (R Z5337 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),Z6244,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,Z6827,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z6833,(R u1 Z4 1)⟩,⟨Z980,Z4732,Z7752,Z980⟩,⟨(R (R u36 Z1844 36) u44 44),Z5345,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2753,Z6256,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z206 1),Z3703,Z7131,(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),(R Z4856 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,(R (R Z5530 u26 26) u90 90),Z2107,Z2107⟩,⟨(R u49 Z2929 49),Z6478,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3992 u72 72),(R Z7253 u82 82),(R u15 Z519 15)⟩,⟨Z1402,(R (R Z5008 u76 76) u112 112),Z1402,Z1402⟩,⟨Z2238,(R Z5857 u112 112),Z2238,Z2238⟩,⟨Z3113,Z6599,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z746 79),Z4312,(R Z7638 u44 44),(R u79 Z746 79)⟩,⟨(R Z1547 u90 90),Z5195,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z6695,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z6853 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4757 u72 72),Z7780,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5398,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2790,Z6306,Z2790,Z2790⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3758,Z7162,(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1195 24),(R Z4905 u76 76),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2142,(R (R (R Z5568 u26 26) u90 90) u112 112),Z2142,Z2142⟩,⟨Z2977,(R Z6523 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z620 15),(R Z4072 u76 76),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u15 Z620 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5059 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6626,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4396 u26 26) u90 90),(R Z7668 u44 44),(R u15 Z763 15)⟩,⟨(R u24 Z1617 24),(R (R Z5224 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2545 49),Z6164,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z6738,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3596,(R Z6882 u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1072,(R Z4791 u72 72),(R Z7826 u44 44),Z1072⟩,⟨Z1978,(R (R Z5424 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6346,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3814,(R Z7186 u82 82),(R u24 Z372 24)⟩,⟨Z1273,(R Z4939 u76 76),Z1273,Z1273⟩,⟨Z2170,Z5605,Z2170,Z2170⟩,⟨(R Z3016 u90 90),Z6548,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z678,Z4132,(R Z7392 u116 116),Z678⟩,⟨Z1481,(R Z5098 u112 112),Z1481,Z1481⟩,⟨(R Z2370 u38 38),Z6002,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z6648,Z3197,Z3197⟩⟩,⟨⟨(R Z886 u26 26),Z4444,(R Z7702 u116 116),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5285,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6195 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3317,(R Z6762 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7112,(R u65 Z130 65)⟩,⟨(R u70 Z1112 70),(R (R (R Z4815 u26 26) u72 72) u90 90),(R Z7850 u116 116),(R u70 Z1112 70)⟩,⟨(R u36 Z2035 36),(R Z5503 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u24 Z2875 24),Z6434,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z459,Z3866,(R (R Z7233 u44 44) u82 82),Z459⟩,⟨Z1366,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1366,Z1366⟩,⟨Z2188,Z5818,Z2188,Z2188⟩,⟨(R u127 Z3062 127),Z6570,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z716,Z4252,(R Z7471 u116 116),Z716⟩,⟨Z1510,Z5167,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6670,Z3224,Z3224⟩⟩,⟨⟨Z961,(R Z4636 u112 112),(R Z7726 u44 44),Z961⟩,⟨(R Z1812 u100 100),Z5324,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2669,(R Z6219 u82 82),Z2669,Z2669⟩,⟨Z3433,(R Z6790 u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z6837,(R u1 Z8 1)⟩,⟨Z984,(R (R Z4736 u72 72) u76 76),(R Z7756 u116 116),Z984⟩,⟨(R Z1894 u38 38),Z5350,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),Z6270,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3716,Z7136,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1183 24),(R Z4880 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2112,(R (R Z5536 u26 26) u90 90),Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6486,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7260 u44 44) u82 82),(R u79 Z555 79)⟩,⟨Z1412,(R (R Z5032 u76 76) u112 112),Z1412,Z1412⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5865 u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3120,Z6604,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4316 u26 26) u90 90),Z7643,(R u79 Z750 79)⟩,⟨(R Z1551 u90 90),(R Z5204 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6700,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R Z6864 u44 44),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z4770 u26 26) u72 72) u90 90),(R Z7789 u44 44),Z1038⟩,⟨(R u102 Z1961 102),(R Z5404 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2794,Z6318,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R Z7166 u44 44),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),(R (R Z4917 u76 76) u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2146,(R (R Z5574 u26 26) u90 90),Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z6531,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4092 u76 76),(R (R Z7290 u82 82) u116 116),(R u15 Z634 15)⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2348,Z5966,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6632,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4405 u26 26) u90 90) u112 112),(R Z7680 u44 44),(R u15 Z767 15)⟩,⟨Z1645,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1645,Z1645⟩,⟨(R u49 Z2549 49),(R Z6170 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z6745 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R Z7050 u82 82) u116 116),(R u1 Z91 1)⟩,⟨(R u24 Z1077 24),(R Z4796 u72 72),(R Z7831 u116 116),(R u24 Z1077 24)⟩,⟨Z2006,(R (R Z5429 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6410,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R Z7195 u82 82),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R Z4947 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2174,(R Z5694 u112 112),Z2174,Z2174⟩,⟨(R u63 Z3023 63),Z6554,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z694,Z4190,Z7437,Z694⟩,⟨Z1491,(R (R Z5104 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u102 Z2382 102),(R Z6011 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3209,(R Z6654 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z917,Z4484,Z7711,Z917⟩,⟨(R u102 Z1755 102),Z5297,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),(R Z6200 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z6769,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z7118,Z152⟩,⟨(R u24 Z1130 24),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2039,(R (R Z5509 u26 26) u90 90),Z2039,Z2039⟩,⟨Z2899,Z6442,Z2899,Z2899⟩⟩,⟨⟨(R Z484 u26 26),Z3879,(R Z7239 u82 82),(R Z484 u26 26)⟩,⟨Z1375,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1375,Z1375⟩,⟨(R Z2214 u44 44),(R Z5828 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3082,Z6576,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z727 15),Z4282,(R Z7486 u116 116),(R u15 Z727 15)⟩,⟨Z1520,Z5177,Z1520,Z1520⟩,⟨(R Z2476 u44 44),Z6112,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3228,(R Z6675 u44 44),Z3228,Z3228⟩⟩,⟨⟨Z967,Z4656,(R Z7731 u116 116),Z967⟩,⟨Z1817,(R (R Z5328 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3451,Z6819,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z6843 u44 44),(R u65 Z20 65)⟩,⟨(R u24 Z988 24),(R (R (R Z4747 u72 72) u76 76) u112 112),(R Z7761 u44 44),(R u24 Z988 24)⟩,⟨(R u102 Z1900 102),Z5365,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2778 u38 38),(R Z6282 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7144,(R u65 Z237 65)⟩,⟨(R u24 Z1187 24),(R Z4888 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2125,(R (R Z5540 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6496,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z568,(R Z4020 u72 72),(R Z7268 u82 82),Z568⟩,⟨(R Z1418 u26 26),(R Z5050 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5871 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3126 63),(R Z6612 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4328,(R Z7647 u44 44),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5208 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6154,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),(R Z6706 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z6870,(R u1 Z38 1)⟩,⟨Z1051,(R (R Z4780 u72 72) u112 112),(R Z7800 u116 116),Z1051⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z5413 u112 112),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u102 Z2798 102),(R Z6331 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R Z7171 u116 116),(R u79 Z340 79)⟩,⟨(R u24 Z1203 24),(R Z4922 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,(R (R Z5579 u26 26) u90 90),Z2156,Z2156⟩,⟨Z3002,Z6538,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4106 u76 76) u112 112),Z7331,(R u79 Z648 79)⟩,⟨Z1466,Z5075,Z1466,Z1466⟩,⟨Z2354,Z5984,Z2354,Z2354⟩,⟨Z3177,Z6638,Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4409 u26 26) u90 90),Z7691,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),Z5236,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2573 113),(R Z6182 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),(R Z6752 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7059,(R u65 Z115 65)⟩,⟨Z1083,(R Z4800 u72 72),(R Z7836 u44 44),Z1083⟩,⟨Z2016,Z5456,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6416,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R Z7200 u82 82),(R u65 Z437 65)⟩,⟨Z1341,(R Z4951 u76 76),Z1341,Z1341⟩,⟨Z2178,Z5735,Z2178,Z2178⟩,⟨(R u63 Z3037 63),(R Z6559 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4200 u26 26) u90 90),Z7444,(R u70 Z702 70)⟩,⟨Z1497,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1497,Z1497⟩,⟨(R u102 Z2392 102),(R Z6018 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3214,Z6659,Z3214,Z3214⟩⟩,⟨⟨Z940,(R Z4538 u112 112),(R Z7715 u116 116),Z940⟩,⟨(R u36 Z1770 36),(R Z5307 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2653 36),(R Z6208 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3392,(R Z6776 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3670,Z7122,(R u36 Z161 36)⟩,⟨Z1141,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1141,Z1141⟩,⟨(R u36 Z2049 36),(R (R Z5518 u26 26) u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2909 u88 88),Z6455,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3884,(R (R Z7243 u44 44) u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1389,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1389,Z1389⟩,⟨Z2223,Z5836,Z2223,Z2223⟩,⟨(R Z3095 u44 44),(R Z6584 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4290,Z7611,(R u15 Z732 15)⟩,⟨Z1529,Z5186,Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6126,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R Z6683 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z972,(R Z4678 u112 112),Z7737,Z972⟩,⟨(R u36 Z1824 36),(R (R Z5334 u26 26) u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2732 113),(R Z6231 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,(R Z6824 u44 44),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z6847,(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4751 u72 72),(R Z7766 u116 116),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1952 102),Z5371,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2783,Z6290,Z2783,Z2783⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3745,Z7157,(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1191 24),(R (R Z4898 u72 72) u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2134,(R (R Z5563 u26 26) u90 90),Z2134,Z2134⟩,⟨Z2961,Z6512,Z2961,Z2961⟩⟩,⟨⟨(R Z590 u44 44),(R Z4056 u76 76),(R Z7276 u82 82),(R Z590 u44 44)⟩,⟨Z1429,(R Z5054 u76 76),Z1429,Z1429⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R Z6619 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4376 u26 26) u90 90),Z7653,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5219,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z6159 u116 116),Z2541,Z2541⟩,⟨(R u127 Z3262 127),Z6711,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z6876 u44 44),(R u1 Z45 1)⟩,⟨Z1058,(R (R (R Z4785 u26 26) u72 72) u90 90),Z7822,Z1058⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5418 u26 26) u90 90),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u63 Z2811 63),(R Z6338 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R Z7181 u82 82),(R u79 Z346 79)⟩,⟨Z1248,(R Z4932 u76 76),Z1248,Z1248⟩,⟨Z2165,(R (R (R Z5583 u26 26) u90 90) u112 112),Z2165,Z2165⟩,⟨Z3012,Z6543,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z660 79),(R Z4120 u76 76),Z7355,(R u79 Z660 79)⟩,⟨Z1473,Z5086,Z1473,Z1473⟩,⟨Z2361,Z5994,Z2361,Z2361⟩,⟨Z3191,(R Z6643 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4418 u26 26) u90 90),Z7695,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5264 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6189 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),(R Z6757 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7108,(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),(R Z4811 u72 72),(R (R Z7843 u44 44) u116 116),(R u24 Z1091 24)⟩,⟨Z2027,Z5463,Z2027,Z2027⟩,⟨Z2870,Z6428,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R Z7227 u82 82),(R u65 Z449 65)⟩,⟨Z1351,(R Z4958 u76 76),Z1351,Z1351⟩,⟨Z2184,(R Z5747 u112 112),Z2184,Z2184⟩,⟨(R u127 Z3051 127),Z6564,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z709,Z4232,Z7454,Z709⟩,⟨Z1503,(R Z5134 u112 112),Z1503,Z1503⟩,⟨Z2401,Z6027,Z2401,Z2401⟩,⟨Z3219,(R Z6664 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z950,Z4624,(R Z7720 u116 116),Z950⟩,⟨Z1808,Z5314,Z1808,Z1808⟩,⟨(R u36 Z2664 36),(R (R Z6214 u44 44) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3686,Z7126,(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,(R (R Z4845 u72 72) u112 112),Z1168,Z1168⟩,⟨Z2083,(R (R Z5525 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6462,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z510 u90 90),(R Z3982 u72 72),(R Z7247 u82 82),(R Z510 u90 90)⟩,⟨Z1394,(R (R Z4998 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2230,(R Z5847 u112 112),Z2230,Z2230⟩,⟨Z3101,(R Z6591 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z742 79),(R Z4300 u112 112),Z7629,(R u79 Z742 79)⟩,⟨Z1540,Z5191,Z1540,Z1540⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z6690 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u24 Z976 24),(R Z4710 u112 112),(R Z7745 u116 116),(R u24 Z976 24)⟩,⟨(R u36 Z1831 36),(R (R Z5338 u26 26) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),Z6246,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,Z6829,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z6834 u44 44),(R u1 Z5 1)⟩,⟨(R u24 Z981 24),(R (R Z4733 u72 72) u76 76),Z7753,(R u24 Z981 24)⟩,⟨Z1871,Z5346,Z1871,Z1871⟩,⟨Z2755,Z6259,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3704,(R Z7132 u44 44),(R u1 Z211 1)⟩,⟨(R Z1179 u88 88),(R Z4857 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,(R (R Z5531 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u49 Z2930 49),(R Z6482 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z3993 u26 26) u72 72) u90 90),(R (R Z7254 u82 82) u116 116),(R u15 Z531 15)⟩,⟨Z1403,(R Z5009 u76 76),Z1403,Z1403⟩,⟨Z2240,(R Z5859 u112 112),Z2240,Z2240⟩,⟨Z3116,Z6600,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4313 u26 26) u90 90),Z7639,(R u79 Z747 79)⟩,⟨(R Z1548 u90 90),Z5196,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2527 113),Z6143,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z6696,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3551,Z6854,(R u65 Z29 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z4764 u72 72) u112 112),Z7781,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1958 102),(R Z5399 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2791 102),Z6310,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3759,(R Z7163 u44 44),(R (R u70 Z294 70) u72 72)⟩,⟨(R u24 Z1196 24),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2143,(R (R Z5569 u26 26) u90 90),Z2143,Z2143⟩,⟨Z2986,Z6526,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z621 15),(R Z4076 u76 76),(R (R Z7285 u44 44) u82 82),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5066,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2344,(R Z5962 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4400 u26 26) u90 90),(R Z7670 u116 116),(R u15 Z764 15)⟩,⟨(R u24 Z1621 24),(R (R Z5227 u26 26) u90 90),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z6739,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3598,(R Z7041 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1074,(R Z4792 u72 72),(R Z7827 u116 116),Z1074⟩,⟨Z2001,(R (R Z5425 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6347,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u6 6),Z3816,(R Z7191 u82 82),(R Z375 u6 6)⟩,⟨Z1274,(R Z4941 u76 76),Z1274,Z1274⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨(R Z3017 u90 90),(R Z6550 u44 44),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z683,(R (R Z4134 u26 26) u90 90),(R Z7395 u116 116),Z683⟩,⟨Z1482,Z5099,Z1482,Z1482⟩,⟨(R u102 Z2379 102),Z6003,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3200,Z6650,Z3200,Z3200⟩⟩,⟨⟨Z887,(R Z4456 u112 112),Z7703,Z887⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6196 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3654,(R Z7115 u116 116),Z139⟩,⟨(R u70 Z1122 70),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z7852 u116 116),(R u70 Z1122 70)⟩,⟨(R u36 Z2036 36),(R Z5504 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u24 Z2877 24),(R Z6438 u116 116),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z460,Z3868,(R (R Z7235 u82 82) u116 116),Z460⟩,⟨Z1367,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1367,Z1367⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6571,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4258 u26 26) u90 90),Z7472,(R u70 Z717 70)⟩,⟨Z1514,(R Z5168 u112 112),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,Z6671,Z3225,Z3225⟩⟩,⟨⟨Z964,Z4638,(R Z7727 u116 116),Z964⟩,⟨(R Z1813 u100 100),Z5325,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6220 u82 82),Z2700,Z2700⟩,⟨Z3434,Z6791,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z6838,(R u1 Z15 1)⟩,⟨Z985,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),Z7758,Z985⟩,⟨(R Z1896 u38 38),Z5352,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2775,Z6272,Z2775,Z2775⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3719,Z7138,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1184 24),(R Z4884 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2113,(R (R Z5537 u26 26) u90 90),Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4000 u72 72),(R Z7261 u82 82),(R u79 Z556 79)⟩,⟨Z1413,(R (R Z5043 u76 76) u112 112),Z1413,Z1413⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5867,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3121 u116 116),Z6607,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z751 79),Z4320,Z7644,(R u79 Z751 79)⟩,⟨(R Z1552 u90 90),Z5205,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6150 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),(R Z6702 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R Z6866 u116 116),(R u65 Z34 65)⟩,⟨Z1045,(R Z4771 u72 72),(R Z7791 u116 116),Z1045⟩,⟨(R u102 Z1962 102),(R Z5408 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2795 102),Z6323,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R Z7167 u116 116),(R u15 Z315 15)⟩,⟨(R u24 Z1200 24),(R Z4918 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2153,(R (R Z5576 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2992,Z6534,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z645 79),(R Z4098 u76 76),(R (R Z7291 u82 82) u116 116),(R u79 Z645 79)⟩,⟨Z1452,Z5072,Z1452,Z1452⟩,⟨Z2349,Z5968,Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z6634 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7685 u116 116),(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),(R (R Z5232 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6171 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z6747,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R Z7051 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1078 24),(R Z4797 u72 72),Z7832,(R u24 Z1078 24)⟩,⟨Z2009,(R (R Z5430 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z6411,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3829,(R (R Z7197 u44 44) u82 82),(R u1 Z423 1)⟩,⟨(R Z1285 u90 90),(R (R Z4948 u76 76) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2175,(R Z5702 u112 112),Z2175,Z2175⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4192,(R Z7441 u116 116),(R Z695 u6 6)⟩,⟨Z1494,(R (R Z5108 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u102 Z2383 102),(R Z6012 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3210,(R Z6655 u44 44),Z3210,Z3210⟩⟩,⟨⟨Z922,Z4488,Z7712,Z922⟩,⟨(R u102 Z1757 102),(R Z5303 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),(R Z6202 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z6770,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3665,Z7119,Z158⟩,⟨(R u24 Z1133 24),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2040,(R (R Z5510 u26 26) u90 90),Z2040,Z2040⟩,⟨(R Z2906 u116 116),Z6444,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z485 u26 26),Z3880,(R Z7240 u82 82),(R Z485 u26 26)⟩,⟨Z1376,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1376,Z1376⟩,⟨Z2217,Z5831,Z2217,Z2217⟩,⟨Z3086,Z6579,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z728 15),Z4284,Z7587,(R u15 Z728 15)⟩,⟨(R Z1522 u26 26),(R Z5183 u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2477 u44 44),Z6118,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3229,(R (R Z6679 u44 44) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z969,(R Z4658 u112 112),Z7732,Z969⟩,⟨(R u36 Z1819 36),(R (R Z5329 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),(R Z6226 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z6820,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z6844,(R u65 Z21 65)⟩,⟨(R u24 Z989 24),(R (R Z4748 u72 72) u76 76),(R Z7762 u44 44),(R u24 Z989 24)⟩,⟨Z1911,Z5366,Z1911,Z1911⟩,⟨(R Z2779 u38 38),(R Z6283 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z7152,(R u65 Z239 65)⟩,⟨(R u24 Z1188 24),(R (R Z4890 u72 72) u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2130,(R (R Z5541 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z6502,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,(R Z4028 u72 72),(R (R Z7269 u82 82) u116 116),Z579⟩,⟨(R Z1420 u26 26),(R (R Z5051 u76 76) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5887 u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4360,(R Z7649 u116 116),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5209,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R Z6707 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z6873,(R u1 Z39 1)⟩,⟨Z1052,(R Z4781 u72 72),(R Z7812 u116 116),Z1052⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5414 u112 112),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u102 Z2799 102),Z6334,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7173 u82 82),(R u79 Z341 79)⟩,⟨(R u24 Z1204 24),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2159 u44 44),(R (R Z5580 u26 26) u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3003,Z6539,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4108 u76 76) u112 112),Z7336,(R u79 Z656 79)⟩,⟨Z1468,Z5083,Z1468,Z1468⟩,⟨Z2355,Z5990,Z2355,Z2355⟩,⟨Z3182,Z6639,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4410 u26 26) u90 90),(R Z7692 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),Z5241,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6185 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z6753 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7065 u116 116),(R u65 Z116 65)⟩,⟨Z1085,(R Z4802 u72 72),(R Z7837 u116 116),Z1085⟩,⟨Z2022,(R Z5460 u112 112),Z2022,Z2022⟩,⟨Z2855,Z6418,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R Z7217 u82 82),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1343,Z1343⟩,⟨Z2179,(R Z5739 u112 112),Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R Z6560 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z703,Z4204,Z7446,Z703⟩,⟨Z1499,(R (R Z5112 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2393,(R Z6019 u116 116),Z2393,Z2393⟩,⟨Z3215,Z6660,Z3215,Z3215⟩⟩,⟨⟨Z941,(R Z4540 u112 112),Z7716,Z941⟩,⟨(R u36 Z1771 36),(R Z5309 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2655 36),(R Z6210 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3394,Z6777,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3680,(R Z7123 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨Z1142,(R Z4827 u72 72),Z1142,Z1142⟩,⟨Z2050,(R (R Z5519 u26 26) u90 90),Z2050,Z2050⟩,⟨(R (R Z2910 u88 88) u116 116),Z6456,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z507 u76 76),Z3885,(R Z7244 u82 82),(R Z507 u76 76)⟩,⟨Z1390,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1390,Z1390⟩,⟨Z2224,(R Z5839 u112 112),Z2224,Z2224⟩,⟨(R Z3096 u44 44),Z6587,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4292,Z7617,(R u15 Z734 15)⟩,⟨Z1530,(R Z5187 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),(R Z6686 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z973,(R Z4680 u112 112),(R Z7738 u116 116),Z973⟩,⟨(R u36 Z1825 36),(R (R Z5335 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2733 113),(R Z6232 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3462,Z6825,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z6849,(R u65 Z25 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4752 u72 72),(R Z7767 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1953 102),Z5392,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2787 102),Z6292,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u70 Z290 70),Z3746,(R Z7158 u44 44),(R u70 Z290 70)⟩,⟨(R u24 Z1192 24),(R (R Z4899 u72 72) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2135,(R (R Z5564 u26 26) u90 90),Z2135,Z2135⟩,⟨Z2965,(R Z6514 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R Z591 u44 44),(R Z4058 u76 76),(R Z7277 u82 82),(R Z591 u44 44)⟩,⟨Z1438,(R Z5055 u76 76),Z1438,Z1438⟩,⟨Z2319,(R Z5942 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6620 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4378 u26 26) u90 90),(R Z7655 u44 44),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5220,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6160 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z6712,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3591,(R Z6878 u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1064,(R Z4786 u72 72),(R Z7823 u44 44),Z1064⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R Z5419 u26 26) u90 90),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u63 Z2814 63),(R Z6339 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z349 u72 72),Z3810,(R (R Z7183 u44 44) u82 82),(R Z349 u72 72)⟩,⟨(R Z1256 u26 26),(R Z4935 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2166,(R (R Z5584 u26 26) u90 90),Z2166,Z2166⟩,⟨(R Z3013 u90 90),Z6544,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z669,Z4124,(R Z7380 u116 116),Z669⟩,⟨Z1478,Z5087,Z1478,Z1478⟩,⟨Z2364,Z5995,Z2364,Z2364⟩,⟨Z3194,(R Z6644 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4420 u26 26) u90 90),Z7696,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6190 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3297 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7109,(R u65 Z127 65)⟩,⟨Z1094,(R Z4812 u72 72),(R Z7845 u44 44),Z1094⟩,⟨Z2028,Z5489,Z2028,Z2028⟩,⟨Z2871,(R Z6430 u44 44),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R Z7228 u82 82),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z4962 u76 76) u112 112),Z1355,Z1355⟩,⟨Z2185,(R Z5748 u112 112),Z2185,Z2185⟩,⟨(R u127 Z3056 127),Z6566,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4236,(R Z7458 u116 116),(R u70 Z711 70)⟩,⟨Z1504,Z5143,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z6666,Z3220,Z3220⟩⟩,⟨⟨Z951,Z4628,Z7721,Z951⟩,⟨Z1809,Z5315,Z1809,Z1809⟩,⟨Z2665,(R (R Z6215 u44 44) u82 82),Z2665,Z2665⟩,⟨Z3418,Z6783,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3697,Z7127,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1171,(R Z4851 u72 72),Z1171,Z1171⟩,⟨Z2084,(R (R Z5526 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z6468,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z3984 u72 72),(R Z7248 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1399,(R Z4999 u76 76),Z1399,Z1399⟩,⟨Z2235,(R Z5849 u112 112),Z2235,Z2235⟩,⟨Z3107,(R Z6592 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z743 79),Z4301,(R Z7631 u116 116),(R u79 Z743 79)⟩,⟨Z1541,Z5192,Z1541,Z1541⟩,⟨(R u49 Z2518 49),Z6135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z6691 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4712 u112 112),(R Z7749 u44 44),(R u24 Z977 24)⟩,⟨(R u36 Z1834 36),(R (R Z5339 u26 26) u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z6830,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z6835,(R u1 Z6 1)⟩,⟨(R u24 Z982 24),(R (R Z4734 u72 72) u76 76),(R Z7754 u44 44),(R u24 Z982 24)⟩,⟨(R Z1892 u38 38),(R Z5348 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,Z6260,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3706,Z7133,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z4858 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,(R (R Z5534 u26 26) u90 90),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R Z6483 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7255 u82 82),(R u79 Z550 79)⟩,⟨Z1404,(R Z5010 u76 76),Z1404,Z1404⟩,⟨Z2241,(R Z5863 u112 112),Z2241,Z2241⟩,⟨(R Z3118 u116 116),Z6602,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4314 u26 26) u90 90),Z7641,(R u79 Z748 79)⟩,⟨(R Z1549 u90 90),Z5197,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2528 113),Z6144,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z6698,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z6855,(R u65 Z30 65)⟩,⟨Z1023,(R Z4768 u72 72),(R Z7787 u44 44),Z1023⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5400,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2792,Z6312,Z2792,Z2792⟩⟩,⟨⟨Z300,Z3760,(R (R Z7164 u44 44) u116 116),Z300⟩,⟨(R u24 Z1197 24),(R Z4910 u76 76),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2144,(R (R Z5571 u26 26) u90 90),Z2144,Z2144⟩,⟨(R Z2989 u26 26),Z6527,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u76 76),(R (R Z7287 u82 82) u116 116),(R u15 Z622 15)⟩,⟨(R Z1445 u76 76),Z5068,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2345,(R Z5963 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6630,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4402 u26 26) u90 90),Z7677,(R u15 Z765 15)⟩,⟨Z1629,(R (R Z5228 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z6742,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R Z7042 u82 82),(R u65 Z70 65)⟩,⟨Z1075,(R Z4793 u72 72),Z7828,Z1075⟩,⟨Z2002,(R (R (R Z5427 u26 26) u90 90) u112 112),Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6348,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3817,(R Z7192 u82 82),Z406⟩,⟨Z1280,(R Z4944 u76 76),Z1280,Z1280⟩,⟨Z2172,(R Z5659 u112 112),Z2172,Z2172⟩,⟨Z3018,(R Z6551 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z690,(R (R Z4136 u26 26) u90 90),Z7422,Z690⟩,⟨Z1483,(R (R Z5102 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2380,Z6004,Z2380,Z2380⟩,⟨Z3201,Z6651,Z3201,Z3201⟩⟩,⟨⟨(R Z888 u26 26),Z4460,Z7708,(R Z888 u26 26)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6198 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z6767,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z7116,Z141⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4819 u26 26) u72 72) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u36 Z2037 36),(R Z5505 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u24 Z2878 24),(R Z6439 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z472,Z3874,(R Z7236 u82 82),Z472⟩,⟨Z1369,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1369,Z1369⟩,⟨(R Z2211 u44 44),Z5823,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3068,Z6574,Z3068,Z3068⟩⟩,⟨⟨Z720,(R (R Z4260 u26 26) u90 90),(R Z7481 u44 44),Z720⟩,⟨Z1515,Z5173,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6108,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3226,Z6672,Z3226,Z3226⟩⟩,⟨⟨Z965,Z4640,Z7728,Z965⟩,⟨(R Z1814 u100 100),Z5326,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3436,(R Z6813 u44 44),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z6839,(R u1 Z18 1)⟩,⟨Z986,(R (R Z4738 u72 72) u76 76),(R Z7759 u44 44),Z986⟩,⟨Z1897,Z5360,Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R Z6274 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3721,(R Z7140 u44 44),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1185 24),(R (R Z4885 u72 72) u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2115,(R (R (R Z5538 u26 26) u90 90) u112 112),Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6494,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4006 u72 72),(R (R Z7262 u82 82) u116 116),(R u79 Z557 79)⟩,⟨Z1414,(R (R Z5047 u76 76) u112 112),Z1414,Z1414⟩,⟨(R (R Z2291 u76 76) u112 112),Z5868,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3122 u116 116),(R Z6610 u44 44),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z752 79),Z4324,Z7645,(R u79 Z752 79)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨(R u113 Z2533 113),(R Z6151 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),(R Z6703 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z6867,Z35⟩,⟨Z1046,(R Z4772 u72 72),(R Z7794 u116 116),Z1046⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5411,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u102 Z2796 102),Z6326,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3764,Z7169,(R u15 Z318 15)⟩,⟨(R u24 Z1201 24),(R Z4920 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2154,(R (R (R Z5577 u26 26) u90 90) u112 112),Z2154,Z2154⟩,⟨Z2994,Z6535,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z646 79),(R Z4100 u76 76),(R Z7292 u82 82),(R u79 Z646 79)⟩,⟨Z1464,Z5073,Z1464,Z1464⟩,⟨Z2351,Z5982,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z6635 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4407 u26 26) u90 90) u112 112),Z7688,(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R (R Z5233 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6172 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z6748 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z7057,(R u1 Z100 1)⟩,⟨(R u24 Z1080 24),(R Z4798 u72 72),(R Z7833 u44 44),(R u24 Z1080 24)⟩,⟨Z2010,Z5432,Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z6412,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R Z7198 u82 82),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z4949 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2176,(R Z5704 u112 112),Z2176,Z2176⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z696 u6 6),Z4196,Z7442,(R Z696 u6 6)⟩,⟨Z1495,(R (R Z5109 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2384,Z6015,Z2384,Z2384⟩,⟨Z3212,(R Z6656 u44 44),Z3212,Z3212⟩⟩,⟨⟨Z935,(R Z4498 u112 112),(R Z7713 u44 44),Z935⟩,⟨(R Z1762 u100 100),Z5304,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6206 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R Z6774 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3666,Z7120,(R u36 Z159 36)⟩,⟨(R u24 Z1135 24),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u36 Z2047 36),(R (R Z5514 u26 26) u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6446,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z492,Z3881,(R Z7241 u82 82),Z492⟩,⟨Z1382,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z1382,Z1382⟩,⟨Z2218,(R Z5832 u112 112),Z2218,Z2218⟩,⟨(R Z3092 u44 44),Z6580,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z730 15),Z4286,Z7596,(R u15 Z730 15)⟩,⟨(R Z1525 u26 26),Z5184,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2478,Z6120,Z2478,Z2478⟩,⟨(R u63 Z3232 63),(R (R Z6680 u44 44) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z970,(R Z4660 u112 112),Z7734,Z970⟩,⟨(R u36 Z1821 36),(R (R Z5332 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),(R Z6227 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,Z6822,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z6845 u116 116),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4749 u72 72) u76 76),(R Z7763 u116 116),Z990⟩,⟨Z1923,(R Z5369 u112 112),Z1923,Z1923⟩,⟨Z2781,Z6286,Z2781,Z2781⟩⟩,⟨⟨(R u70 Z281 70),Z3741,(R Z7155 u116 116),(R u70 Z281 70)⟩,⟨(R u24 Z1189 24),(R (R Z4894 u72 72) u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2131,(R (R Z5561 u26 26) u90 90),Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6508,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4034 u72 72) u112 112),(R Z7270 u82 82),(R Z587 u44 44)⟩,⟨Z1425,(R (R Z5052 u76 76) u112 112),Z1425,Z1425⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4372 u26 26) u90 90),Z7650,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5211,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6156,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3260 127),(R Z6708 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z6874 u44 44),(R u1 Z43 1)⟩,⟨Z1053,(R Z4783 u72 72),(R Z7820 u116 116),Z1053⟩,⟨(R u102 Z1967 102),Z5415,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2801,Z6335,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7176 u82 82),(R u79 Z343 79)⟩,⟨(R u24 Z1205 24),(R Z4924 u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2163,(R (R (R Z5581 u26 26) u90 90) u112 112),Z2163,Z2163⟩,⟨Z3005,Z6540,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z657 79),(R Z4112 u76 76),(R Z7340 u116 116),(R u79 Z657 79)⟩,⟨Z1470,(R Z5084 u112 112),Z1470,Z1470⟩,⟨Z2358,Z5991,Z2358,Z2358⟩,⟨Z3185,Z6640,Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4411 u26 26) u90 90),Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6186 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u127 Z3292 127),(R Z6754 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7101,(R u65 Z117 65)⟩,⟨(R u24 Z1087 24),(R (R Z4809 u72 72) u112 112),Z7839,(R u24 Z1087 24)⟩,⟨Z2024,Z5461,Z2024,Z2024⟩,⟨Z2859,Z6422,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R Z7225 u82 82),(R u65 Z441 65)⟩,⟨Z1344,(R Z4953 u76 76),Z1344,Z1344⟩,⟨Z2182,(R Z5743 u112 112),Z2182,Z2182⟩,⟨(R u127 Z3049 127),Z6562,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4212,(R Z7450 u116 116),(R u70 Z705 70)⟩,⟨Z1500,(R (R Z5113 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u102 Z2394 102),(R Z6020 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3216,(R Z6662 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z948,Z4544,Z7717,Z948⟩,⟨(R u36 Z1772 36),Z5311,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2657 36),(R Z6211 u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3395,Z6780,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3683,Z7124,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1155,(R (R Z4834 u72 72) u112 112),Z1155,Z1155⟩,⟨(R u102 Z2059 102),(R (R Z5520 u26 26) u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6459,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3886,(R (R Z7245 u82 82) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1392,(R Z4980 u76 76),Z1392,Z1392⟩,⟨Z2225,(R Z5843 u112 112),Z2225,Z2225⟩,⟨(R Z3097 u44 44),Z6588,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4296,Z7622,(R u15 Z735 15)⟩,⟨Z1535,(R Z5188 u112 112),Z1535,Z1535⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),(R Z6687 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z974,(R Z4694 u112 112),Z7739,Z974⟩,⟨(R u36 Z1828 36),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),Z6242,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3463,(R Z6826 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R Z6851 u44 44),(R u65 Z26 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4753 u72 72),(R Z7777 u44 44),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5394,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨Z2788,Z6298,Z2788,Z2788⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3747,Z7159,(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1193 24),(R (R Z4900 u72 72) u112 112),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2136,(R (R Z5566 u26 26) u90 90),Z2136,Z2136⟩,⟨Z2966,Z6518,Z2966,Z2966⟩⟩,⟨⟨Z618,(R Z4060 u76 76),(R Z7281 u82 82),Z618⟩,⟨(R (R Z1441 u76 76) u90 90),Z5057,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6623,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4380 u26 26) u90 90),(R Z7657 u116 116),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5222 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z6162,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z6736,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z6880,(R u65 Z63 65)⟩,⟨Z1070,(R Z4787 u72 72),(R (R Z7824 u44 44) u116 116),Z1070⟩,⟨(R u102 Z1971 102),(R (R Z5420 u26 26) u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 Z2815 63),Z6342,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3811,(R Z7184 u82 82),(R u24 Z359 24)⟩,⟨(R Z1259 u26 26),(R Z4937 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2168,(R (R Z5585 u26 26) u90 90),Z2168,Z2168⟩,⟨(R Z3014 u90 90),Z6546,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z671,Z4128,(R (R Z7389 u44 44) u116 116),Z671⟩,⟨Z1479,(R (R Z5088 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2367,Z5996,Z2367,Z2367⟩,⟨Z3195,Z6646,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4428,Z7698,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5266,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6191 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3299 127),(R Z6760 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7110,(R u65 Z128 65)⟩,⟨(R u70 Z1110 70),(R (R (R Z4813 u26 26) u72 72) u90 90),(R (R Z7846 u44 44) u116 116),(R u70 Z1110 70)⟩,⟨Z2029,(R Z5495 u112 112),Z2029,Z2029⟩,⟨(R u24 Z2872 24),(R Z6431 u44 44),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R Z7229 u82 82),(R u65 Z452 65)⟩,⟨Z1356,(R Z4963 u76 76),Z1356,Z1356⟩,⟨Z2186,(R Z5749 u112 112),Z2186,Z2186⟩,⟨(R u127 Z3057 127),Z6567,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4240 u112 112),Z7459,(R u70 Z714 70)⟩,⟨Z1508,(R Z5144 u112 112),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,Z6667,Z3221,Z3221⟩⟩,⟨⟨Z952,Z4632,Z7722,Z952⟩,⟨Z1810,Z5316,Z1810,Z1810⟩,⟨(R u36 Z2666 36),(R (R Z6216 u44 44) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3420,Z6784,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3699,Z7128,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1174,(R Z4852 u72 72),Z1174,Z1174⟩,⟨Z2104,(R (R (R Z5528 u26 26) u90 90) u112 112),Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R Z6474 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,(R Z3986 u72 72),(R Z7250 u82 82),Z512⟩,⟨Z1400,(R Z5004 u76 76),Z1400,Z1400⟩,⟨Z2236,Z5851,Z2236,Z2236⟩,⟨Z3109,Z6594,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z744 79),Z4302,Z7632,(R u79 Z744 79)⟩,⟨Z1542,Z5193,Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z6692 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z978,(R Z4718 u112 112),Z7750,Z978⟩,⟨(R u36 Z1837 36),Z5341,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,Z6831,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30936 ok30936)
