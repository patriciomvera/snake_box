import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 8707809066472044118084) (lf 90117)) (node (lf 1053944578930204810) (lf 7896107282434980642868) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12322920488879339913230) (lf 101162855161912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 882786895388770324) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 138553498501216) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 1062960575552520266) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255332411) (lf 93462515236900) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691175955) (lf 98967723868206) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297269) (lf 127550328922124) (lf 136901614297269) (lf 136901614297269)) (node (lf 12986944728738600517664) (lf 882780298319003656) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050817) (lf 7231952430489609371686) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 7084333445201925619756) (lf 1319055) (lf 1319055)) (node (lf 1459221259681832964) (lf 12818743332) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1117020816129425608) (lf 882786895388639244) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424565) (lf 945857082320977976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 1044943972181147718) (lf 4630585349)) (node (lf 25841409253391) (lf 9150548930943806783542) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174882961) (lf 129757338239036) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 8560090972305744085012) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 8855211860285916020764) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 122604673597448) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 120952655151192) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329366077) (lf 97864319909924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416360585) (lf 109963377180726) (lf 12416360585) (lf 12416360585)) (node (lf 855786745484361882) (lf 882786897200971796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 8707664918298619166728) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 990883185271996454) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 102266124582956) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 1062954526560845862) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1062940778772611084) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 909828285704781880) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 120954064437336) (lf 9597689991)) (node (lf 16174669997) (lf 109964048269376) (lf 16174669997) (lf 16174669997)) (node (lf 119861130453138) (lf 1004423676336767044) (lf 119861130453138) (lf 119861130453138)) (node (lf 7986667575) (lf 81371645575188) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 9297996768450533867548) (lf 1187983) (lf 1187983)) (node (lf 12148162708) (lf 122604674023432) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956382669815962) (lf 1062977070374420584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 127550328635428) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 123158187999296) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 1062972117538930708) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 1062924286098374664) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 8560181056392919564330) (lf 3375389) (lf 3375389))) (node (node (lf 1315106070263537668) (lf 117659287601196) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 48933166964745) (lf 1004423674591936554) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007368016167084) (lf 990893079265738764) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162443) (lf 1044942872669356092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (node (lf 30240126951443) (lf 123158724870216) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241853461) (lf 1004423676470984774) (lf 6241853461) (lf 6241853461)) (node (lf 66527500640313) (lf 8117513229723985657876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 9150666010240467468316) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 122606686879756) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295962) (lf 1044909887320064008) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958079) (lf 115454627168292) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 1966192) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 122608834625572) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 8560199052099731406856) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7305793456577180106802) (lf 3326247) (lf 3326247))) (node (node (lf 58827831894059) (lf 8265069182209072152622) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1044940128856637490) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 108857557303308) (lf 16040911055) (lf 16040911055)) (node (lf 3227993) (lf 1044956066809086012) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1161938600137375748) (lf 3309929) (lf 1062957271447437380) (lf 1161938600137375748)) (node (lf 24741897609229) (lf 113261777895476) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 108864469516348) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 990873288056274964) (lf 1974509) (lf 1974509))) (node (node (lf 24740957921293) (lf 119857237147676) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177462849682) (lf 8265105228598277226574) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568553951382) (lf 115461539430482) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 93464394285092) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 100067638165556) (lf 1499287) (lf 1499287)) (node (lf 12953526453) (lf 12818743308) (lf 12953526453) (lf 12953526453)) (node (lf 17248821469) (lf 1062924286098178056) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 945847186716327974) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 7379508371979579588652) (lf 1269903) (lf 1269903)) (node (lf 125357748953220) (lf 860285396503117862) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315742795) (lf 93461307228172) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 1062950674377441336) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 1044943972986585158) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 8855301948771138011194) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955221397648) (lf 891820484734795844) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528306159669) (lf 7748461254658811691028) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706443) (lf 7084360458003596869660) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 105012487749640) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 129755190755416) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 945857082320945188) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101165808402580) (lf 136351656640566) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738222026805) (lf 909808494965243924) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 7453313342881852227592) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7231952432688632627242) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 9297996777246626889772) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 122606687518758) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 891806189405683724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 990893079266000952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8707908158857985982556) (lf 11208351879)) (node (lf 12953428113) (lf 9150485886046581620800) (lf 12953428113) (lf 12953428113)) (node (lf 6241853523) (lf 1062957277017636932) (lf 6241853523) (lf 6241853523)) (node (lf 16712130743) (lf 8117450179329202356244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 8855301932278463594524) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 1044909887320743944) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 129755190820972) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 945863679390810148) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 1638472) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 105014769303588) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 7748515291257270468616) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1062942977796276266) (lf 3522845) (lf 3522845))) (node (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1062972119015325738) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399366828) (lf 107756703416332) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293515) (lf 990900775847247932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490069641) (lf 8265006115321614434320) (lf 13490069641) (lf 13490069641)) (node (lf 63225878470707) (lf 9150593976835685220424) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852499013) (lf 1062958370959122502) (lf 7852499013) (lf 7852499013)) (node (lf 136905775456441) (lf 1044916484390453268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3556941843) (lf 100067101294636) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 12818284556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 666607515668217864) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 129749620555812) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 123159664394326) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564847) (lf 115455096930340) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820872) (lf 8707809033486695284744) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 891810588660383794) (lf 3326251) (lf 3326251))) (node (node (lf 102816082665643) (lf 7379535397975390371892) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246157188947978) (lf 122607492825138) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1974385) (lf 115456506216460) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 127551134302268) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 990899677946413124) (lf 1138823)) (node (lf 59926403964941) (lf 136351522422836) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190345) (lf 12818513980) (lf 15101190345) (lf 15101190345)) (node (lf 2105585) (lf 747678906030800916) (lf 2105585) (lf 2105585))) (node (node (lf 9887652997285959254020) (lf 138548935098396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538930286643) (lf 9298240000213807661152) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973401673) (lf 1044950569250971730) (lf 5973401673) (lf 5973401673)) (node (lf 16846250203) (lf 93466273333284) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 1474612) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 81370236092436) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 7305676339897124077576) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 91267250225190) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 8264952087519248678956) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 1004410480183771174) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 108856349065228) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 7748515317645549535288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 990907372917162066) (lf 13221568645)) (node (lf 11745419407) (lf 8265042167208377647162) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1004413780731969604) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 882786895388966932) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 8855247889082935050268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 891817738707189768) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 7785406552) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 1062950674377408548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269787) (lf 1523770) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 81370236518420) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 8707691939896383438856) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1044928579018129450) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 9150449846254446313516) (lf 1581217) (lf 1581217)) (node (lf 1035941177416278150) (lf 882810541734133802) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13429734148749317144620) (lf 1062942977795899404) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 8707854095871248138296) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 8855139796094808195088) (lf 13356032135) (lf 13356032135)) (node (lf 105564794618000) (lf 136352327729216) (lf 105564794618000) (lf 105564794618000)) (node (lf 6241804357) (lf 107759924928580) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 891794095985967124) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 8265042150715703230492) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 105012488208392) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 74769206706184) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 107759924707364) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 123158724870216) (lf 33537319477261) (lf 33537319477261)) (node (lf 95507501207548606221221916) (lf 105015708942372) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257863) (lf 882780301540491272) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 7748461271151486107698) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 9150548925446248644652) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 122607492366386) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 127550328635404) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 111058459639868) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812045835) (lf 123154966773776) (lf 1812045835) (lf 1812045835)) (node (lf 11289920815357227335731) (lf 131955220676686) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12544308438262711205956) (lf 1004418179181199434) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 140754200477880) (lf 990873289667346452) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147925139) (lf 1409068) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 108858027065356) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 666607517547266056) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 1062977062656868388) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 123159932829786) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 14965997604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404873) (lf 1062924286098604040) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 990889780731117618) (lf 3457327) (lf 3457327))) (node (node (lf 129205167038635) (lf 9297996781644673400884) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768011) (lf 909832140437930040) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657386792662171752) (lf 7785349132) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473761) (lf 8707755023276515573828) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 945864779305205830) (lf 1089541)) (node (lf 59927477723149) (lf 102266795671606) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101190289) (lf 127550328660028) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 801722101559345172) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 7084324429206577840156) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 74773166129160) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882121) (lf 115461539659858) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 891810587452260388) (lf 2072701) (lf 2072701))) (node (node (lf 12416376981) (lf 131953475846196) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 1004396185324437524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 7231925392399170682888) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 990883183661350950) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 7084369473998944649260) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858438) (lf 105014501244966) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726059) (lf 129749620129804) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 8707746009480191049784) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 990907374527807570) (lf 1543577607)) (node (lf 131403384971407) (lf 136351925076026) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 107764958036036) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 81369766526996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 102265050841116) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593222676) (lf 945830694914506760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407790235) (lf 120954064461916) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000063196) (lf 111055640952868) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6107389979) (lf 138550948364346) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 1044916484390510612) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 945830694041911304) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 882798991359115306) (lf 3457297) (lf 3457297))) (node (node (lf 15101075617) (lf 8265042159511796252716) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 1004411579963850794) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639725) (lf 101159096745996) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227975) (lf 891820483057057852) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 102264245534736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 9298167925027583557696) (lf 131954281660560) (lf 131954281660560)) (node (lf 5570600981) (lf 1004418178912763974) (lf 5570600981) (lf 5570600981)) (node (lf 66528440295513) (lf 909808494495481876) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 122605478772748) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 882780298318807048) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 108859436351524) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 1687630) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 107758515421220) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 97862440943666) (lf 3309861) (lf 3309861))) (node (node (lf 126456052375686) (lf 7379508373079091216430) (lf 126456052375686) (lf 126456052375686)) (node (lf 13490495625) (lf 891817741525762098) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 945863679390810124) (lf 16175194319) (lf 16175194319)) (node (lf 3490133) (lf 120952453791804) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11476787339) (lf 94568469331996) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 123159932829786) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151126) (lf 1004423676739420234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 91265370996772) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 123156845821996) (lf 12147925125) (lf 12147925125)) (node (lf 1405189058262908980) (lf 12818513932) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827031) (lf 765686706262540296) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 801731997163995174) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 136355548954736) (lf 188431) (lf 188431)) (node (lf 12953526433) (lf 127558314950692) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803273) (lf 1044909888126124040) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227955) (lf 8707908135768241799218) (lf 3227955) (lf 3227955))) (node (node (lf 129204361715851) (lf 8265006135112823734324) (lf 129204361715851) (lf 129204361715851)) (node (lf 128657491845258) (lf 122607895248952) (lf 128657491845258) (lf 128657491845258)) (node (lf 132507192107241) (lf 129750157590540) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162467) (lf 909834884653596740) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 945863681672626244) (lf 155653)) (node (lf 1053944579064422538) (lf 8043681235024925491252) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893198023) (lf 107764957872188) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 891794094777729044) (lf 16175177961) (lf 16175177961))) (node (node (lf 909820593553129611) (lf 109961632350236) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133603213598867) (lf 136355548954736) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 1062972121162809418) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 882798990016725028) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 109962840309806) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 127558314950668) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 891787497707962376) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 828753596807315494) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 6715425585324827770924) (lf 1564833) (lf 1564833)) (node (lf 125907571875973) (lf 7785406500) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621465800) (lf 81369766199308) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359031) (lf 101160975827000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1062958370959065158) (lf 1409392645)) (node (lf 61026049810471) (lf 7379562422871689527354) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079569) (lf 7785406524) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 801722105317441556) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 9150359765465805717532) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286629) (lf 860280996443275272) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900407449987498056) (lf 122610311200856) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329235005) (lf 101159096746020) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416458889) (lf 1490998) (lf 12416458889) (lf 12416458889)) (node (lf 1126004372998078634) (lf 1004410478975811604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 801715508247674888) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1062940779310055462) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 8264979109117012951084) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1062972118746890278) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 828755793682972684) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 945857082723811384) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 1062977062656868440) (lf 10134560903)) (node (lf 12953444497) (lf 7896107289032050409536) (lf 12953444497) (lf 12953444497)) (node (lf 133055269986450) (lf 1044942878508122180) (lf 133055269986450) (lf 133055269986450)) (node (lf 16712130803) (lf 7305793440084505690132) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187977) (lf 7379562406379015110684) (lf 1187977) (lf 1187977)) (node (lf 12349513876) (lf 990866691188293640) (lf 12349513876) (lf 12349513876)) (node (lf 1810525) (lf 127556167565416) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 129749620326436) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 131954281152576) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 105013293514772) (lf 35738221912093) (lf 35738221912093)) (node (lf 129757943210180) (lf 74774575808520) (lf 129757943210180) (lf 129757943210180)) (node (lf 3391773) (lf 8707755008982864412714) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599370608644) (lf 119858310889516) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57729259986953) (lf 1044940128319766570) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152620) (lf 1044936275599491084) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3195211) (lf 1062957271447273532) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004103) (lf 94567664025616) (lf 13490004103) (lf 13490004103)) (node (lf 63225610018867) (lf 131954818023496) (lf 63225610018867) (lf 63225610018867)) (node (lf 7852466245) (lf 1044943978019749958) (lf 7852466245) (lf 7852466245)) (node (lf 113643749955258445950943288) (lf 8560235087493820203028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 9298275991627431346204) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 105014769303564) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135155868) (lf 1062924286097981448) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445859000902036996286) (lf 115456506216484) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 2031736) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 111063492804644) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 945830694444744712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 882803389405626418) (lf 3162411) (lf 3162411))) (node (node (lf 10994520702001000833034) (lf 100067638165556) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 58829174300683) (lf 1062954527366152242) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 1044943972181000204) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 1062970465587003452) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 107759924871236) (lf 1106053)) (node (lf 59926403964965) (lf 119858847760436) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165199) (lf 122608834625596) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 1044916484390027284) (lf 17248952553) (lf 17248952553))) (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376486105234) (lf 9150593980134220103758) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1108007568553853078) (lf 115455096979538) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 990885382684229668) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 102266661453876) (lf 1761431) (lf 1761431)) (node (lf 16711622837) (lf 7785406476) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 74774575611912) (lf 15101304993) (lf 15101304993)) (node (lf 17248952513) (lf 91265371176998) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 125357748953220) (lf 1004400584578973734) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315742763) (lf 101158828146700) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 101162854875192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 990902974870650954) (lf 4630683653)) (node (lf 11745452199) (lf 9150449853951027707962) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406352) (lf 1004411581708681284) (lf 131956429406352) (lf 131956429406352)) (node (lf 8389599349) (lf 828743701202665492) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 7379508363183486566428) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 882810539452432392) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 129749620613208) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 101160975794212) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101165137297544) (lf 138550679928886) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738222026797) (lf 945837291984273428) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 828737104132898824) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 828755795830571050) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 7379562415175108132908) (lf 12953329821) (lf 12953329821)) (node (lf 127008023044231) (lf 860285396771553322) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722712109) (lf 93464394285068) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 1044936275599753272) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1044956067614490716) (lf 13355835527)) (node (lf 16174817453) (lf 9298059838636526469184) (lf 16174817453) (lf 16174817453)) (node (lf 5973368901) (lf 1062957271447494724) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 8560172037099036901396) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 9150449837458353291292) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 1062954524547579912) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369947) (lf 129750157590623) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 107758045659172) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 113263120072776) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 122606955348004) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 882780299661443080) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007))) (node (node (lf 1324114368627269638) (lf 138550008840236) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745161) (lf 93466273767466) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 115454224334860) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 1044943972181000252) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 109960827043856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225610002451) (lf 9298276015816687157320) (lf 63225610002451) (lf 63225610002451)) (node (lf 6241689621) (lf 1062972120894373958) (lf 6241689621) (lf 6241689621)) (node (lf 141303956185273) (lf 1062930883168370708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3557007381) (lf 102266124582956) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 14965768204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295900) (lf 7231790284410349322248) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067553) (lf 7785349156) (lf 8658067553) (lf 8658067553))) (node (node (lf 120957017759898) (lf 131955757547606) (lf 120957017759898) (lf 120957017759898)) (node (lf 1581121) (lf 122609640030244) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 945830696323792904) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359023) (lf 8560181060790966075442) (lf 3359023) (lf 3359023))) (node (node (lf 96218878664843) (lf 102266661453876) (lf 96218878664843) (lf 96218878664843)) (node (lf 12175328519692063694858) (lf 105015708975160) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856946281) (lf 120952453791756) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 129750157590588) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 8707908145663846449220) (lf 1204359)) (node (lf 33538124849165) (lf 138550545711156) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932169) (lf 6376063036) (lf 16174932169) (lf 16174932169)) (node (lf 1990771) (lf 747678909788897300) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605188) (lf 6641602571436743295004) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339638579237) (lf 9298276037806919712880) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 1044957723190165586) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 828760191729549348) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 113261777895476) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 122605478903828) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 8560054936911655288840) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7748515307749944885286) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 8855247897879028072492) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854519879) (lf 1004411579695415334) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040960235) (lf 5905874956) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 882806687940509752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 1044950569250914386) (lf 13221666949)) (node (lf 16040452263) (lf 9298059835337991585850) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 945863686705791044) (lf 6107619411) (lf 6107619411)) (node (lf 112434676557187077582389300) (lf 891794094777925652) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 9297969746852769595420) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 891787499385962504) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 14966227032) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468946156) (lf 101162854842404) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3959660571) (lf 123157785346106) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 122605479329812) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 828737106011947016) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 1062942977796046890) (lf 3293453) (lf 3293453))) (node (node (lf 1843361) (lf 9298023798844391161900) (lf 1843361) (lf 1843361)) (node (lf 1035945575462789254) (lf 882798991828877354) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788193594314407980) (lf 97860561813516) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 990893080876646456) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 94567664025616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281660588) (lf 138551351017536) (lf 131954281660588) (lf 131954281660588)) (node (lf 7852499027) (lf 122608700784708) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 8560181044298291658772) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 9150485866255372320796) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 74774576095240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 765686706262343688) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 108857557303332) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 131954818023496) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919687724) (lf 12818284580) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257831) (lf 7453376393276635529224) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 828760193877082162) (lf 3195173) (lf 3195173))) (node (node (lf 100067236438150) (lf 9150593961442522431532) (lf 100067236438150) (lf 100067236438150)) (node (lf 13490512009) (lf 882810542271004722) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 129749620326412) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 115454627168316) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885787659) (lf 131951059927056) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158069854226) (lf 136353267253326) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12544200349672228290580) (lf 111063492919370) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 136905708339384) (lf 1044916485195890708) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 99516339626131) (lf 113261241024556) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 122608834625548) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 8117233999950018412552) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 127551134302244) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 131956428636256) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 120952655151140) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 74774576037896) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1044932977064869938) (lf 3506479) (lf 3506479))) (node (node (lf 129204227498123) (lf 7379562419573154644020) (lf 129204227498123) (lf 129204227498123)) (node (lf 128657491869899) (lf 945860937456959544) (lf 128657491869899) (lf 128657491869899)) (node (lf 1657395039200723052) (lf 1044956066809085964) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490145) (lf 891820486144081988) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 872488965) (lf 3408241) (lf 8560235114981610897478) (lf 872488965)) (node (lf 15906218155) (lf 7379562420672666271798) (lf 15906218155) (lf 15906218155)) (node (lf 16174932113) (lf 127556167467068) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 7231925398996240449556) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 7379472334386467536924) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 666607518017028104) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510288969) (lf 115456506323026) (lf 6510288969) (lf 6510288969)) (node (lf 68727732019261) (lf 97862440861732) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416376969) (lf 138550545711156) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109995) (lf 1004400583371014164) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 7305712368694143107080) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 1044926379995103270) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 100067101294636) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511622) (lf 122606687289382) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040943819) (lf 7784923148) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 882806689819557944) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 1044950570056351826) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 138550948364346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 107758515585092) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 990873288056471572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 8264979100320919928860) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 1004418174752014344) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 122610311397468) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468831452) (lf 115454224334884) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10537361555) (lf 109964048269376) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1044957719029415956) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 74772696760328) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 8560172049193664806954) (lf 3490065) (lf 3490065))) (node (node (lf 1315079681447600132) (lf 9150485875051465343020) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 909832139498405930) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091565) (lf 882806686598234124) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260743) (lf 945863679390810172) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 105562780467216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281644176) (lf 9298276011418640646208) (lf 131954281644176) (lf 131954281644176)) (node (lf 7852417045) (lf 108858027212870) (lf 7852417045) (lf 7852417045)) (node (lf 66528306077785) (lf 8707773011286746021908) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 12818087948) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 891787497707765768) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 945866977925742628) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 1753174) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 122608700391460) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 990889780730888242) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981531652230) (lf 9297969756748374245422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 1004411580500721714) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 107758045659148) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 127550328864828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 98966515908636) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 138553095848026) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 1044946177043005514) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 1062940778772611108) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516339626117) (lf 131952938975276) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405189058732695604) (lf 6376062988) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827023) (lf 801715503818375176) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 7231925408891845099558) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 138555109113976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 129755190755364) (lf 17248559289) (lf 17248559289)) (node (lf 9150666052579048063176) (lf 1062924286635638792) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277107) (lf 1044932977870307378) (lf 3277107) (lf 3277107))) (node (node (lf 837765199746654346) (lf 8855301945472603127860) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1053962173398212746) (lf 1044940129259290680) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194349) (lf 801722100888141844) (lf 16175194349) (lf 16175194349)) (node (lf 3195235) (lf 945863679793578052) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 990899676335767620) (lf 90119)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 107758515421244) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 945837291111481364) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 1277980) (lf 15944059559947) (lf 15944059559947)) (node (lf 837769598330101906) (lf 138554572243056) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1108007568553951430) (lf 111058459811914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 891806189405683748) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 1425454) (lf 1237139) (lf 1237139)) (node (lf 136902151184567) (lf 129755190755340) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 74772696563720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 828753598686363686) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 6862999537914772619308) (lf 1826977) (lf 1826977)) (node (lf 15302459589) (lf 14966226980) (lf 15302459589) (lf 15302459589)) (node (lf 1117024664621449416) (lf 81371645247500) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424567) (lf 990893079265771576) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 108859436499014) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 105565599039546) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131956429406408) (lf 14966227004) (lf 131956429406408) (lf 131956429406408)) (node (lf 1126035163082014898) (lf 828743699323617300) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892722831) (lf 9297933718055750565916) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 860285394489851912) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 127556167467096) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 882806686598234148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302433935496) (lf 117659958689846) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1126004372998078618) (lf 891794096455729172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 133056612319460) (lf 7231952413996934955016) (lf 133056612319460) (lf 133056612319460)) (node (lf 3211529) (lf 801734199945347114) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 8855274919476792344620) (lf 6510092321) (lf 6510092321)) (node (lf 118210990497927) (lf 105014501474342) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 93462515236876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 8117513249515194957880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 127551134302296) (lf 11208302727)) (node (lf 16174817455) (lf 8043681241621995257920) (lf 16174817455) (lf 16174817455)) (node (lf 133055538421906) (lf 1044942872669577284) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712130791) (lf 7748515297854340235284) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 105563585773596) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 1004423672310235144) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 127551134302303) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 7785119780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 136352327729216) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 122605479559188) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8707773023381373927466) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1044928579018416170) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135039063399415980) (lf 1062950674377408524) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3244363) (lf 107759924707388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (node (lf 63225878454323) (lf 136352864600136) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973254165) (lf 1044943972181205062) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955258445950812216) (lf 945837293393559572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 95669054717996) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 105015306240012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 666607514057605128) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 120952453791780) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575444) (lf 2064508) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564859) (lf 111057050353700) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 8117513223126915891208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 8560172053591711318066) (lf 3244331) (lf 3244331))) (node (node (lf 10994736874783114616842) (lf 9297978767246163886132) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1486237360290619402) (lf 97864320016434) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040714415) (lf 1062958370958917644) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 120954064437308) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 8560280149878373056580) (lf 1138821)) (node (lf 33538124898317) (lf 123157382692916) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714383) (lf 122609103093820) (lf 16040714383) (lf 16040714383)) (node (lf 17248952553) (lf 1062930883167944724) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652990688889487364) (lf 131951865233436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322962) (lf 9150593984532266614870) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 122609640079442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1044928579017981988) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 105565196386356) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 14966226956) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 765686707470549000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 990883183661121574) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 7600869300864496861228) (lf 1826971) (lf 1826971)) (node (lf 15302434948) (lf 105014501015590) (lf 15302434948) (lf 15302434948)) (node (lf 7449960491) (lf 4026826764) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 7305793459875714990136) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 1044946171204403274) (lf 4630814725)) (node (lf 11745452175) (lf 9298023806540972556346) (lf 11745452175) (lf 11745452175)) (node (lf 1080987069697294480) (lf 909834889686761540) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 68727597867061) (lf 8560117993903508357140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 98966515908636) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 882780300131205128) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 129757338239064) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 990893079265738788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101165808402568) (lf 105565599039546) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738222026781) (lf 1004418175557320724) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 8117396129536604045320) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 93464394432554) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 105564659515436) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865450695) (lf 860288695306485802) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727060930661) (lf 990885382684229644) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 1062950674377670712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 1062977063193772136) (lf 11208417415)) (node (lf 16174653585) (lf 117660629778496) (lf 16174653585) (lf 16174653585)) (node (lf 7852466259) (lf 1062972120760156228) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 882786898610257940) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 9298023790048298139676) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 1062924286098661384) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241869853) (lf 129757338304620) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 1044942872669356068) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 117661166649416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 105015306240036) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 828760191998033970) (lf 3490079) (lf 3490079))) (node (node (lf 1324114369164140550) (lf 9150512896649229615148) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13490512069) (lf 122606955954218) (lf 13490512069) (lf 13490512069)) (node (lf 7584211051) (lf 5906071564) (lf 7584211051) (lf 7584211051)) (node (lf 3359055) (lf 108859436351548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 119860592590926) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852498965) (lf 108859436556358) (lf 7852498965) (lf 7852498965)) (node (lf 140754200477928) (lf 81371645804564) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182836931262867980292) (lf 105564659515436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 107764957872140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 7305577260705321746440) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 1044956066809085988) (lf 8658067521) (lf 8658067521))) (node (node (lf 120956816408724) (lf 136353804124246) (lf 120956816408724) (lf 120956816408724)) (node (lf 70922862567481) (lf 12818513956) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282196222757368004680) (lf 990866690986934280) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408175) (lf 891810590539431986) (lf 3408175) (lf 3408175))) (node (node (lf 129204361732267) (lf 8264979113515059462196) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439435) (lf 882810542673657912) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 127550328864780) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408225) (lf 891820484265033796) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1044942873474957380) (lf 1204363)) (node (lf 59927477723173) (lf 8265105214304626065460) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181585) (lf 14965997628) (lf 13893181585) (lf 13893181585)) (node (lf 7852679251) (lf 765693304540315668) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 6715389547731715719196) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 107764958093380) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 1062964973599031378) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 97860561813540) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 860278798225293332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 8707628889501600137224) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 8707745999584586399782) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 9297969755648862617644) (lf 1564815) (lf 1564815)) (node (lf 12027664488512367419398) (lf 945860936248999974) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846266603) (lf 120952453365772) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 8117450199120411656248) (lf 3506491) (lf 3506491)))) (node (node (node (lf 107762072748165) (lf 3539321) (lf 1062964968028831826) (lf 107762072748165)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718232147) (lf 945863680263340100) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 909808493555843092) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 7084387479601361141788) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 909832137216704520) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 1044956066809110620) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946140) (lf 107756703416356) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 6107144219) (lf 131953878499386) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 990873288258060308) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 882780298319200264) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 93466273480746) (lf 3326221) (lf 3326221))) (node (node (lf 12953329809) (lf 109962706092076) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575865442438) (lf 1004410480452206634) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429788191944845590572) (lf 1044932977064558604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 8707908139066776682552) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 131953073684624) (lf 9150548936441364922432) (lf 131953073684624) (lf 131953073684624)) (node (lf 6241804309) (lf 909835982755938374) (lf 6241804309) (lf 6241804309)) (node (lf 9150697582724241866934) (lf 8707754996888236507156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 9298059818845317169180) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 122604674252808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 828737101985054728) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 1044943972181000228) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 136352864600136) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 14965768228) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911047) (lf 7748524298456525225992) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 828760195756130354) (lf 3227941) (lf 3227941))) (node (node (lf 126456052433063) (lf 9150666019036560490540) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147913) (lf 882803389875388466) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 7785119756) (lf 7449927727) (lf 7449927727)) (node (lf 3539279) (lf 1044950569250865212) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033271307) (lf 136349106503696) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357093109778) (lf 138552290541646) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1761367) (lf 111057050468426) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 1062930883705405460) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 117659287601196) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 111063492804620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 8559955857719852957704) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 129750157590564) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 136354475212896) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 122610311200804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 990866692597579784) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 97864320221234) (lf 3522863) (lf 3522863))) (node (node (lf 102816082649227) (lf 105565196386356) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860593516682) (lf 101160975851576) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657395039200723048) (lf 1062977062656868364) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3514795) (lf 909834882774548548) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1409359877) (lf 3441009) (lf 945864781184254022) (lf 1409359877)) (node (lf 15839109290) (lf 109963377180726) (lf 15839109290) (lf 15839109290)) (node (lf 16175079625) (lf 127558314950716) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 7305712375291212873748) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 94568469331996) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 1004384089891045384) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 122609640308818) (lf 8120967257) (lf 8120967257)) (node (lf 70926889558077) (lf 990889780730806308) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10805747849) (lf 102266795671606) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109979) (lf 122605479100436) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 801715506368626696) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1062940778773020710) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 7084387488397454164012) (lf 4362346525) (lf 4362346525)) (node (lf 118211393167559) (lf 1004423674323501094) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 91263491948556) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 891813887195267128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 1062964968565866578) (lf 4764803079)) (node (lf 12953444525) (lf 9298167921729048674362) (lf 12953444525) (lf 12953444525)) (node (lf 133605361344659) (lf 122608700555332) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 1044916484390223892) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784712) (lf 8855274910680699322396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12349513906) (lf 105012487979016) (lf 12349513906) (lf 12349513906)) (node (lf 9224371956933029675162) (lf 1062977068226936936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 5906071588) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 1572928) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 1062954525352886292) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906709733) (lf 990866690986704904) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8707746001783609655338) (lf 3522833) (lf 3522833))) (node (node (lf 1315106070263595045) (lf 9298059827641410191404) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 40136939708425) (lf 105014769680426) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 945857082320945164) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293511) (lf 107758045659196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989884648439812) (lf 1179664) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (node (lf 6241853509) (lf 122608834773062) (lf 6241853509) (lf 6241853509)) (node (lf 66528306077753) (lf 909808496374530068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 14965571596) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 945830694041518088) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 111056580591652) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 1785946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 108864469516324) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 891787500795248648) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 1044932977064640562) (lf 3162407) (lf 3162407))) (node (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 105015306551346) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 1044942872669356044) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 129749620555836) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476885643) (lf 100066027552796) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 131956428636256) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 1044946171204460618) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 91267250044964) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 136350985551916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 122610311200780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 828737101985251336) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 801731999043043366) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 6641611587432091074604) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 129749620613156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465828) (lf 81366276538380) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 1062947376379822130) (lf 3309875) (lf 3309875))) (node (node (lf 1053944579064430763) (lf 9298023803242437673012) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695823) (lf 1062972119954849848) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 828743699055018004) (lf 16175194349) (lf 16175194349)) (node (lf 3228003) (lf 8117513256112264724548) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155659) (lf 3211625) (lf 1044942872669519940) (lf 155659)) (node (lf 33538124898341) (lf 9298059832039456702516) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197967) (lf 122608700391484) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 81369766330388) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376620331187) (lf 138555109113976) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999917328870719638) (lf 122609103437898) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 945849385739436068) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 136351119769646) (lf 1237127) (lf 1237127)) (node (lf 16711622839) (lf 129749620613132) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450662432) (lf 1044909887320260616) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018049) (lf 882796790993616934) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 7084360466799689891884) (lf 1269911) (lf 1269911)) (node (lf 13423386756) (lf 860280998456541222) (lf 13423386756) (lf 13423386756)) (node (lf 1925227) (lf 91262015537164) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 1044936275599523896) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 8265006138411358617658) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123159128375440) (lf 891820491177246788) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867123) (lf 7231952420594004721684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222795) (lf 6862999529118679597084) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 860288693024784392) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 127550328922200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 909828284765110308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970997764232) (lf 123157516910646) (lf 87970997764232) (lf 87970997764232)) (node (lf 1126004372998013082) (lf 1004411578487455764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 7305739390291907379208) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 828755793951522858) (lf 3227913) (lf 3227913))) (node (node (lf 1319069) (lf 9150422824656682041388) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 91267250511910) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 882798990016725004) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 945857084602859576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 129750157590616) (lf 13355786375)) (node (lf 16174669969) (lf 8265042170506912530496) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113170) (lf 1044957722250641476) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130775) (lf 882786896731209748) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 8265006121918684200988) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1044940126038065160) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 127558315049064) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 891820483057057828) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 138551351017536) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 105014500835364) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 7453367386077380771848) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 990885382684606506) (lf 3490077) (lf 3490077))) (node (node (lf 30239724199943) (lf 131952938975276) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166948361) (lf 1044957720505810986) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930598572) (lf 101162854842380) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3260747) (lf 108857557303356) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13490004101) (lf 105562780467216) (lf 13490004101) (lf 13490004101)) (node (lf 32439284424723) (lf 138551887888456) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852466197) (lf 1062958376529264710) (lf 7852466197) (lf 7852466197)) (node (lf 113643749955258445145505848) (lf 990873288056700948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 105015708942348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 6567707497755597504520) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 127550328864804) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084564) (lf 136353267253326) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564855) (lf 115461539381284) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 8560235080896750436360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 882803391284674610) (lf 3309867) (lf 3309867))) (node (node (lf 10994736881380184383498) (lf 7084387492795500675124) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1486246156383641610) (lf 105015306780722) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8855513644349823500462) (lf 115454627168268) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 1062977062656868412) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 8707854102468317904964) (lf 1204357)) (node (lf 59927477723179) (lf 131953475846196) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 122609640030268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 81371645378580) (lf 1974505) (lf 1974505))) (node (node (lf 9887652997286160605194) (lf 136349911810076) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1482805) (lf 9298167939321234718810) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1004423677276291154) (lf 6510288983) (lf 6510288983)) (node (lf 16846315707) (lf 1062942977795899428) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 109963242962996) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 105013292859412) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876645) (lf 7231889363602151653384) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 1062940778772791334) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237135) (lf 7896017206044386557996) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 882810541465698342) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 107756703219724) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 7453367412465659838520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8560280153176907939914) (lf 10000343173)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (node (lf 131956429357200) (lf 909834883244310596) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121131061) (lf 828743703081713684) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892968591) (lf 8264952078723155656732) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 1004410478170505224) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 12818743384) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 1044936275599491108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101165808386184) (lf 109963645616186) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311931) (lf 105013293285396) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 8560117987306438590472) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 990885382684377130) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 8265006130714777223212) (lf 1319057) (lf 1319057)) (node (lf 963883583378350214) (lf 122606955495466) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68727060930605) (lf 1044928579017981964) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 101162855104568) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 8264843985735028801552) (lf 13355901063) (lf 13355901063)) (node (lf 16174817425) (lf 131954281152576) (lf 16174817425) (lf 16174817425)) (node (lf 5973368853) (lf 107764958265412) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 7748524305053594992660) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 109961632350236) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 1062972116733624328) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 666607512983797768) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 1062957271447273508) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 122607492284452) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 8707745983091911983112) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 7231952437086679138354) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 8265105209906579554348) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 860288695843356722) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 120952453562380) (lf 7584211047) (lf 7584211047)) (node (lf 3440975) (lf 1044946171204288572) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006739467) (lf 119856431841296) (lf 1006739467) (lf 1006739467)) (node (lf 11289668611578937106450) (lf 123159127523406) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7852302357) (lf 122608835002438) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410315186360) (lf 8560280123490093989908) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 109962706092076) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 107758515421196) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 7748299118475156291592) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 120954064437284) (lf 8658034801) (lf 8658034801))) (node (node (lf 120957017759892) (lf 138552827412566) (lf 120957017759892) (lf 120957017759892)) (node (lf 11806208975238779568160) (lf 6376063012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803303) (lf 1044909887320686600) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 909824989048946738) (lf 3440943) (lf 3440943))) (node (node (lf 102815948431499) (lf 8855274923874838855732) (lf 102815948431499) (lf 102815948431499)) (node (lf 129206509461643) (lf 891817741928415288) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 129749620555788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440993) (lf 8560181070686570725444) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 80273610948740) (lf 3285391) (lf 1062957271984472132) (lf 80273610948740)) (node (lf 59926403915789) (lf 9298167918430513791028) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079631) (lf 122610311200828) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 765693308298412052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 6862963500321660567580) (lf 1140973575) (lf 1140973575)) (node (lf 33538661834789) (lf 12818571352) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769431) (lf 1062972121699680338) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 882803388063301668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659209) (lf 123157382692916) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 765693306889125908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1594336947366314084) (lf 801715504489578504) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3219847) (lf 882796794214907942) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 6863008545114027376684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106405347334) (lf 1004418176765280294) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906726091) (lf 127550328438796) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 8560172056890246201400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3187075) (lf 115456506265682) (lf 1105927)) (node (lf 131403384971431) (lf 119859250413626) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 1004418178778546244) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 945837291111677972) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143082815497) (lf 7379535384781250838556) (lf 18143082815497) (lf 18143082815497)) (node (lf 93091568025198314593337364) (lf 909801897895477256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855771) (lf 1044957723861254236) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606910172) (lf 108856349261860) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959644179) (lf 136351925076026) (lf 3959644179) (lf 3959644179)) (node (lf 33539064438813) (lf 1004423673115541524) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 891787497708158984) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7305793452179133595690) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 7896107278036934131756) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 891817740988891178) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314358828) (lf 97864319909900) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211591) (lf 1062950674914705464) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 100065222246416) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1080969475363537040) (lf 8855446067257749012544) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 7852417093) (lf 945864779774967878) (lf 7852417093) (lf 7852417093)) (node (lf 2039929) (lf 891794097865015316) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 119857237147676) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 81370235961356) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 74770817318920) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 1062958370958917668) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 138551887888456) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 107764957872164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911015) (lf 891787498916200456) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 882803388063383602) (lf 3260709) (lf 3260709))) (node (node (lf 126455515504774) (lf 9298276000423524368428) (lf 126455515504774) (lf 126455515504774)) (node (lf 15638012101) (lf 1004410480989077554) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 891820483057057804) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 115456506216508) (lf 3424597) (lf 3424597)))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 136353804124246) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 122609103208522) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200363192) (lf 91263491948580) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12147990677) (lf 119858310889516) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023605) (lf 115461539381260) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 666607519426314248) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 7231889380094826070054) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 138553498501216) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 127556167467044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835899593) (lf 8707908112678497615880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162419) (lf 990889782341763122) (lf 3162419) (lf 3162419))) (node (node (lf 129205167055019) (lf 7896071253637961613364) (lf 129205167055019) (lf 129205167055019)) (node (lf 128656686538890) (lf 105015709204536) (lf 128656686538890) (lf 128656686538890)) (node (lf 1657395039200706664) (lf 127551134302220) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539297) (lf 8560199085085080240196) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 990900775847395398) (lf 2483101701)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 129755190755388) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 801722103438393364) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 8264916049926136627228) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 105012487553032) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 120959097602136) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 1044932977064558628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458901) (lf 105565330604086) (lf 12416458901) (lf 12416458901)) (node (lf 138001260044443) (lf 882810540257738772) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 8560090965708674318344) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 91267250454566) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 7379535393577343860780) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 1044940128051331110) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 891803990382395404) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 8560181064089500958776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 1044956066809086040) (lf 4765048839)) (node (lf 11745468561) (lf 9298276008120105762874) (lf 11745468561) (lf 11745468561)) (node (lf 133055538446547) (lf 990899676537126980) (lf 133055538446547) (lf 133055538446547)) (node (lf 7986798647) (lf 1062930883168141332) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971768328) (lf 9150422815860589019164) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101167217918100) (lf 74773166751752) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029609626) (lf 1062977062656868447) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 120952453562404) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 117660629778496) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 1062930883168428052) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 1044909887320457224) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 882798993238163498) (lf 3293461) (lf 3293461))) (node (node (lf 1315106069726666756) (lf 113261241024556) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57730333745223) (lf 93464864423978) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399416036) (lf 101160975794188) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 990899676335603772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989885118226436) (lf 123154966773776) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 32439284441139) (lf 119860189937736) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852499033) (lf 990900776048754758) (lf 7852499033) (lf 7852499033)) (node (lf 66528305946681) (lf 945837291514511380) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 9298167905236374257692) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 105014500835340) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 74772696367112) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 111058459639844) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 1835104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 108858027065380) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7748542312855034740744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 97864319991858) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 131953073193006) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044945627757707400) (lf 1004423675128807474) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 107759924707340) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 7785349180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 136354475212896) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 1044957722653294666) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 828755793682972708) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 127556167467020) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695256) (lf 74770817515528) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050849) (lf 801732000922091558) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 6715398563727063498796) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 129757338239012) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 81367887151116) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375413) (lf 882806686598266936) (lf 3375413) (lf 3375413))) (node (node (lf 1053937981860438154) (lf 109963242962996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12322920488879339945998) (lf 105015709433912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 81367887282196) (lf 16175194345) (lf 16175194345)) (node (lf 3260771) (lf 8560235113882099269700) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p33529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc7c98eab1f5e14f47d685270d4208542da88070b123e823daceab21b23eba38fd0bf1d551c5e01e805c8e271c5c6958eab0f6a149c86085411f5a42fc0df87550e32204439887510e261f0438f8fa10b123ebc6df807517f202441f485b51f52053c252869909d1430638b8d2b1d561ed47d7852721da1c5c6958f9307921ed429390e89ea7182421446778d161b8a339c6770d9219ca3dac01f1d551c7e38f87171a56149c28d8f531f2615047558fad07ee439c3a887130f6a438420183c31f3942f687887549ea73ebc38f8f52900f11bc23484571c563ea47d180db100d3d4e28d846908ae436c1fc471f8e2e34ac2938f531f260f2485e87171a5636fc00d80811e56434429387b10e3e1d648614f538e2e34ac6df801b01023cac868801500223ebc29385190a823aac7d6858b037e1d443aa87130e321fe44088bf91f523d4c7d186150a2e151c7ce83cd21813d4e28e90cc97f31a7c2da48078a3a115c86747179ea63eb46df85270e2e15047c98bf9217a1ec438f87591d56201c0df82131f0542f686983809ea7169c38b85610a860f6485e475d901a20dc3fc47179f5e149c28d87171d5643e47c9854100623eb400b875d1c5600a47a990ff1e06152487587510e261fe486e85890a2d43fe7d7871721f23e4c01880171ea643fa86ed0dd1f413d4e30a86171f4603947a950ff9d561d7471580291f5e1c5c87f852703821d4438987f921f23e4c01885411f5a4414795858b0a2e151c88550dda1ba0fe2882c7170a3243123aec7171f5e3aac87f90f91f2600c400b80c70a823eb4293851b01b23d4c30b91050ea21c4c3bb82750622441c79582030eba08ac781475d8a363ebc38b8eab21fe43e47c98031002e03647a980c70c2e149c2a08fad220a1d44389877704ea0c448838f2b0406087c3ae8549039600fc885cf9d22130f3c1c351079d563ebc38b90ff21f23e4c018801701b23d4c30b80c70a4e15047d691050ea21c4c3bb8273058a1fe428c858b0a2e15240ec8f02a20b42fc0de5103804a085c0e151018b1216c287fc2b5053e38ac7a9802f21fb036400b50f99f5e43e4017846f1c5543e638b8faf21f2005a87dc2b1040e070a87cc46f1c56115c06d8fa2a1ef162c10885b0a1df069c09447178e2e3e0a403c5411d5600b47c94717900e3ebc2938eab005a0ac47c985411f5a1c5c10a81bc900f201c8778eaaa1eb0e042da90f38f5e43c64148810a1df3ebc29390eda1b20702875c5270a823aac8738fac900f011c7ce87590e3e1ec429387171f5a15047c983bb07011c5e00585610a4e169c2a18717076e0e1a38bc7530e2e201c3a887130f6a011c7ce8547006e0e5c2b583fd0bd20f640618428a1d31d64864c71f0f620e023b1d0c90ec5439e85f81bea1cb082c0df4bf9876e2fe2871c7b10e3e1d640df50e187fa100c7ce854721bf00f41cb50dd88da116c86dcfa909523e8a86cc2b11f05435e329811505d143461048eaa97f32fe48688fa097f3434c5fc50d5818601aa869c0271b7d2fe65fc8faea15b1d440df4bf98a3a0054237846908ae38ac7d48fa3088a2fe47ce90ad1b7d2fe628e8015088a052425284430a4e14640368011001a2fdc5fc83b108fe0ff4054819707ca058c3e080fd0e26047414787511a560f247d5853d1d563eb485f81c2a15b129403683bb077a3eac69590bb0a7a02cc7558fad217e162404690ad07d1434628e80151f5e11a422b8fa9219f3e8c866c4a90889432e3e090c9906e1eaa863c6a11f05431611581d6a18706fc75550c188060ec285fc2171b7d42f60068386a1770044006806aa1731f0441b8750a16f009c10490b58a7606fa859c11d022e065a858c539056a070a857c653022a1222856c7c1106e1cb2855c689097942a62a985b785ba16ce02681d88a1f16dc28785b2a14f047c08c8196a14b16242da50a38b4602041fb50a18d260c8a84fc0d701aa065a35dc4fb0bca103a35cc6b90d8e1aea3b0c10905fe0492390c7210ec11ef63f487bca13b08ac12a509b8d8a17d44219099908a206284bc8370f81425638987b4a1271ed441b8804a12320dc3b1508f802a03f2846c5410719422e3db87c2a113042c0cb50878a8e0e5a3bdc717100d1c6e38d877a8f6f1c5c3db508587ce41f63e48766a0f3008400f801b003241e46c7907d1b2d420e2da87c1106e2032840c6e90be941fe29f907d87ae0e2283dc0d901f91f2638f87c8a0f3363c29f8d96a0ef20dc3ae47798ef241d64148764a0e7036c07e50718fe241be41087388b93043c08980168b8b172428d85c4821b04440868016a0db041c0828016a0d701440ec437586b60dd2834c079045a080a833c2bb20cb03641444929a0ca0bdc1788928a0cb251448fc2f3123d418e831844908ba3e42831cf9308a23e8a830c17f030e05aa82fc1a7021204b282ec13d02820fe282dc6cf0d9a05840b18196a0af06040c4816aa0ab3ecc1588eac9aaf0eec1e483c51aad3a4e749905720a936ce6d98d8d053e375282bd0571d8a0a4c7af50598d9e1b1c0f783269d273a4c153829105463a8282bc29505563a5282ad0551d27415c14d82b11d25415e75982971ea941567518f4d053e3e2a829c049009a065a828c44b08ba3982667d051199e006c00f8d7c999f41446728025199d414600e802300523342827c1a506e5) (ReplayFast.packedGroup 6 0x1ea438e47a78f521e9a3cbc7a90f2d1e2e3d4878a8eeb1ea43ba473d8f521cf20bdc7f502f51f4e3fa87d88e8f1fd43a3479b8fea1f4a39dc7f50e751d6e3cd875a8e6b1e6c39a472b8f361caa004c7e900111cce3f48732903f208440f47d190421f423b8c8210ee11f5e41787d68f0320bc3c047df905e1f7a413c83f10791f9e41f87e68f2320fc3c847ff908a1ffa3f2c8450fc91f6e42287da8f9b21143e6478f908a1e3a3c1c8450f05205e40b88268fc7205c3f14799902e1e623c6c8170f191f1641487c48e6320a439847f9906e1fe2388c8370e211b1642386c49007212c362480190921b123ffc8430d89145e3ff85168ff71fec28b47f98ff2145a3a7c8030a2d1d36400851682f71d340bd471d8e9e05ea004c71d00111c5638a80088e231c440044743833e13b428287ed107e1d0c099815d107a19fc35387eb108a1e3c15083148f8314c43e051d180660e3218ac35d06290c5e1ae831688f313c423c447b89e211ea200c4f30801140e276850289ff13b427f450189da1402828c46520a146e627b91b8a35f06948d7519986ca4662855c4f721550df61b1837ca2e713d48b9513d89f244f251cc3651471473e1849154a223157488851cd834644aa8e5c6f921a144e62c89138a237188c88d51038a6a440a861c35d218542861b290a084770da411d440f89f6103a173c36705cd0bae1b382ea85db0d9c176432386ca0c8a190c3650641123627c848c891713e4245448989f21222172c36705c90ba61b382e8890b13e4242448789f2121a286c4f50a19130627b84c0897b13dc25e44bb89ee12ea25fc4f7097d46c618391b0a15f13e485750d786ce435a8e4d06b03b2154c1ef51138aba444a8bfc10b22fe049a3c2c82f0f09471e0f48320a38b04fc0b251c3845a470603c81fea37f05940a084e0a37b012405581d6a37706cc09651b9829242aa8dbc04500a20f7a8dac0510aba0ed28d9c68b0d0a0a32055c0ab014e005a8d8c3670c92042417451af89da1be42815059828e41628d5d1ab089a119c2318e44a35b0cb48d451aba356116c22b8e46a357397c2378ffaa353134c8af5181821646028d3c19d065a4696099815ca347116c7fe51a18292027c0cb519f8a7a16028cec6f1093a134c8c7819f0fee05743a4c7a90e91466e0ae821902b5457e0d2915e894f04e43418433094d466634583228a0f13b42835197893a124c4b4519580620e2a8c9c36702120b928c8c7ef105b20bc416518f89da067c2698502a31b154c2be518b9c9a402c2279002a31337a46c2844f1be1461e738901108b240e28bcc62322f1269e4d388cb117e0cac4515185827a05928c1c6fd0b761aca8c0c4f90c9e0e8c245517f89f241ac8b3864f091545f65a28c9d08b2314a8bdc1b3025145e60728442a2bf13b437c850321b20dd24d3d15f13620cb44d3517789ea06cc37f850c864b0d94192517582fa061c0925173836614323b4c79b0ed145c60d3818702d145be06d8444a2db458c8b3516b851a005c0fa9169828e0c9a8b3c04503b1459627b84f9087d458e2ad85570dc545860d38124a2bf0cdc1a18a2aa2bb036c2214a398d160c9246dca5111b60cb451c437d8e020df28adc547007a15b402e88090e531fa4394515982120baa8abc55303a945561b181b106f9454e04c8228864f0d94193515186ca1a2c193514f827e05aa8a6c5a3010208028a5c4df085d4526296856ca28f01cc0f151458bc6177c292514380e6079a8a0c3df08120ed2810c86b119e02244da4feda042401c1e18feca0430f241de90208e5b4244396513f8da21b1c33a513d82161222842c591210a44e289dc17d030e049a89cc07703cd1ec63f487b0a26f05f40c3812c8e7f1fa439f51358c1a17fc3715133820e03740ec8521051135966b2846d08aa35aa6b2cd6508b635d2898c51f0a421a5a835c55d20d51ff6075815c8ed714f42a990fe8ecb1274281475f86c61c340dc837c8e971c0435b473983461bd427685d306c2026418887eb0fe22114410874b0ed6210c39c881f225e08a405d80bd0be617d40ee8549007601cc00d858b0a52079c3b387650fd220a438e87fd0ebe002428b81cd020218f40bd86c5026219e4193512f8ba60d8404c8226903720f441f881aa25b1bb41b9512b89da1bd428251298a621a842da51278a6a162c039910303ca42443a85125a1fe1bec371512389f613e41da51218cd219ac371511f80ee07923bbc8370eed44764e285af150104be09785390a6a405a097cecf0a623b42095c12b02fe04ba88dc0e5088d0b4e1af82d280b300841c0805922331c643d650d186b6434288bc0210701445602580af0769444e028823303ad444616b906aa21f1e74886c8450ed5442e41f8742a20f06c4882c10b025942662fa90990f9943fe34386850a4943e62cd85e6a1db0d8c1be50eb82ee02ea873c5d30be9438626e86b8a1bb14f42cb85c2a1b713b40d290d10a0a43663d287f38fea1fca868c1a506ed433e08481b1060604b2861c68302720c52860c4f706ca1a54371438980660e220b7c62301ca0a220b6c16d02fa05ba3aec5170eba16d285fc52f038120e60d7812c902306fc403c05b0e4b1d4c38cc8390e491c4e29387131f563aac29e8fad1f5e14fc7c9802d0e323e0c3e0c2b1042a070a38ccf830eaa1c6440887131f56)) (q (ReplayFast.packedGroup 6 0x19b258ad24d02b92b7e5a38b9f15be2c549628b8f1732118c5d252ef8c1e1092974c0750eb24ae63998090972b03dc2714b878806428a5a3cb47172a2e642268ba4968f2d1c2978b8715be2c5495c828f25d2474497752f18a8e0e4a974cadf162a2d1c2978b8725720a3c28e915d25d24bbe5c7802d03861d643d88b99168e4bb6016852f25d70f141c052e983221b740198387079a122a5c6c04707652e2603b859107d12b7e5c492b9051e2d1c0148b8d0eb21cfc56f80eca5bb01d40484b8d970e2d1c01492b9051e070c293853b0a5e2e3c96e8b9e970f2e1c5c652e787ae0e1296ec0e70322060c96e812695bf2b7c0a98b8c971303340658b9525c62e22972c53f07094b8e1b2836725c30394311828ca5bf165c2df52dd87ae465296dc60504a54b66968808c8007000400181e70ef209d25c3cb47040a08541038b869743086c9094b8797422e1c909c36506d2484a96bc32d13e14b560398090a5a70c4c2c59142a5a31cc43aa52cf9152229c19788b2a59b196c50852cb8786151c01e8398a2930eec2a39148a59315441d952c3a5760c3a1edc3db25854b1e018838ca58b14fc8e8524b8166492a961c53f23294b063078258a5734ae44885071a0e24a7295fc1910306049a95ec2f512194aee36786dd0cd94ae695c8b89168e0a5c5c652b986ca0d9c93a8b15174a0ad45a352b786ce0da495ac04503a54ace2e985f286bb0d7433f87fea40b068490252b188761232919c62124654abe0d9810b0a1a1b242455237813a48da956c10b024d4aae1e29148a553017439281c0a54f052c34a84bca54b1c14338409f813e028400b4065827a04ec0328061002d478e8f18376a54704cc33f8314a5431944176529f835a143294ec1a30a0d4a6e3ad874e84f3043400b827905d11d1640f8744a23b18ec16a4a7da23a29f294cd2991f6a197c82652998cb619847db52978ace25ca94ac145002d4a4e08a848ca52318e4332528f82760592946c0e301be065a945c3d924c54a261ee8582a42f25944989217110949be1b2813f032d478609f83268d07040c93741df851e49d47494139834a077c19586830272478418b92878f221e7a935d26b07014a162cc81fea21f443c1135283834a4782940c13f14711ff609a84cd0ff9490e0c491c3064d16163ff92428b07160c28c8584a1d7066c39d874721d5486690c927fa0e202ea93ec13f248d49ee0f483268f13040c320817b0f120b4a93cc6d3097949de0cf92188f2b1e540ae47d18fa21fc293ac0d9050949ce08a848aa4e3042c245478b85a61e2c401526f8c820b4a39ec6e9033616bc044873ca41f483c3e7471d8e3a1f523e6c7cd01791e563a387948e8713543a1522588020ffc2a3922507d104de09b8314a4db1cd43d9526b8ada49a63bd87aca4cf1a4c0f88326a46b0d9491a4043805e010c00b52659fbe38e42378fbca4c700c41c352618ab20eca92fc109025149760a084db02d5496e0a58324a49307bc92452598fbe1fba92bc81f0be149560d3816aa4a71f9c3f65251a3c6472a927c3030ebd49363a387a4a49717a412c52498502005a923c1e922a148560999214a48b04ec09e8016a42b0cec90a5243903217ca920c13f22a148fe04885b5247b1cd440a523b8406087291cc64b0dc548de2eb83fea46b1a3c19292338c3a1b8a918c5d7044d48be0d5914ea45b15b4915c77b0ea548a682e840ea44f1e943f98506a44b1f243a652238b42080a910c693064d487e1a78dd2a3e70d1c8f945d58676175290ec0990175486e36c823aa433135437585048d530d1c35452178266485633f8316a42716640fe508989f24222413c8270f3d484607a80ef002d483e3ef847aa2b706948ad51d9a3b217ca901c6f7240548363ad87b2a41744bc904d10d0e6d413e08682ea8d53067426a915a8c7f1a5426045d58cfe04cc1ae84d50dd6067c27687eb0fda1e3c8858827062e0c540ae815f0d521a9c82780730b16185c06585b1101a42443bb87f903ca09cc31f85d50ffd481e08482e8a40b0dd48f180baa407479c900c8250be51f963f28740a3ff36ac10b8f48a3fb06040c78126a3f7154c8fcc04503ad47de2a981d6a3eb15041c251f38dda0dd28f8c141097d47be2e883fea3db15741d951eb8a6a47a610b91030bef42f42da45f18bee1afc2f851e7833a479637b8374a3c71cec3d251e18df20dd28efc7f30ee5456e37c915aa3bb042418751db903e17d2412c7a7104947668e98506a3af010c03551d58a0a474e3f988228f9b1f3439b51c78aa6459a8d0c18f0259462e8e690710179456e1ba91598f4a1fcc28240438082010c0cb515380121d32899c53d0af943ae875815ea25b05ec400473d817617cc39e8824a24f14f48c6511f873a122a87dc09b01791fde3cb87f6a1b70394311828aa163049c842c00b002603f2827c6a70a621aa239cc3650e712fe61b3915890970f0c8ad4811803e2042424d1ab23151d963788764908f14c45fc484586b6436a421c365238d20fe27b91a0894f13bc253483d80ee421241bc36122a520be084913290530d6c8964821842e449a3fac591223d1fa601490b08fb314e487d437786b60dda113c361044d1416276850485ab0d7c16a422986c208a2112c36104491ea61ad904e86e70d6c1b9437186b60dc21b7c35b06dd0ffe27983fe8e3b) (ReplayFast.packedGroup 6 0xfdc10b81bf0ea242541fe90df089a100c7284e55834e0592706ce0d1cb64cdc1fb875107fa425486f84031ca94ce699c8e75089a39aa99dc6f322594ce699c8e0f089a381a99cc58900ea085c0df87510eb21d5484b873321e24ccc04692f5a5ea16c26c1cd85089a360a99bc1bf042638fa99ac14f09d1437e2a383c321bd4cce03a858907cd4cc62c5821122854cbe16b81d8a65b1a2c359532b8a8e0f0c2b65329855e3fa2993c10b090d4c96227844d1ce54c8e36886c90d654a4e3299292a643146c28c840307624c7600883f6a63300b40e1508380ea162484183e68a23009400f8cd884df07bc0a38320837b034c14b82752632070a001c0030a2206f43a890910eee09ba001c27100061c6c3ab81baa63712a48b7426f84e209bc28a800703cd4c663bb8750a62f076c1b283690392071c3a787110b0e01b410142f9858e0be298ac6990b694c4e3ac873f01d920d619789868f4f1e9c41a530f8de60dda390c7210f654c1e83b81caa607162c2d852c38a4214742c041e1839207843fc4c999932118c22b8c88993332642258cae95ef4b8c5768af708ae2c22925c36906c60962874c217037d42f61e4838098c71d6c0de4c43a17a16c2613c3c30e2d2fde2c5858917864c2c63d4af595ea2b8a56fc5470ad5076e56f8b8f03b52d9e2918202957b032c0668b4d25c62d9a555c07300ea2ec49858c2c9433008498345a58ec60e020edcbf703b60996132852f0a5a2d5a132cc430a762dda0edcbf715be09940ed8abd0b4a4adc5cf8c6318862b1c1de803d005a0d9c1b4836303a6075498f80110a3e15145f08a190c12094a50cc36506d2080c5e182050386306c3a883132122425489c839718f60ff41fb474d8a3e16fa2d2cadf17ee2af40ed85a5143200b40e087590f621d343fdc3c9222d1d360ed8abd256e2e7c55887fb0e99286656f8bf7143243a40e04a1995be2e7c5fb8c270a8e1d4c3bd8aab143215aa555c7530ef62b7c5cf8bf7184e151c5558a190ad943961618bd905792aae3ac872915be2e7c6138567256e2aac00f87168b4b2b7c5fb8b9f0b4a43945fb8c4ea1d3007c98e50e595be2fdc55e81db07c12f661b28367175703641464b5d8bd215aa55ecb5716ee2af45cf8b5d07762eac3d9872b256e1c5c54f4bab87022af60109312954b053c275474d805a1d340e047fb8cb62af21f0c02d21c9076e14781db07c22d343fd826b16a11fee1488b5287c30a3c1f087fb052609ac5ff47fb83b62f9a1f0c28f03b60a7c1558bcf04d70d9c1b192c284cb0994135828f03b60f843fd8b77053e2f823fdc28f03b60d9c1b187fb169a0a549618b508ff70a3c0ed8b9f06ce0da414f8aa517b10f865ab829f17a509ae5cf836906c609ac6138c4316ae151c95b8aab007a0f0c00f81c10eb21d4c394877b00b6492c2b5426b84ca2e7c5d58617264209ac5ae83e107924c5498143e1973e319c1f087fb2632162c9858bb684d74c841358b7b261e4c6a3a6c7530ef64522135d3210776151c30b836506ce0da487492b7153e00f401081d303aa004428f82031692162c135874d16c61ef498b83f6a6432e7c6318b77197a4adc56383bd15fe4c548814bab97564c7c5f04bab97564c7e1b2836706d24c7c0e950e9805a0eec872d0e9038109961b2836706d209946618bab21ca4c7e009828d0a420752872c36706d2074a5d5cb9f06ce0da45e98bd9169a2a965f181d3263e147c016836506d200440228203154a2eac98690e4a63f0d9c1b481d483b70d941b38369050e0a14290801303b516962d28c2714330f0c98e45a5973e0eec1e48a1884cb2e7c1b2836706d216946218c6316ee32f495b8ac7077a2bfc88b87ab0f661d6c881826503a60754008851f0a8a080c3fc858b17854c5e1fe8396981301cc04645a598124c5c2d2931da56e2aaa2d2c5a526374adc56545a587c2169298cd2b7156916960168b9f256e1694558909507761eac1c047fb87c24c643fd87b70b4b2e7c1b3836903a6075495b80370022147c5588ab507ee0eec1fe908687c300b498c83e10b12169498d82650e9e1d6c0df5319973e0d9c1b485450a8e076c0228ab08b4b1b5c1b286e106ce0da410293190a3e16940ed801103f54c6e0168b9f03861d643d883810776286695b8ab084cb0d941b3826504c6286298cc36506d2081410581fd256e2a8a98bcc0926274adc54f426b8b160d941b3807707021eac3fc871104da09ac50c4c09973e4c4c6138b5d005a0f241c087b30eb642fc14b8c08a62b1d643d89116a6274c4c5ab8021078600f4983d30707014c36010930ca6270f0c01e801f261e1c9485f9311852e300a987d30f0786445a987c01f0a8e0f0c01e836906c61ecc3d6872b0eb61dec02d81bf0ad602cc10285e904ad4c361e1803d0e494c2e1b283692613168c040820295eb4c240408af4a6130d941b482030b462bd2983c7b30e560172982c725037d2fde56f836706d22fdc28c81d4a607007c14f90bea60316441f352ff851e0a1a97ec00f07194bee28f83f697ef2fdc56f52f98a5e48b485f47258e4a017297bc725037d4bd61fe80b30bd210a2979c47707252fde1b38369071a002c0e94ba580121d625cfc36706d2157402881da97332e645cf8caf0cba32925cfc6610cbe330a5cccbf717f6196c5ff4b8f86ce0da48ab4b478af2))) (q (q (ReplayFast.packedGroup 6 0x9c5b883c5164d1d263a48802964f43d434c936e8e3b162c1088073004e1c72567c3c5255649a41c0481396fe1b562728b0310262e8c5a086d5159e4d5c64b46d589f213ec2a485470da92b3e567852f09ee13ec593858707e52b3e9ba8acf004a2ebe29790ac964f1fe430a8ccc902300ec4084a9d953a0eec5934ba3974613949ba8813159e0094581852f21d2162c27a84fb0eb21d5439990f118124c642d84ba389ca4dd44098acf17922e8c10e8baf26ea22749b9815917812e8e0a7802526ea2ebc5d187590f822f325d1c73309ee13ec1fa806d01212b3e10b82091791204e9a884e48e3b13d427b8ace8d9b425c99944e58e3a13dc60e84f517a230842728ba30d9a01d42c48b030a522ff434c85b510261ccc048814f09c52ff69b7871c9747321c9ab8c71089a31da567c7b30f5e1cd487880910b6a053c9b84aa18a9200ec0e546cd804a006c0138b5b25162a82272c4e5004a2dfa272cb0309ca1ecc3ad938316fd13963668acf190613945818b7f0a5e42b45d180750a5e1c440df80c70eb21ca43998bfd006642f46264bfd974613d427d80fd029e022c02e80b3076e109a366c4e51606064c36681850db631ac022812121da19d46568bfd05d624a43308a1098d700bc9ab8c97195a030c03583d9089631325d1c4f909f600f401d86d598d646d45d144e58daa1b3427a84f70d6603dc2724c2197a2331c610821316fd331e10c821716a92f4660e8bd1198e48fc9ab92eaa47f084c6638c2526ae115c6074cc7a6aa331a5e8cc1d17a24d549ab937e985716641004bd1a6ae0094581852f26aa2f4462990e3247d2f460128b030a5e4e149aa8c2b247e1ecc3ad8c9305622f42615cb030a5e4e149aa86cd0db630c461b8c2b17ae186414f8c930ea21fe42c88bb504364dea9c2d35516064da4478821b26fe14bc01293850ea21d643d8923f1862314c61b8c2b176a18542c887f8a47f48fc5815385804a4e0e29781bea703030c213537f96b64bae5c2845716d548fe975923ea6f719b49bd537d834a1be41bb90d9235d4dee27c88f509ea23e447e8497247f30f465984571919307660e871c953b13e427d83b707920ebc0238a9c8e3b1c7459b8b4508be2cca38ed23f26ae1c74224845f19391c76659845319190ffe38e83fe985713e427d85490a8e2e448da8c2aa6ef4d5c61b4b9b89f213ec5cd91b518b931be27c84fb175246d4637535f81b20a2a5e8c29f17a14c6605985e9085548fe9ab8c8f197611346514b9d973a46d4630512389ea13dc26684d314f1331e5ad8213180d32de8e985f2963b1a9458e4c938a5e00940e14c7f8a764c62623c03f0a960e5a5e3c7c526652cee8c886669607324c6238b03196e4ddc5818cb71926311c9ab846b16752de6023912296072c0c27b84f509c613845e38c93188e14cc5bc8c7f0b12169c03a802726be48fa649cbc70b4e1b5436684f509ee331c64953798daa1b3427a84f7198f1acc2704c93a6f2324c6638453196d4de69ab819309f2061427b844122ca003c28e838b07b2049a660c4f909f633029bbc4511925330602383cf075d2f1e6608cc7178e32dc60e935719264d5422b8c46a6ab15048e84c1d89ea06140c684f726a92f1e6638bc708da2cea5e3ccc726ae114c6494b7996064dd45e3807326a233042c584f509ee2de429a8217004a087460e937709c648fe34c8cc1029e48fa9bbccc1042e4dbc60ecc1d19821b543668185031a32dc35b816b0d4a0564452537589ee13ec04085a307f54dce27a84f709c54dc634c84e4a6df13d427b84e0a6db13dc27d83f507e600349b5c51b07194da627c84f7223548c604e9230a6cf067c9b08504a1a31be4868910f813a175c8875365832606140935363a3b60dda9b0d1d30be94d7e10c8c1ca6bb1bdc1b851dba3b61e8a413c8270d4d4d6e1e483c3187a31741d783ad001614641c5535981b6111a9abc4f909ee4d4a9aac16509c54d4e06d844095e70ad40e04ae195e646d4570535189ee13ec9a7c59707e54d3602383aea697272c4e284c713854d2637f84df253d4d1e034825aa68b1a540a58326a3db01448f6476589da134431587652322199233bc6fd0ced4d0e934856aa6830f1429686610ad94ce601f81caa653154c9974d15842e1fa2673c2091a293396673829f05423392673cce7056a33ea706c551076103b6018803301da33dc01880331c194c96158821303854bd62cc85c2a31310742754e5b8c12170a6fbc59707ed03b622d80ec9b07168c1fc4383a45606fa076c031089e35ca068c031006600640068541070614fc068844f08b635cc006801901a2116c21880ed23111cfe10a8dd481db003400c80d1089e116c775800d00320344076845b089e411a076c00d0032034422d8d830a4e37dc00c8217037e1d5487887590e661cfc3a89097019a396400c8fd1055e03b272cc58926664bd40464df78032149c10b81bf0ea2425422d844f0a3600341fb83fd21be4c848124d83a09a3bcc6fb93291b05023603a808c9b07440c3ac873f019a00647f480ed82a603b2068cd83264a39a2038c0d100e21c426c1cd8319ee38362268cf09b07146c2938d832672383472c8e0f1cba085c1fb81bf07fa1d4484a90df0806395a72cc51b0a4e11347038e5b089a396299fc4e1028213aa99ec4e109d64cde0a084c09cb7) (ReplayFast.packedGroup 6 0x3fa29c6c10f08894e2e7238e51077639a29c4c2771471456638c87149fdb002c1d847a98df245643d44e0b8dea141a27fc6f509fd380e5cb8e0a97372e6c701417982f210026abcfed1aad4e1e1e483c31d8d4e1637086df0db20bb418c8196a6ff03840cb537ba122450a9bcc6a50d423eca9b9c14b028611129b8c01f198e0f0c01e8806a6df0454175536d99a636a41e18daea60f4c1c3a85027803e00946714d779aee404c1de9026a04700b48115273a4e61d4299cc54b2671438e9468444a047438c6384c09804a408c6045351804a0004811d2d1037d3fc67f88d711ab60ee46a74ff1a0463fc41e09008a0470ef41e3902299cb339467b829d1a454d0e85c83e8a6831b4c36586b2a33b03ac8ce47438dd61d0a997cef11a120f247674e99861a160a701ced91c060a8474c5319a1b60bb259dc6f11675446602881d680bf446402f52fd8b5e259297bc03b00b14bae6728d0aa5a70dcc3d386668ecb18ec3b24d579ade355c6a552b79aba35e41dd8d50a4bb25cc92e8942a563392c5d48e72a5571b9c3168664a4ff49fc9558d010772340a955c3c1078e3b1a954c1a524b94a8e68583bd1db149fe6828ecb077a3b4a2f7c6ef0bdd40b6841902ca4e742443fa526987860f247f851afa35e43643d4525d8df2489c3d45253802a0fda91fc65d208d2cee25080939676141a047c63b0ccd00060498001011d47ce15d8164a39f0f540238e0ca2fb464428349a9809e45aa2f7c63b0bde199c416881c933b26741a08329135126764ce83351365275e318862f13ad45b606e8288a2cb06a40b250f5808e0ec2874d34307011c863fd8721154143264a3834f1101431647f8879068e23b285ec82b0cc942b600881fe9717007c5c54acf8a5a2b3a0dec61903791e262788788a14b14cc87a4c598c96316221ac4c50869204e03988128ecb1b9c3b24743866a1d0a829d2b722d92f5e2a68bd696c303845b04aaf83462aba737c02521d119de1b286769c4315249a04e1d8a664292666c20f25a531c629d8c7098df08446374cc7803e4e0a288c02d0a2132b632592b099470cec9514c97833a47ca643c1ad24b9320e0d991048f531be43d44c778e02473a638c02d07011fee29687fa98df01cc2c581e498d712a41fc4c598b92005c1d2848a989b427c07e4c378a5a00b40e04c318ca649ca610c54d0a9e1b8a17cc29305f130762a990c48ecb12743b24c0d8c760b4a605c1e926891f4628287d108012ff60a084bc97b7013c1d74bd78b2614f42924bd18aaa0ec25dcc6e10db213e4089848b176b012c0cb4ba988d211bc73741cb8a92072a5cdcb9b053e0a7472b4b9b9c3a0ad47b64b97972e3dec15a8e20972f0a7c14e8e7297273fcc14f8f608007076c5fd8bc317c2081c18982c700052e4648b849b121d2e2e97b805696f3458c82981d896c306340c58b4fa4660a2a5a5c4fb014a065a1fdc49707f52d06194832d115d0ade12f82b695b3168c04084dd07f117762ee8524955f026493f91cc908b1be442247d381361744200477d83721c34286471d8bd210b238dc07f09620fe228bc6fb0cd914060d590ec88e3119c2328c52886b123c25392530a010fee378929087c7110428e92fc858b0ad41508b4e84e70c0c09440e9886a00a429780e90daa2dfc27c84f709f611c45c88c53056a116c61b911b088245945eb80c7002a004c29086130a460fec61883e3155e459c16281d704e61c6c28b822b0b222ed2238c435005214bc07480e70daa13e427b846f077645f45d4911b088245945f480c700261484309829d08e209cc16281d887c714bc01e81c10ea2425438887f907c6437a238d0c90ef910d60748b5b08de2e12074c0e90a3a459438e854126f103a696386d509f213dc56c80e925fa1102074c0e91576113c56040e981ce333c9b6837f01d22dac2278b7081d300f41e184c316fe14bc38b884b0e461cac38c909510161d4c86f83990ad6070424986390dde0ad415782a901d2199438888330fa611c421a87f907c63032570c7bd0eb12b6656c8cbb08ce328a56cc46d08c232ca38ec71d08c21154646471d991e113c65146d58ac21b545c546db85ae0c3a36ac6d501ce4d9236ac71d18161c745b08ae10db614842b0852f0daa2b6415780290426054c98981c295b313e427b80c7019a111c5a0471d87a62b6236dc56117161b6c5a593691682113c5cd46db96f22e4c02281930db6097438e82e903b11c765bc8b9322ce47e45b0871d0a5e0a7410f8b9304562ee45708029041201cc0e1875121221ddc0f28515172d1c762b0871c979b039c0934bc985ae0a24009932e969713e427d8b4a96ff151c2a48b7f17352e8e00981d8972f0b1416b8bdb019609ca38ec1210e392dfe2a3854918de151c2a48561089a119c5bf8b40971713945704b7fa6ae1c725a5cbdb236a2e2a5a0c4f909f62e5c8da8c58964f0c941004ae189f213ec5704725803e1c9258ed0770e452c662728adc95b313e427d934c953b00ec954471d95b2139627293510e39204e106815901211c762728b0310262c9c58e9375163214a49b68b23004e2a7438e8380963b2c0c4098b2709ca4dd458c8b37163a4db45914b1d8b1608442948027153a2c7487a4b2790261b542728b03164e2dd45a0936d16b52d069ab845116d52c9e9ba8b4b0b160844294936d16b6)) (q (ReplayFast.packedGroup 6 0x4eec28e89ef0a8214f405180c5288e08bc35a86df057a4f241ef86d905d64dbc8a046df8da61b2c9dd86b5082a27bc11780c50db214f428b82430146107c1db85a70dc21b7c4d482bb213e466417f811901f2065c07b84c301661b842e586d909c612b441f8489002e00dc4508997a32e258a450d37f134e228437789970be6474c4d2537f9e5a4ee24d4c6d3277610544f780c50a8214f41ef80a30a3a00d4160937f024e0bfc4d45141809e4502412c825285d4c0603b9300a8db113c23090389cc3119c22f844d1cc13cb66e68ebd04123cb2748c31303793a1e7488e8308ae3a1a8dcd1b91bed508ea3691d911154f26a119241279151b68ec9203128122262628888a8d7083467c54698a824eea8a9c03f22a5511e2ab9447046606d4129546788963b8aa32c45b1acd518e29b8ef2a41b31fc9068c70a8c30b0c16b82c0a8bf14bc826545d8a6614b477850138a5e14d429d9012a8b7152497c48a19142293aa2cc93b12a6480c44154578a9a515629e857e971700ec5c554539276254444191ad125d51464a0888b065a24ca9f2d3e5093212844b4544fa32e2552a26c3272845512e49389750bde25caa24c955093a25425dcc3ad17a24ec4a2084ad1771511e119825303aa0bf41be4cd399a6082c6684f4b84123d2a673cce319ce34228ffc20b23fd51162948533200d510e29a85291dcd40f636586d90ce1201e00f880703813cf67678f3d040e3f0a81ad06d0259402622584631ad5017e88b802100bd400681a9009202e11348005035a06a112c231903ca06b411c22b9034a8832f449d880130889367e01e803b1b3d50fe10b85f681cb188c07251e78a6604ba4d2c9a5118d267e4cf88c313560cdc51151db8dee476c8f350f98fd6443491849a5944e0cdc4d749a3a20a27bc096812b020e03e48e891412836153487c4997934a268c1a1832d108a0bd44cb543d81f2506a4cfd43d06860cb44cf543d91360cac45b543b8da6138c89b84c0a873374410b8ec09e67374c79982091d85269646c88b92872227245ed28d088122864d288a1065622f2a1cc32b22bd4d86705856726c14ec636c855527624fb2a1bce6108ae3922a1ac6d30db21892a19c6f706ed50c629d9022a85f1bdc2f9542da44e472aa15c3bd1bc5476637a91d8a1b3069437c850721b24a0aa14c9a311760cac44f49a586860cb44d249a386860cb44d14c0984123022a13d427065e0d1c45d5427947a0cb446f542583d24782a11d37f051928fe14682c08fef49dc3fb9214917f28fc1978347117d28fe471832d147d500e36c9402a2fb1e0415b43fb8de2125c8be83faa8431b2c28684d90b35507e1de8ddaa83b03ac15c541b830e063c041906c8b37166c20283f2862b1b8436f859d04064fdc03c819682eb30340ba8314a8330cd451241cd807e073292dc6d30d961ad492d84e2a82f0ccc19a88cca3e3136c8f849e1813602644f047878ee21e1a948c7a7252150562c985bea827069428354118b7a1492049c6f10c72125c04940e581ca1112a07c4d90d61503607b9160a81703dc16153db84ee4f6c19254098c760bd496954078752014aa02c3bd2049500e2049270a8030e8402953bf84be4efa9ffcf9d1f560eec7c953fd8666288a8f9c13f23e60c929fdc27b05794dfe37086df01ba4dfa9fcc1ef01054fde03e93eea7eb231c513833b14b128a619788b893f70cbc45b48c98aaa0ed2458c8b113f628a419988c894af1bc43798a56a5a71bcc96940a18142014a9f9d3f3078a0f2c69a53f39f820f1c69f53f19fb63ef41e48d3aa7df167410153ed8aaa0eb29f0c1b70a1927be28c89eea7733f6c75e93b91a752306194833f068223029efd3df09264f828a0d1410aaa0f7a4f7c51b0bcd22c69f688b1065a27ba9f6c33f065222f29f5c59b07ed4fa6005800d01610e4602583b082f318e41c8817908f54f9e2ce81fea7cb25d424a896ca7c701f40cb51d3a3a613fa7f6c6cb0db249c47f6850ca7c3124452453df94aa127c5214fed8aaa3fb29e5d06d2796005a861c25d21854f7613b8a3927b7061c17453d98792337a9ebc00d03fd4f5600883b0a7a7131c505476583461d929e8c59d03f94f3e2d78a12a79b1e6c3d2539f8a9a15fa7f6cfed273d4f2e0788124a7570bfc9d54437886e18929e4d34509c520a60ce834710521e9c9da53c78a42148c2f3525b84fe496a44bc89711260cb44c24897867e0ca444b53c585d20b9c08881d6a78715342be53c189ae4efe651833b02661e529dec54d0af54eee2c985c2a773007c4038cc68bbb17842ee53b784fe0c929dac6e70c56199244cc34d113126de9d289b7092626ea9d9d27121ea320a9d8c489090a044c1d853af8c4614929d6c109060e20e29d5c27b240d4ea61598eeaa74f0a8474d53a58922127c4e853a39daa0ef47664401813610029d0c56711f54e7e87a83ad07624ab40098bb902c203f29cec14108894e36245938d090929ae535862f140d4e6e543862f14254e6604e8401820610029cbc63114211d061ae874088030e443208400a72b005400980b0a72709dc86b5391822a0bb2975cb9717360f0c6724479820611e274fc6cb0db219b2701c6f112f12e5e5cb8e031d3e3bca672cce525d517be2b385ee9d3f0a8415a8e9ea41f341c14f8d1e8803483c20051af89aa0d1c8d7538f8c5a) (q (ReplayFast.packedGroup 6 0x2a6e55f846715352cd659a84671941432e22f846d16610fae01383e521960e0203bc4f309de01dc2c883eaa97b147c2e154bb8e0652e6323866ca96f42549788c5a879f00c41e7944ca96b085489443e589e613bc1f252f189e613c497843e580ea0f92a59c0db002d52c601e8394a95b12b422284410c9649c2030c06110710fa62c483e8a4b3006c02d4e0b8ba2134c9b3447b9c16496423d4f3b8e0a45ca3d4c1a50f513cde1b386490dc5360e0408d828aeb0144a59456f8aea15bc2924e1ba95a0ad414f8e1a9a1f3cdc79d83c31a1d4e8e6ed8de1077637b29c3d4b1270e4e8aa59c55d076152c66838d010776340aa57c64f091552b670082a11d2d52ae28f851b0b0152a6919828694d74e5c53552159a3a346c1dc8d188f2b04cc3ca9214a72f18ac9cb54a78c3e186c3714e0988d211bc70454a58aa60762948c1a10de64a441bb415f83360d3c044815ea85b1be4a1654a38a7a15ea3cfc15d22161e7c1b7542d834a50b2a50c6450c861492a08c5b928210b4e0d082d2a93f3e8c7d784571f25527632483072549526e1858582a3c70c1c5fc42d3a3c602f2130c26105a5525e2b99496a53b1bd494e549987da103aa4bc57721fd525637d86b0a9270f4ca2654918d8617d2a47cb991421523623f804f0765522e323848a887b10f426054898a7e0e2aa43c3ad27da52162ac86e2a90744ec0b354818a820e2aa02d00b280a35ca0bcc49902f151fe382850ca8fb03d407783690156065ca3dc13d242151e634386b0a8ef159c48c5475a29a08ea8a0c1a12281486e90d82eca8e7012c1d7547183420dd23efc0f702d905e62e886ef0ace17d440e88230fbe05e2092c10902494c4e0149313038105e63cd8178a8df51bc4f98345140d51be19e834b149548062e89200a8d31df412d545d97b6049aa2cc5190a3e1702a2bc18902d120d64c2883513295136023806aa89700cc1c354478b3e0fcaa20c5950b814d861848500a6331bbc9b05283822a30c485791192631489e0d8837ca3cb1a2443747918da2145a3b6c6f3034a472c2509226862f15d42b790fe82e31db488687910f3a0c5c0b891e4a46f48c491b879b0ee5443e8879282a4031bdc9008370a87b3a6412d543b8aa20f542bf542f8a7a147c2ca91210af92e965d281baa84f1ccc3ac81baa847086c97a53678dea4d9aa10d045078640928b2d33f22ca13aa9fac92f11060cb449d49479102251c19d892ca7cb509c9fa53e192e225dc267888a9113134c444496d892225b2032c1af01ee01940b2516983de45a29d7c53b28b9479e2d391e694af1bbc52b50bf803e42fa737c5351cdd4eae32693aaa6df194c9b751198aba4462656c10f19590ffe27983fea4b717942ec8252a3ff4f94a274bd188122f427a5c5f928ad3cce2aa85248a071bc42814e8399f23cca6d3cda7042e08447414da79b4e082c6c74d89910a24c4196893c99f3362467c4da59de23d2c6fa4d898432083c10a8d8899f333e46c6820b1b4933e610b8cf8a3ab3ef41f08ebc8a9b15342f3508d873a30c25dcc6f9128925e642491ab08ca112c732496b9d8237441048f30926f00c484648258a82465236fc07f096a05322eec0c30bb90f8629d83e08bbb18042ee45efa3fe2ee22eec6cb0db21b7c12485dd036e08fc20c89ef278e17bc20f942127c240f49a4939f070a1364a20938d025620e407c906d283607bc41245ef8dbe177411f8419278e27bc12486d30d96172c36c82ef083e0c2c17f939f070a4f844d384d9288249c42f785a70d6520964a48d5727e64f7c412832d093e24da412c49f111d17be2f791d51aae4f7c0ce882512f212644b551d59276254c65bc19d104917be441888f110e12642f788829347052c27144ff8dea32dc27f45578aae07522f9c6f523aa17ca4cfc2f512432474196887c8bbb1b4c36585dd0d65178649d895505ea24822eec5dd0dbe164c2de899f084a178420286d30d960af4a0586b5275e50ea4cfc5dd082a1b7c0d7821b047e268a412c825286517769a0830b0dbe508c212899f0b7a0bbc12482ff0bba269e07b94288bbb169c4d3925b0bb9269e36986cb134e130c35a49a78b961b649f889a724e24f924d3c9a71352512aa11c6df0da61b2ca11854d0d66164c11f84150bcd508e36986cb0d661b7c11f821b0b26105406080c527924f1ca1183dea85344ec8b254238da64d5416082ff227651324d3c9a728a247649be8942a7e324ec4228950a77314bc1e1803d100d4db647688fd05ea23a2740c963127a0bd449146df8dbe4d0267cc21104323a02669ccf919a547fe8ff8e890422364a7a4c93d108a257a67cc211042e33e25dccf491bde082477446df8b261b7c9f881b728424eec20c85190bce0b0c117943d1071267e20484248dbf1b6436f94570a2e164c36593f1036e4f849dd94690832136428c851d0bce2ee4117938d133e355c93f93a527e6084c103936c933f4fc49dd86df083214642c985e7045e090c9a485a70da6172ca2c93b9133d4fc636f84250bca31dc12953c98aaa10242f349a5a85226929dcd199064e0aec89d537fa7e64fc292ec94111160d0c47c51d3927623bc1a18882a28320948f245ef90fa223c2f7888c99b7250449382f512e926a60d2819f1101269ea11925c9143336c1dd8ce0907f0f241de90288dbf1b4c365841f082a) (ReplayFast.packedGroup 6 0x84c6f48bdd0c2e0a7c54b81db06b201cc1898b9d2286451c89c8275059e0b442c6858f044231cc067835119824cd26f4d2e31912115c65749dd93ba32ba6d8cccd052e42443a8910293bb30445b6802d08ae32249718bdd1b62185c29985a703b61b5c1b286cf06d21a8410a87c10d661d443aa877721e23874639930b177a162c1898b9d0ff207244ee4db1853630426d3c5230889330622b8469191212a464f425f84be3d3265dc4f92471323e919828c989f14742df4c498462075a61cc483076905ce29c9324817f00bca5940b9817205cc05f47a38dde1e843d1882d103e52443334c33830e0c923e6c09b0f9a1f4a616c68f276d300e345874a836b1c1c0da90ec97db07540e9851f21592f7e0c3816482eb0cd40ba4bd38c1217125d8c0af294e438a5d2c1fb00f24f8a5cec617062609c25abc3050c9219d258fc4ab087d2bb628f852305164f12555d39727352a564f794149333165c1fc49839b32081c6d849818432362a4bfc0e5057925f670d8f67053a393249ac53b0a5e3e5a48ec52d28c522564b1856712c1200622584631bd11a7601281c325a2022a309c53d059a16fa1b6cf931f46116471542cd8a3e146c2be42cb986244649b742698c920ba20f0d24502c905c66d38f3c80e3300c0f0828f02e22d5c1b2836900e22ec4984821b185a312457685890a6a47a43508c4e80e301c41898bd317be30e2038c1e106ca0d9c1348bd325c230cc03882bb163e116c627407186ce0d941348bd325c230cc5ab8af7004a2aac0f0828f02e208140ed8a9506b22fb40dd87510eb21d5c84887330f32078c0f382230442163c30981c7059a0b2c0388c4f06a205440bd880106da1a741a9435186aa022c1a8869d034244b2309c36506ce2472134c26916ae184c0128aec8c2707841478171040a06ec5ab42698ea209a43bb909103c20a3c0b8820503ce001c5ce827484d31d443bb81e1051e076c28a858d0b1e162c13882d106c60d944968c49152a0d641348609126909a637b858483c32d5c1b281e104d2300c14b890a84d307845ab8aed004a4c440f08171040a2d5c1b2836918060c4c5d89309043630b46248aed0b1214d48818aab23d21d6419d92b883c30d941b38bd3189e4b8493a8c3308b62c7a0b8cb5706ce32ec647817115da2aac0128613163e07845e98c4f056a33044c141e183b60d9c14e81e104d2260a309cb5715da00945558c8f02e232ec0ed836506ce49d45e981e111d209a6133825f038e2e920f0c36706d225f412f897e82e32bb41478b5706d20d8c01281712206070c62492db04c905c6555836306ce09a44cc836912fe0a3c65d8b5706ca1d443aa909721e207845d8914d242607f46168c490b0e14d499991e907d216c4918832f0cfa05c20f0c1e117a632ec1898c0284d307845e9828f180632ec134826716ae0d941b4836306262ec490981fd18922bb42c38535220600948f487510eb60cbc98b898083c30a3c65d8b5703b60d941b4836315ee00948be8b1f05762f645f68c030c26148c62781fd0a7206ec5d887510eae205c44a922b03c22602915c32f05ea18ca44ac36706c6266419680f7112945f61b3828f11d233061b3836525c230cc5ab81db15ee009455580cd06d206ec3a88711038e239265dc36511d6323e6018b57042a081c6249213176131e620191ce98c3008c0a98090988314d46218e6e982f15242b54bdf86ca0d9c9708c33089a313a5e0c36506ce0aec1424b9d8c2e313a5bac02f189a05848594afd82120d9c3718afd17f12cde08483670ca64dbc3718afd85da0bfc18e8b60958b175c9cc4615a8221aca074c58b0b69031e91e92d480b701cc388400996ea016c56284f709f6031c620800918f20fcc28d92c68013016c56280c7188200242978b3680132bf403a805b158a031c6208cc118c2009460b81bf0eb218545ef8009007e03a459bc3db160518561ed84e4818f32ec237845722fa2cda02dcafd004a305c27c84f7173a32ec29c861500b631e49ba8bc100e606fc3a8922b18821c4422b80c70882323a915cc17004a06fc3a884f709f60fcc1fa85870a3600341c587f907ae2dfc58150238c1e10aa02dccbb0a722bf403a8b9d004a305c27a84fb037e408c3a8875918821c443948bdf166e139429f805b016648aa02dc05b076e0e225cec4f909f600ec01e8b9ca52b11dc965522b8c1e0f5c2165023982e14ec81183b709f213ec1e483bd16064a54630517da6ae323a60bcc1704262bf25efc0cd01962f7a30ac6170c2a2f7e5ef9369191d1ff62a092de8fcf091421447838a760f1c811477f8a5e331c915932a856f4c1c0df417585e6097c31d867f0dce18b40ba877f105620ec15b92ab08c21a9a0bac7830f1e05d23c9c25f194603ac8be8792894f132c25347e5899a1ff43f284a68fbb1f9c3ee45e386d2178c37152958aa20eb20a4c1492529536e03d83f6a9b3042ca6bc1a7024d20a617a8828a9ab052c34a8324a9a70c348aa54d18aa22e323d3c7a70cc5533e18682589673329c2338b38966b432c59a54cda99a118c22f844d187e12a461a54cd9876115c2348c8b09523282a65c30b0255532637d830b0ce1531ea638ca6a49b17649cf4373a49a0dcaa63c463188918fe0a5863e8d231a343488524a98b1d6c73754c38a9e192c29254c184564462a5fc4691941))))) (q (q (q (ReplayFast.packedGroup 6 0x63459b552b8142005aa94c691063e0532a93c6890d654e462a99390803b007402e54858aaa5212a09c0e70262057202cc53300b14f8e0c593e29ffb117c7fe48c186d62302130c10104c13fb60d98fec892b125456250b5805a42d261cc6f928252c7e2ac8c38923b187c58f4173804a05ca21ec53b12390496181812480c3041c0304145828a10f2a01c6430a2d163e1e6858e978303645e04feda8063fb23c4c35f0f1151b6233946ca82f0ca4a0b5401815a5002a92c7a506dd097e19482f104bd548e08482ecaa43442c3f69276aa3f009c96a551d8216522aa8dc09b05a517ce0d285f2aa33026ca855257834250ca418d2571061545e2e88cb6aa2b063c11d44a78c82129aa89cfe51d7e0a7c7ad55118d121ad2a87c2091b6d543638590ec8bbf177c11d550b8de60b4a990c6d10d924c8419255098de2023a9f5c5e527d5541e0d291ab8ba24d8a424c22b04a5157e322855e88b346ac424897908b1515e0c09456aa0b21145204827806201aa1b8c6ed104e0dc2a81c34111b9540626a8844a9ff1a3c349856ea2a7152c8a954fd804242927fec463089a3ff2224c45f08ba11248014a8f899a135c2698a8ea9f70cec4fe4869833e06740cd8868a9f3182410e44bb898212ec34484eaa6c71bdc9b154f78a7a16faa7aceab1f5a082c79554f3861a4c5aa78c3c31f192d1e3818b46a9df349c1dd8d2ea9db0ef41e48f9e8867190421954eb8e0e43b2a74c17f21d9334e6698ce6a9cf1b4c35a4f4187923d02948c62f05ee4a42a72c68b23051f7637e868b0fb9456636886b48fbb182435944a788661f742534479a2b20172219c43308f1538e2e99366a9c30bd43b645018e1614028d2c33b2349537e190832302fa1b1c87654dd8d161ad2724d0511c92113c7fe4fa788923912660ccc108c6112c7d342758c3209d2a69c1a729670594a48c1870251518e0d391c49bbf1bb41694dd99fae112c7e24801900237642268ddea8932c54a3853f9833a04d40ae53f380ea08242c881e6a50f4a1c65153e3831a1b8a9e2c2171d7944e66528dda8ef3182412d427581a60c4c13a877922714ede09f8320a75f3f1c1dd8fdaa7370a8c63f529b8a6a162494d81c2a7333fec22a8e46a59f0ac41578e6c91834b3c460539187ba15fa9bac01f0a6a310c0df4c3384ee0b9c17286d118654da636886c70ce14cee37d8670839b152c0e644599cda116481b53358da21aca2c6c0990177068c05d453f8b1a14fa996c1a30be54c96184875ea64305f487653198346476298bc1ab06f9175693b87430ba94c462509318a617060411d5307a062401422b9040a53f1c2494f46bb815e1aea0b4c1a701ee05a296dc2b11d354b5e183925ea5a3069c93752cf868e099a460c26711824b5a95cc4d711b14aaea24849b24cb127c4ba4dfb9c7e3b0c15a8fea85330a64158853e85330a64707829b1bf50a6614c82b31d4148fe44493e0a4731abc35686e2a457100c6fb5213882e43d28f4d1af1105478e2ac86531719059e85981669c37051c9fc497d8ab2191c5c647d19c3625f22ebc5930b2a1b8a04ec09d0bae1f428bec4d112c9387e7368e07053e387a8a3c2ab05463f7a896c49d122d438e37d8674a15b3b2c77084591c0d3d3636c86cb0ce93cf680993af1d9e14a47664269898245e41344eaf9dce19747754e6ba47e410a5abc70716ad38660d3947d025137c60c081289bd349946f48e3108c639026f4c46508ce3f126f3c34d145936c6380932c99833e442268f9a995f393422f8e48995332a473584631ce932a6232846f208d32964008de708ae37c264fc5a1064932262ac8647076910ee1d1810f091210ec2924c73804e3046296854921d12f76757865b1d65216e42d82f510ad03461c380d107092f660858bbd8c8e12225cec1e904752db608485b2965f194c9c8497d92fa3b4257cc4a901c904960d88124952f00ec02e49e588062f6a257c59f095e0fe24eec4030ae9276e1688258902f529c222457b8a4214742bd474f895e511a355c60f0b0518ce30784288b1f4c84201838b0016003497d83b08b1b0a7c15882b51c3114fe29f829d055e3d7a29fce41052e388a1acc64923c50d56269884486a30d3431686aa85a31c1ca6942cfa7e6355a067c0cf1821054629f92e6819f060c0c580cf165e05940a8815315f105460a8887b019e2cbc1578b6c84cf4b3c46094171169033e5b680cf00e232bc29c836502a20d9c93a8bdd0c2e0a5c36b86cf06d24d5465486b315f21a844f8802502e636c44f289db04ce1d443ad931717790546657815117ba4b8c64480cf00e2116c5978bd90a3a47420a8cb6d04ba054416782c1019e01c49aa821c859f0b3c0128af8859f0da41b2930918e60b446548589059d0b4610d8150859f0544102825d051e033c03881db0a6a070c3ad8caf0582185c3a78549258a32920a8cc11051e0d941b48151177a484c0fe8ca90b0e2be429a91e90d4232ba0a8cc1102a20d9418988ea82a308541038ca924262ef2067cb6d1bd22f74016853b13ba32a454b81db06b232bc14f861715f2304410981730ea21d5c8488777102e1e641a886990c66327c30b8313173a450c8a3827506aa0d4c16782d10b1a163c11080cf02a24cea1a8c9dd19520d4464fcba117790d4601681730eb211a464f87570f321ccc3a887772122) (ReplayFast.packedGroup 6 0x3f7a6adcd5b1f820efc7dc4d5b87720f147e54d1380e22aa41e48c1a9a2335dc9348d4f0776356a687cd0f1a263d046884d1387760ef4689466fa94219ba6edcded27b2376a9e9cf8b1f0e196c7c145c78bae30942e35381a6ca1b4487142e3838a076c5a282e30bae14929bbc4bb09c54d9637d86b2a19343241a1834511214d6e13e801695bf17a456f5357834e42229a1cf8b056a3892141c2830a494ca6a508abaa643103c21552f98a82170a874c52d21d14bbe76083c919fd4b66091811b032d4b4615a8dd4a57b4f1c5eb42ad855a3b12946d245032d49be9378d990a52365a937c52f0a6a37d2358d0ff0d6143be83690ee9b83020c00b42c59b820b147d84af38a7200a45795261804a023292ac6dd0d9e19c2162c217058906160c28a10a47316249a1523580fe01ec5b84f43863208726f2c2b51fbd36a65a282889407280c6d48de504123d0a6d4c20b042e36a2919c5ff273d12de25b93e28a1f1a9428751d7863e08028b8c691097d458e18f82029daf1a240a64e8586ca53fc3714a1580ea0b120c2ca15030937be10a8d91842637ba50ac4a109322852502ce1f056a0a747ba4a039b223b5c1088e8493d3051c0a1801693b319c43218288827326244f98a0313b227a409c8a048907120c9304fc79a760ef47e3513580fe0fe2892c53d25bd1d9648b87651211448e1b38109032d44869a280e4a20703c407c80aa814706bc0518196854314fc1508dfea17f0bfca0650b384ee4c82853c149032d427e301853d2875414e37f84d90a193cde23e84ab095a3cda811d2632896049a79bc6e300122f42732c1b3021604a2722d1451c3302ac11d4cb3845654f2026c04d0092065a64ec3dd0c1e030ca1e4c8f991e327473284691c89327622884531c99323ea1b8e70991b01f40cb4c5d8356471211bc23727dd1dae29e876b28812ed61e9848a925324a448492bd142100260048bb498a70024a424c4d801252a20b3c00902cd175e00485d6902f002440b4c3d80124b42612c009247130860048e18974b00245d24c158012323a2f1c0090bc52bf60048afc96eb00245ba48bd801222f25a7c009169d303e004947c980f0024a534bcd8012521a5cac00923ad2e16004942e96ff002479b4b79801231325b8c00921652dae0048b7896bb00246104b5b801244d233bc0090ced2d160049232966700249374b0d80124a32021c00900852c0e004923495d700248b14ad58012414a560c00922412aee0049124900f0024853471d8012427a371c0090dc5065e00481968dab050426e925486e706741968373234d13ee0d39171025111c60048bb50761064e38294b8801311c40c9800889f3183ca4d44f58c1e4a22238c00906fe11c2004c4f9001213d427d83d9270113e62388c3c89cb054c109869c858b440c01292d8831b148428e857e830b281424b8a00801300240c6818515822dc427a84fb09ca13e4162902316050b1629d82c509ea13ec5bf90bf0ea61dec5ae842a89f30b1427a84fb187a31741eb8b03085642fc29785e909ef1d4c3bd8ade89cb06345608b71058a02cc0c98c3d18ba0f5c9dc8b02832732cc22b846f191a4d5c599418d830a2b045b884f509f62bac16284f509f62dfc36a90bf0a5e201c3a980b30ef61c742b54185958213e427d83b709ca4d6c581400980122b540c98185031a049a272c3b716b506369ab844d157500262728b0d00120b1450882c509ea13e424e8493142900260c6800909ea13dc5ca9364964708ac10e4b198a3a15f2586cb0d07ae11c62388b1918a62d14225935719392c662388463089a4ddc5914b0d8cae2c341628193030a2c0c5bf8b6b179a2c625b5c01f25f1139658684e5058a13d427c944f0616550a5adc4f509f64bba586c4f509f60edc1e58aeba5de2c0a54ec01f153913960c98185025910c610b9430858b0b142188b85184a32cc272844b02a2314a272c2af09ca2c32218c43115d630525aac04526512bae2188aeb08c605446034b13803e2a5a575cb55056a2baa218c2c5056210c422b8b5a95bb1a84852443185620acc5898add258a1392162c2c516d632741588c0e858b10c49ab82c495d713945754b2d805e03f258dc5530afd0b1627b84f9058a446c58d8b2c93f7159c44748dd93f6235246bc60f2319063689184c3030a06340b544c791ba131c46b4be9a7a6284a58dcc9d056a2daa162c2c5168a2c4c14f8b1a858b0b145f4829d1709448e27b888922455556291851d0b851b5601d803d0da9317662e83cd1879448e27a912311b1463e24e918ea9d30d9427a86ff0d1652129edc387070a002c28c83b09763179427d8369176127ee4fd88c2a6430bf499093db05d21b1ca745553a23230c2a9ad3450519043ea9a810f090d55460a58695268a0c94a9e954f82de18fa9e9d3d3141948660449218aa9b191c33847258e4a331aaa5c6f50be9552602a812aaa8f02648c5415fa216057a904c19b011248c4904921c9bc70ee46f15545a0da049aaa1ca01091e28125dac04f176955062bb85730a4954fe0449204aa7b02042d181feaa7745d40b24e9585163a4a150cec505423a52a9cc0ad002d497e17f925e82d3050426e8168aa6f50449914bdf834e2f7a8c5c1a3231554d62428c310c960a22a99d14d04824c22a98c18100824412a97c5530aa254b60298016966f)) (q (ReplayFast.packedGroup 6 0x28e5b681af009a028c0eb46b78dfa1adaac8d38719d60abc16749b9937250b44d5558f8da2193456a51cb8da232ea1fac07f07e9463e02681d693a305044e8424d85ea1be48e587a50fe6463a09cc24d027223c2ac6c2ef2859562e0d780c122452bf6891864d15f9274eac589b9093e274aac5c49b093a26ea032c1af00ca03dcab5cbdf024d559e1a38892aaa71a2cac140fba85a274a079c0f301f6005a4e8c18b27c604fcab348a586820cfc45249cf93a2274c24989ce93a3127424789d0a97703e40788016a8df34fc1df8d36a35f261c4ca91af112519de3298676a85f07140ea8aeb83b62baa1b8c67d06e14f5e6299560a7ab1c0c2ff86691d094bdeaa98b2e9d17255c4a884d5110536b61d183a5285d34361048d0c9b2b36541068e8a9167084c1038dac915323344548345116547a619b88a8a21f265c6d550d9858243468bc84589fbb0c74070828c914f0cac1a188a69e4f36e475182091e4d3cb619381431b520c8a6e5cf2f1b9e082475f4dc99b92375422b8dca9b573cb47ee8dab040e364a7eec20d04263a22747c149226937be13b955891b3134c26888909113222453c84cd11b1373626988849b8b44148ff41398c1204e26bec02d1b1500ae0158d7c9b4b0d940cb488f911e21f417a88809b23013c08583b499a7265c2f74c11805a304259bc18705ba06bcaae49839d06260c10682131d1d240e6c98def1b99172629d92f6884717240869584884341b400b871d0251106e506937d13e90c0649e895f12b24344482424f9fba36447744247842637120b8c215042e36e20a3c93b21b2254209cc41b048e183c0a3817108461084061824f0c021c0c5bf82050602240c741946f0d161a2409c8331067a288a481ccd319f236941e585ee8603192418086748837051c0b88703040a091c3008b7f0b4207f418d91b082e3108420d8903018605c44a44903966e108c210841b048e093c8f481dd121e24ec4a8894b12060cf488751f386ca0c64ab551e9966e030c307841b0842108c0a38703048e18040628673018219b4a5d86dd0c8a0eb40ea8d11092a43e49759569024d43e608c871d0066065c029807d002d125648a89091202245c24a891299cf25342478950987343e461c4a0392be436449e417199a617bc1e383c102e24f6c5014b37828e183c18fc30b0ce50b86271952709d5051e061841b0842108c12380c10c1e180430880c5028e0b848918cd30bde0c7c2ba8a0318620f04a27431f966e47fa170c367040a339c17091e9224601f418f81ff179a146c4a483851a2147a61b381150ca6065c18f86e285c30d9c0fe8ba50b420b82673d1372245051e062860f0186108c210814719ce512c8f44ce799ce05c28f4d2ad23d1339e4a48cf919cd47a68ff85ee99cf339c1e48da4828f093c2118421028e0c3c494959323fe1c7e38f8fac828f03143088601049e183c06080c3048e108c210841b040a56448f4958f27ae55d48f981470ca947ce1b286e3063e0c6c0cb81190581051eaba83652112051cac451e9840a47a41b293d52b1547a6102958d23d2147c0ff8147032e42245ed958aa3d30814ac682ef23e60c7c3458471211234444d391e8a3e747cc4a4937f0d664322ac6c1fd0a3e1684ac686e2ab23106c21082470186030430786010c22031410295912b1e4f5caba83652b261954371831b0579564e06280c322095646102958b27aa0d94ac8851f18a607fc18f801121120ebaac8c061076155d60fe81fb0a3655d29ebc5190a3e4f5aac7c5230a3a4f5a530ca6114ce233c26a8a6122b62902ac6c1fd174a148c0858654ab172524688d3871a22085c450558983fe561e28d8384ab0b153c32a53d583fa07ec28f93d4ab071bf43595581968a0b02466c33d06920d2c466557f8c420af2abeca41285a29825c9c3c707822e4aabdca050fa20f1c67255798c9a481a6f8c18f1be155de0199480a7af4f5c1c54cad88fa1b8a62cc07d040110ee62c843b19591a4e349868f2a81507e29e85c28ccf1bbc33353cb8de21b9c54851e78a6e14ec8f38ef49ce350dc7384de181f24f2a66fccdf283e3782abac00d071555ce2a894aeaae31b740c8848aaadf121c32a556da94219b2ab5c1972ad303746d455678bae1a5a170c2e10dc5559600483b4aac7301c22153d3873a4f4aab0c0090765557e00a80b0aabb01340e948298c7620a2a15d4d90ca9375e32686e29143375c45083c92855556e2908442a3d347fc49d895723d225423fbc8850fee24c2aacc2ff240d555e57581d89baf375c6ee83c319b1043e0b7810eaa8711ac2378eeea97311ac64754a9991e11bc8c354a78b2a1a3c2924cbb9976193c29253a789aa22b270fcb970fa20f14502ce1f140a4e9c77554878a4608026f1cde31bae0efc6ee4de3878a378a763d4871d8e0efc7665487878a0ee476a4b1d963a0172a42c1b116f139ae94c8e6a886f1a4421b547d980e510658684429b8736fc32d8dc2a87b11bc2369004a86f11942338461202133b662983b099d733ac7258cf5077a394a675cceb07920eec6764ceb99d60f0c721464d8ca21934292542f8d2212fe0a484be82cf069c0b3540d9dce3b2c1dd8ed2a7df341477383c91d954f662cc8524a7a71df42155269968a419a241c04f09053d0603c80b09bdb4f4c6bb8fe90cbe3f6a6bbc65d0cc2) (q (ReplayFast.packedGroup 6 0x4bd49dd823aabff1794afe4c739a563eac7c983c91e063eac6df8c731f253b4e68283c31da557f6057823aabe34dbc0c791150ca20baaa0cd2210a492fb61158beca6171b8c629865485cf19341734707abe209520dac9810e0e06d4876930b04a93ed629685331f69091e23184651c5d05c60b89419048e3ac2afdc189047557e61068e7eabef29a414654898066522299ad33b0df64cd24c0c25b130209426e3d34523c2138a4c0c0c1047505c6a0c81711301370e6e18dc6abeb4d7c749541f859a507a9f3c22f27cd382e43c8e0b11e557ce02691f68b6741ac2d9948aabe306d412855efa3da1216857906b090a121c2ad85b2abdb0f1c1dc8d26abd70d8c1b48250a95f0b2c0e9911903aa044ca5755e78e0e579aaf4c5510afd579e381825aa28f451c75e82a71dd54d0e9a18ea2abcb18247d655e394d20a2aaecc60f04b550666dc8ea3042e3e2297ed2fd12c14e663078672a3172834507918b10c946fe54784eaa15b3054146851d28292a3e8df816c94b7107c51dc41d04b5237646e893a898f2a3c2634a17a832294a4f6c9ed065e285a46ac329068228ea465c8cb14560cec52d425391aa292c1a688c284a3094409c8252a0a3360caef4fa7a1460872724d0511c9211847d34e299c5232ba4fdc9fb215a48349cc4df5842637d2a9ad4391fcd4f1611982eca52f4a5c4ba48d586820cfc46a4a59abb20eca513c957068e220a481c9992a6a4b7a19aca27066a2962127c24f278a240a702c44d08ce3812af0cee11c0e116c77553c584324f1267cc66d180e55024c1ccf91305577e28f91670bbd57767fa89f5115a0d1c5094e979d2e576e15895b9852e3d9a74bced105363a5aa81c5b92b713b267648ed0a2d73eec7e24ec99d9611347644fbb88c611347dd42a194d245aa14cc29905413fd67fa8a53069a23127fac33f2a053ce67b18ffb1fea09d479c49d193a20592465c8bf119557668988c52aa6b1474a9a55d78b2e1c6aaeac1490981574e1578c7ea973148c8d14a6981ba29a2a06c1392b6a17128c3c6910dc5323e8c38c8f08da52e2763cec7281932ee7cf8cba8f27248c4b288850f2624c2916c52f245a06faae8c52307e551de486942d122d43366358523219912de25b86f89b4b038406e8da5050d4ac65089477121d403644a894897534ac45d4900cab9f12a422043838a5e0e0aae6cb7f2aad572e1a7834313f9572615a92ccab8f0d9c32485d68e9b14643a64f9fab8e3e5c1dc8f9eab8f0efc1e28f8c9b0300b46c0558fab5253da4a1d58f12852ea69588ba908d6412a337c6fb0cdd5716a50933aab8756a4a0f52fb88064bec87a55c18e0a19b2adfc6fb0d6956f6ab88b6c9baf0d9c6eb55bba8065042adcc5bd200956de2ee9414ab6b177461255b388861162ad8c4dd02d956be2c9941e96cf0c645b3828cab5b12bc20755ab8ca247e2ad4c51f0a3615faad3d0071cd211bc822402b804e00aa6c0c02500523602ad2c13f2345568e01282b6ab431b44363866cab3f109420795979b0653549844b198a422c62228c451206d550e35d842a9c1332bc9068e092a86383a802c6fb2ad927ee802920d1dc922364fd888cab1f159c4a2500da02a11b480654bd8a3252f2627c523189d55a67ef8e3908da3f6283ec7f520fa2e224c2c893132a0cec4c2553f85624832742c7031d09139615784e4a5230f0438b5213868654fa607c4932521233620e92128f2718c43c948a7834e303a44bc8a7112d22664668898a9bb1b24ac748a7867a229aa1ec46728794af60c895688bf317e495e54d1a92e1e4213fc68f04fd4f2e37793caa17f042485f4fdd8e02537258fc6211fb91a361ea94d0809f013c58f41458d1a0512a56c4a90a360fe400a851d08892bae0e28aeaa907156c3715449833651223c9c33b0f2517ce2e885f286a31b9c1a84c41842e31023f2c3330fc950de07194aca507194c941479586761e525c2c1a72905164e2c98b849c8f2714a1689ac85070abc1588e2e8287050c1414e2988ba38a2657ce47286e32ba723d005201611b472348df91be389c2278f909ce30bfc5fc4e2988c639c246fc44b08ca38a23fbc7f712bd22be46f959706820d1c4574e9d85620a6c74e410d821a0ba2aced2111ca9566e4889599927a0bdc4b154b988aa52e4801559793f20d3446348df91be296419f8a16ab2b188c9b990daab274574260491f85ee247aab3c3c11f19502692a9328a5a7257c954893c85070a0c1934b419d1e065a534c0e1032d1ea674589510f5224ea13fc27f06451fde3fb8964948f220c4ab8347127528a60788128927324e451448bb9176291c4fc8333144d291e5a0833f13d922ee4638b411175251e0ce940925a618e44924939928e0d1c1968938945322445148880946323445348a47146253ee3798372a82f1ae4a9384e2a3971b9c3168662850707c41418324a07f53ec4f34de7a82e379a586cb0d1a79407e8e5913c946740fc772901f26e235b246ec8dd068e0cb451954a9aa4e053218bc3172b05468e03e8202a30f461ca5491a3191d4ffe24d849d12a946be27e849b289d281e45589f3068e281a586cfe11d7e1dfc7e446f9961a205a04ec6f9013932ee7d58f9d0e264ffc1e192c71a552db665d86e2936722645b648a5932a559c4c34835933a20d244cc8a5113226ca5b6d1af1321) (ReplayFast.packedGroup 6 0x44dc43081b3082e448c09685e117b6232e6ab849f12d90666639901f12aa320c249894c813b028c125860f220e232c04e81992326566c4af893d110a09dc8d689308333092c740409d8146092c465961710c244dc12092ab07be104c1c7899721124dbc0cc8cdb1b9a12744a28907013a259a883c0a30496183c2f48c73226e2184b0b899726ae41e64af893d06aa2212821d1231251407e80f8f970796349280fc3c5078e34ba7e3c95f127a22144ae84c910893f0e323948b271a06448c34f1b9982527a621c5351886070a6e2cc07087d339e7ef8fbd08ae3f4a4b4c96919cd35be9f2849d0e0d07c60f885249a232444498888512ca1d0c4af4bab857a2eac1614cd3abda559c6924a5b9f8e3ef24e1c93b121e0bdc4aa48cb8256417ca8348bf89c6558c25d47e58106506ca9647959f2650c47554707917e232a2f9d44b0255028e05188f0836b218c4e0889d1386262c4d0819b0fc9028e3ca867314b61e54051860f031a40f443091370366448c0968107294a585c095871d0e0e06d49b485f3051a077c15e891094b7028c3af8a5a907312ac37147b58b421a5a240c48128811e5689b9617014606cc4308197020e448c095871d19061d7c12887950f6a096c41c85c52aaa1bfc9a4850d0d5a555cb0085190caa503466982891d2520e6051875f0f6a096c43081b3226e585c0cb8a5b190610645ed8795224604ac0b885e1289634423dac0a30ebe296c095944b0146182489b9617036621840cb875f14b6320c20b8bdb0f2a448c0b88d110bc11e560518a5b0d550a86534828883ef1d7c3bc40ffa3da30ca051c1f70ce61e5412887b51072042c4cb8105021206bc0308d6f0f2a585c430812b01461474389892901f20af48d982a081471ed409c80ff2c2e218489b96010b86147c0514d7796da407c342868922dd35be07f87b5027217123dac7950f6a096a3b2c91b0eca21526a2c64d03a22fe2669ca1110f624341a18dec91e700cc5bc47b58c1203fa3cac0ff1bc21d060d8837d0b8903fe0fb867301fd097e47688e911ce097c47540ff8e8204ac07f80f710c2585c89b935720be265c494824f1c8d1d0607f812b01ee2184b0b913726ae0b444cb824f11ce1a0e8a387b481ff07dc33980fe87f70f2c6a2424d879210c207fc3fb03ee585c095913701fe0934341825b24b620e40d789810212028c8358519082a3714a70838927fd1a0e07f83fb03ee44dc0d890ed06fa1b1c19386831b8a538447e887911de23fc47593a106763f6a341c0ff226e06c487686c7064e0df4883824d0256039c20a8cd310a623e443c88ff11d6068c26a95212349093607f83fb0d06096c41c810913060932341c3fb0256039c89b81b1219e441c876837d0dca1b1c1938cd311f223f447d88f310f223a447f88eb09da17440cf863b09aa1d048d2447b9b220f7a07fc3fb0d0603fc12d8839082a04247e140ff87f607dc0d890cf220e0df40968bed01fe1e546e2824f11f223f447d887911d223d447788ff2742067c31d84d51ade3b9c8218f1b26ce11ec83c803d2886152c2e982b68f2b06c409680ff06fa441c867868303ba0fec0fb812b01ce105412a91a111f223f447d887911d223d447f8853034618ec24b84d50f2a11ec475838f03ea0f7c34dc03320691a0e1fd868304b620e4084810b23420932341c1dd07f604ac07391370362433c88390ed06fa1b94363950d11f223f447d88f310f223a447a88ff09da17440cf835f0c76125c26a879524ee47649b388eb0fde1fac19287850ffe097434d8d770d05543688391a0a9c34aac2f751d38906103a1fdc3fb03ee19ca1fdc1392c2e2184095913723a6417c9ab80f7132e53842f788f911fa214c47488f511ce068c179862f07f5538609580f710c2585c89b9357132e417c0fb8bed0a020944494821f0e3e34ac7d58eab1e063eb4294801f0a9200ec15b53ff9aae23ba8e9d1d32427260c4784fc3a7fe3f0a8e9cde104a208ac8e9936f2c21474e8e9824d91f223f44768879049a23a28e9ce8102e13f0e47c88fd11da23a4a7088ee9bc306c4a8645c18136484a0a3d1d3028d07de0fb860f0b8214f4b0d93ad00c2529443096010e0d07de47881f71305123e4af848f12b517ce0fa8de083ef44dcb0b961d035e58640fb960b0c1e170481e818d00c204ac4308839020a4eb42f9840f1b0602048a686951bc3378414483248be7183c21281f7ac3a21840d780612c2e04ac2e093ad17da183c89b85730aee10541688251045e07dc07b92112c0e07d499492751d2605ac47389171226246448693cf098617ca0fbc5c12c2e15cc2bb812b10c2183cb0e81af00c20f5c1688251045e0edc9d68bed016607dc99488f121924bf46a08ec31e1e17247e141f7ac0e07dc6f081df1221587630785c12c370b4412d4969893612444b456198c1e042c883883904b5585e0c18191025958560e78250aa0f03dc49445c18c1e170412d88390212160c2b0841512c23a044af893d2a0e2562b09c8fd11d20bcc47345c18362183c88385c12c23265c12788f0a343265c12748618302468242dc85b10c14ffe127817127fe336ab07c3a500a5583648a8a11092e245ab05c5512ac158268e8812aac0f07e411d45c1859a14f41be85c0a8eb179435d80af28e9382e47c8e0b11f55816755920d1f25580e9428daaac03)))) (q (q (ReplayFast.packedGroup 6 0x157c09e8141140245bc22085230a3a186c21d89f9972251da4f6c9ed13f10d4e7a3904126fa3dc41a983130c5628aa383c21b1ffa187ca578e9b040a40e4383855f04ce2304500903e8e0f187c9f282ef051e0bfc1858e091ade1c1c820862b06a540e67fe94af1d36086c10282ef0d3240e4983855f14020d4c24d849d13fe2844a6895bea60f3ff430f94af05de0a3c17f830b1c120d4c24e88da86a737ac7a38ee520824df47b8817306261d5c3cc8352a073086c7fe861f295e3a6ca28461fa68a039430f4ffda60e3ff4808844b207152be7ec8fe508c63efa9f0ca0d09a622b230fc3230642187c9b9531fa63e3824160830ea63f0bfc2af8299122d39169f2934527c109fe13f8321228a57ea48cd31f123109f613f827d1c8951ee12c93d3a24210aa98cd5ff08553a6e1848e9a873f0e7c1ef4fdd8da21b645b64c8f85763824647448da2320754aae85570ab6061c0c484b709193a6e48882d106f609241bc809506063a6c35a8fdd0d0a1a24143829914023d648b784489d3b51ec0b5439f873e10aa74dc303189e184c67d8f59132e4aac9e983de99f7419c1448105024d157e2af80e49753419495e81268abf4d1486d42cf859e157c9c34a019d3a544a48cc1d52aba2c7c57549039232245c42a89010ba64c6236fc0e30dbd157e14b82b11eda3dec3bf8d228537342c14d8cfa812b048404a821b0abe280416080c3264a0bfc09190bb04b20da421480af224229a44cc9053120528060918121012a280472a816d251e050426f8c4f088a1162500c0950abe52bca76823f0246048410d8e9b08b253c42c1830f25622844ad38ba929de124c24f86af0b7a16e43568a011fda375aa78c3070e0a3cec2148bb109524482a77cde92b4e127c5034e9b8abe0254a5794ed047e42ec091812104360a6474d82d72bfe10a274dc30f1e763a6c214905313324482a76c0c304b152be2af812106060b4474c944725622844ad3849f121d511e14c816f08b1157e090821b0abe4f1617f8ff38582382422c455f8242048c033806303c201a408d8095288e0964a578de908b2157ca708ff30b7a16e437f91770d5a19349e28dd69fe753846278ff326e6210aa70c0e51816436a2afc36902460c3c3828f3b07a60f74a1b8e9f2b422dac2af95bb2bb952bea2381210236025414c94af05b62ed486854af8242048c033806303c2086c1878f3b1d360f74a8154478242048c0338063012a086c1b1837b047a0c0c3be841103c2511414c8910a88b3a6c3568edd9dba0a1c9e38c4c9dbb0c9c7968189278e0a8274dcc4f09d24d141434e899dc23a2476e82751d35510e2c994f69d3b3a7477782971eed3d667ac92dba8860a6c96d54439eea0a5c7754f599fbe3d6414f8ebc812b030c04a51358da21b6436e8b6c9b4b165c89a4b419b4a0a2204ac095076e10ba04ad18b07a6030c5a08303012a462e061842ea24357fc83586ba812b0f4c06180951683096408d80670246018c1b4842b16821aea04ac12101293fee2298ffa812b0c2404a4e09a2424b8204ac37901860f4c02a811b00ce018ca21836303c2081470484c309c605240cb809523152d062cb84071681510e14c810f21a3434414c52b781ca0b02530ca4714c143ce0e790f2a2c309dc6f786d1064543ce08488a722c116c687985b0969b0754575868b16993b5e28c851f0a424d7cabc4b4d838a076c0ea81d32aba2bac00880131dad0a4614882a316993fce485887b065a243241fd2b7107e3fcc1e19014a85f01f48eb54198b12310aa06c6910981501e1d79106a5734184096517da2fa257a90cc189032a4f5a3d4ca470f5146a649e895f12ca22141a391a89503068c90c48d991b24ae45404ddda3b223c204ec6090139109e09c842696070944300823a83e32c0c0f88ddc85ef23b447e82f711cd295687f86b2944328841788a5488e300240cb84710152005a9ffc009032e01e400b538da0da014a607c64d17f1233e5208a65119e53ec51749c19316272443189c1181e26b29c4ca4110d6299452e8c0f13fd4c76269937c923f294448f89f4991b01e46464ddd960650625a7c0d9169d376e1d9956100220532670c3ad075e147c98e4cd99bb6377467083c519b137761e383cb1bb9441e88394ed29dd4de669983c71f354d9e66991479a56451c7c9535b880e065a7d8cb51052e2f3a351d3791f6e1a8c7d847b586361ed2986d4d509c14766442808910b93a163818e85169d02b608980ac95532aa456886a1159546b6abf8baaa30f162c621516985623e6a8a3c3bd1f3902b60569406940f094c50351079f2e53c469250f3a1e60e0280fc01701520fb40414cdb80f6065a1a7c8e7069e246a639d1e1268a511a1a7c34f10f5289e010802d19f925b68b4935b064502764b6809d0c1e028c120824b223231cc80f8cdb1aae17844e1810920be44dc09681b31276220c4a891a9144e4e249fa4cdb8c1e0274051824118e625b40e281db226e218466d92aaa03f027405182412232183c102901f1f5634ac7d68f931f3a0084a228eab261a06fa80fc60f013a028c1209119197631cca57896d038a076c89b8861289e336e0d991232ab931ce3818f4d227e2dfca17496d813a183c05183df12cf090488c409da7320272483c49112b5066620e8948813b028c125860f0bd2027420e81991906) (ReplayFast.packedGroup 6 0xe760d481ad08760c3c1b1837b073a44cca2186ad16b90e7604a839f035a06a41878249087610ac1bc8363076e0f7c88c84090816100c1ce84ff237e04640b144ff835a06a4187843b06f60de41b180950436081426e92411b8a3dc427f439f835a06a4187837b04920de41b1843b012a086c27584e30d5a2d349a28f71207216e421583b7040a0f7c1cf839d2792100ca088c0709ff09d44cb8f58886f14f4af441b7893622ba0d4c1a9047e10dc1b3843b012a086c08484ff0366049c0db81b306ce10a428480af2bfe179489182df184a4f8c25984e889ff179c0d441b781ea03bc055816283530c0c21b81ad0876025410d81a9114213fc9bf8259173e10640db83070212049c4589085075e355c41f93870562127c50848a186ce228227fc1a9086e06b421d809505de09640db83071162081427f8a071ff513fe28483670b4e16f42dc86ad0c9a1b8c2e5893b12a632dc44141a9886e0d9c21d88a1035202549bf8437035a10ec10d8259173e031427f88b1956204240b0812689ff0d9c261821b0b4e13ac27185bd0b721ab435793450c9a1b8c33688bb1162172c8d784fe835310dc1b3843b0352228629e8583246656a43248c250b7d06a621d809504b222840d4956b02c2562a450c21b035a10dc21d82ef173e130c27584e313fe16f42dc86af268a55b486880e71141179e11f8437085d058e0b18161032d164e3568c2518a6179a21bc367087610dc29e8593288619346128307278510de21d821b035a2a7411e823f166e142c208850906ce02541ef8109024e10dc8da88c90e9a313c88a83b52436448c842813f2bc523261b385bd0b721ab49a4864d0dc64214464443786ce1c1c6bb80db046610dc40b4b3786ce10ac21c80af0bca0b7c16e8c2509d64cfc0d38196953b0d9c0d6843b012a086c54e83050c9209645cf841f082a031459b853d0b2615cca2185f926512cde1ef85170e9a4cfcab24a9d88762a7459b841f191d35de5978cad8abe42ba647d24f04b12e7e941861f215d2cde99f83031563562c12c4a9d86ce02542de85b90d5a1abc32686e327924f0c1ef4a31855e0ac472641ad861206b24d3c54f1849233e8b784ab195a323a2f1c071019e0f1c1dc8ab0886f10dc8da41ad861606b221cd31904b106b621c81ad0876025410d82ef05fe3fcc15d80f70bc6160c10d85a709d613a474d9345119e236e49c937e919f24e44a9893b2402252a450d5051461178e10d91990d5e1ab42dc85bd01ee160c2f1937f25b63a6c21485dd1142127c46d48a1819e355c6bb8bcc8bc7086c8cc80f701ce130c4674439835a10ec0e281db05fe41ac21c850b11421d340ec81d50092013411f82332bae178a450c5090a1641ac0e281db0b721ab426f8b4d16d608fc11982310e36178e2078428887307140ed842f047e075459b855b085e10940628b4b2b6a4cfa13ac4391d92178c28888a122d63a444d390031ff23d9c13a8f3e934f11347ff865b28b510e621c883988c6112c80487831dc5178e79c91d4887347549068e88874710ac1d0840b080637020d6c5e30c26178c1d1843b012a086c54e874d189e0f7c1d2883901ee00d4160845903c249140728439035a06a477b4839a22212145cf9119046216dc160905b086e45ba2f1c3a3087602549a486ad0d5e20e4899854f0bc6269c12c483987be20e454ec0f721b120e61ce89a708550e8e10d93c50876025410d82050746184c15d83b7051e0f7c627874d09d213ac25293450a16107c2088259043e20e48ae91b5076a4454008823b27d645142938e871d9214447488a9d127234d2743d20d1db641f4743483986d20e9407c81192206429a21bd06b05be1214889883887470aec21d8095043616f42dc86ad0d5e0e8c21b8b192266457480f8b5c886f1abc35682bb05de0f7c21b80f901e2047c96d841f20a609649a98e19286a451296dc4c31e91407e64c8070886f41ac8898dd6874710ec35786ad0b7216f41d1913327861544ade43a38b7210ec35785bd226a02542d382ef07be0e8ca08843709c6107c12c8369184a3c4e2e58885127a32dc4b04ef789c210ac056901e9db73b6c22b8ede9d233bec7838f131d223bda81ccb5d226520c65158831140128ae51594ae9eaf3ad47ab829f1f89401e31091e09ffb313c214840b05410c760cb831d2bc53fee55584c69a1f054c6f948a1887a14e42979014898f3b14a188fc4887710ec263816d190e4d24627869da2de1122167c2cf11424e1c41f8d0f00e614e434e4fdd82fa14327b8c285189a0a1c534840d278d3a6e20c8e45abfe0962647cc0722b9131e21d877d098d2e4644284d712c9131e10d84c71722323c2af844988923ff2647cc8f04ee28f25c8c4c70876086c0d9850d0d8e0c8c51eca3d127228aa505ca0b08ba117c80a4a3d927252ba505d04508d2401a263d1770875114689082588877131c21d821b1416157c224c44908a211a47fd4451889211448054a0b945620c49f081a702d605044f6ca0b098a2832418d2db08ba117cadc8ed0866b27b419a8341065228f2263c7df05fe10ec74d821b1456323c4188e45098e4d1449c48319456086c8cc8d888ccf20c43334a2b9456117422f8fc494573f7c2348fbc8e0f2f64857830e8883042c24486c91fb910ee74d821b05de3ff4383816d01b6069c3ef80f502d6)) (q (ReplayFast.packedGroup 6 0xbaa656ccad21ad3d8635a85bd0b72193410d93fb282209648a281d12a2a0baa79fca6905093c4e35a83031e25254e4a992cf2752381a789c6b51d3608f410d81b10e021b6c1b1804f1c0b244414c89371c0a3dc274dc3090d6b0d4c35a804f26aa2f7c49b8e9a96d747d402746b586a6086c02785411e2650542df859503661ad438295c704b224dc9aa8369227647f45b5823a8d6b0d4c02785410d6a47441c680311e73477474d4f138d6a0d4c027854123a20e3401881b323fa44ec79c9123061d1ad612c82ff009e1ad41a9821b0a8216fc6278f13244242840c381890576577c74d4f1385fe15041c68a3f801e00cc51f46b586a61bfc10d804f0a8247441c682c1001e3c4c22086b52366518412c823b03021432789c04f0a8247441a9838d0062086c2858e05009e15048e882c106a60e3401886ff0b4e0bbc17f92bf23fa3c4c21d4e05a27645423fece051dc6113c7074353885e013c1a987fd079a10ac796c6bb04b1020e09e808296db2db414341958ffa086c2ca83cd1bce06240c78195064e175c970956e9bcb16541b290a11e5a2db61b382db0bad0d4e1a9825892a738e46f28ebc8db74d54027435386d216e410d804f0a8210ac1eb83cd0872179480286bb16da0e7c79f86db061e49c40e88953009e4d5414c816d23320814177960d27c255a41a9931e9e7f10e449b854126aa5184160913b22a24b84855838d001a0fe25b6c54126aa309416f8b6d061d3ce62a085b90df60544ab64ef7808a209a6f3cde7085d22de83586bb116d3b6e22784671fad2db60e281db0d5a1abc6128aeb2b022db432a4e9d8cb614ac9954e9b8366049a53dc1b3255913362668a7a9d23399c820845b20611e4e1e6879308553a2611a81d29d0f2ac482b80529c9350846b94de7879a4c826adcd5b275e3ef26edc315081d376671882b51f8937161b282849b83011c1e98bd094c329846574d61a42a3d8c1de8f689aa70c94369959e9a8f351c1e583c71fed351e6a98d610776351a6c8cfc51f9a0ef46a14afd95fa0c3a68cc31b169d33ae6a8829f1a3132dea619270994b55cca4594a2991f553c1434b9f850a18841934b379ae6115c6b14ac7a71a005a481c23d12052ac674e8b848ccb1bc43324a9d839e0c3a54acfbb1bb12a368428b792abe03f2467cc07119d2986733846f20812896382956c93f705ac8a791a293ef14242eb85be83c70c4c0f149dba67e567427549d1865221fa4d3d15d26a614848b84953a82243fc312493b831206040b246678ace199a464c3c707823d82462c2d905b6230618e93e3032d22867608ebd0cb63b12133c8a104ce23046f348b7a232074c2ab8049081d22c6422890c9143230481f8266907f074c8ab91b6907357749bf8a608f271b8420744e589ca33aa375d3cb0dd61bd454946e1815254e22f1c5d727921b8a2c9c9f5118a0ccc512455f865222da220c6cb29cd10ee5348c14873f1b248ac4323aa460c3a167c4df129106b68dc934e8353355c8d7849f09222a3204ace4913f5013e2208593009e06a421d80950436157c0d6823f0dc106b604a8593009e10ec220855f0e9a06a40ea89db012a164c027843b0882157cac784df26fe56846278657035206b410d82050166092406280c105420e7c19187051d3657043238bcd1aae0b3c3c9814f118212444fb455f8b7a16e4357956d294248cc2bf8c250aa2178a26fc071019e0f1c1e28ac6888306b40d4843b0b26013c04a821b040a0c3c2c1836306f209241bd937f085e10a44888793081211047fe8c4f2af6233c03d44418b7a16e435684df09b2157c22093d718a63cb489d80d71bb51e4e41f82b1270d157e2af829901b64d4c7f688168dc30da4217850b0a1210a4ac795ff22425684aeb8b6a8bcf1c6c9ad4593809e252227fd1350911137617793f0873f4aeca81933f073e459221ec91d24324f5c25688bc809f06a40d680950436013c1b4823d061e10f426e906b09fe1c141e8874d0cda3a7c3239115047513fe10d906b047e08f421c44dda8860f7a21ec04f035206b411e830f047e0da421d85a705de16f42dc86ad200a2b042f28f13269210aa1cec163024d09d677084571dd505160a2828480f73d6441c84dc809f0e741db81a9035a10ec04a821b040a107c28484110a1609641b1804f09b64d249a794430e9a313c54a83df03aa053c5d48d91024e058407a80ef119e002400b806d04ea3d6426e843d194a4024013809124da445a027c39d083e0964168839d083e09641b1843b009e14f489993c3134e184a027c1a9035a086c21d839d0a16107c12c836308221424a2283b7012a081417783df2232013c3a68c4f152a13a46c89345024e421446783b509fe165c38d922b00f6422227fc79304e913767ac8ec92bb645aa027c5bd0b721ab49e4859318a62db402790b107690e7e08c8196873b0e7421d839f0a7a19ac1e886690ae6179c26e9443224a1384627941503061b5c99b8fc322ba274226ec5e7073a0e7c2b9866907a219ac29e843b0b721ab426e941109fe062c0c186e102ca56f45e093530c4913fe1ce839f08761ab427f8ac08bcf0e741cf843b076e025427586ad09fe2b041b18071019e0964059846303b62b442e48b8089ff17e420a89da873f10ec1ce809507be4aeca8184eb0e9a4cfc1688259082a39540608d9102c5) (q (ReplayFast.packedGroup 6 0x344615690651d25336ea5391e084f709ec6ca8dca97474ee469e472d80e64b5439681e496db51ac67f4a8f869a0d2447f4a61866623aa45ad24502d5225e1a48897066222d2390cd3d1f7e3c343908fe09127265444984d5132126ce4d98a61115128b619e8331069628b2530d5cb1365227e44f8349067e26ba44fc89f067a231a193c0d920ca401c1424125864e04942e28c7704b5264e4c98f2693eb482c90e435397ae0d4a4c9c2132bf106566c18194931b118ca33490388561aec12a4327824a1714aaa8327120627d4913830320ca2444478888523b20d246d9490b930e264c44995171319240e4818910866f21ec4738337121528f689d83df255a5592481c1252aaa171414c82ad13ea0d8c0d8830304aa240c11682a093eb049412d496d930e26441aa88929183179405788c092070a2414380e122a122ce44b89e723d2261a387c6ff09b2544236dc089131508e611c91c08cab369466d89988c4703bc07a935f0c3e4904055859923810c9e1939355024a17149a4941f04b6095498b811902420f7c45383a10855187e9af9065021230f2193c93b17be30f40928e55027a30ac2e295b11b4a4d2412d8255262e0c0c9e9427b9166372a092c1251d36050a092c143281604920cad34f1332179419395fc828704940ca874d189e050c02786b50db615041b185bf060609ec38685d7126e50aa1d1c06303c1050e0ca874d024a050ca699355065f534c07a875f04360cbc08b8063114e0962197d1bb1fe64494a0d4143824a0654627832f1422169c0a18125032a534c07a81a7074616560b5924500c644da1d1c21b26aa03bc07a81a704b20da4055861316ea0e8a197c1a71d260ab49af80d920ca03d409f91230dc210aa193c01103b10b2e75f82ab1fc90ace50989f5065e27aa156c2b3054b381415282ad1bfd0a9615382a51c1d0ace9a182831d660acc6fe427b83562a3a0cac125032a013c35a86db03562f7c49b8126832b04949a481a7032a49f41b493170b7a16e436a82cb29a603d40779355015610e4193827b125110e60d3810b220a018c4534327ac1a22f4a4f42eb80ce018c00b42cba9a6077c13dcc0f021243cc02288a6832b049498b8258824b065410d827b0caa0b2c2a082eb189e16fca0a81250db60dec6f28b6d053228442d38143941a127448141258596150417585bf0b2a313c3a6819504f64d544888e9302860f6409242eb84f63c4c91342cb832a086c13d823d0caa013c1758c4f064e3444a6f934520ca139c165911b08910c9e1758c4f0e9a013c0ca821b04f608f41b18655036243b436486c7064e04a40c795e308710c9e0d8836329be0c9c0c49175054247e45fc4439853213ac30f42eb809e489c13d41958caa0bac7898c4f04f60bf43a6837b009e15042df94150db6065416042eb858609ec9aa82eb0d8e4552175c4390c26313c3a682bd0586036410d827b047a195407c81b121da1b2417583a3a26e0e8a175c2c301f2045c03191f905d510e663b827a85d725b41758baa86a710ac171c3d1081d09ee32a835304f628f42158e9308721c3c3a682c304360964aff83690bca188c1718ba31b510b8e749870f0e9a0b8c2a090d0947b19541a9827b058610e4508861306a63d82311d08d02de121221cc25904f619541a9812b00c6019c2de85b90586086c21c8e93085657fc41794dd223e0e34868443984360d4c09585bd0b720b0c21c89370c3f4f847148a6088730da435786ad1ee2555c21c427ba6aa096432a835304f6086c3118a3d0c3e3c6a311c27b1b8e19541a985b90b7a3514abc86231e3509ee13d959a9f4b07a49af4dc784f619546e38353189e184c8328e9314223d86aee8dec9b8f19541a9827b1252086c8428dc720ca504474991812c1a4574a4f4dc78a42076421c427b84b219541a982bd1b8e09ec06c8f610a8200cc8a280ab1f4a1d3438785bf04360b8c2ef4f619ec2371a7d2c5bd282245140e8821b1c313d8632a8353057a09dc7b08a3d89d628f26a2c5b90b7a3514a084e099f4a3ea42258f949b8f09649aa865506a6371c62784eb175611240f4861e9b8f0da49aa82bd01b246cc10d8e0908921abc6e38c150bca10aa7ebd0551f093f0e832927522a2313a702c2a905460aac72043a387460f7a0a1c28902860a1a4fbc3df08220ed232ace05189e1d340d98fc306c61d7c3be924f009e1b6c2a083d9255a19544fb4fc39c0a184c0d98c4f0e9a1ad47eb86c91ffa019c7e18ff9126e0f4c9388ff722ba11227e1c6b5058638143a68c4f0c261ad47eb86cf1ffa019c03180f126aa3f0c8b784e908913ff609593551fe706cc208847a9faf1ad470286130366313c3a6917308223f5c7f980671ff33fe47fbc129031e0644084906d05423a4c1378ff69ff303f427480d929aa3a4c7fbc2671bda28427f9c12b26aa11ea7ebd1730822381430981b30d6a313c3a682c321ca4d5407c80f109d211ec0318fc382922dc4055825888f711ec0964fbda5be506a702c6ff1f7a06e43af86db1d36013c1b1821b047a0c0c7024fbd8b7a1ad48bb86ff1f8616e426c86ad1f7a25fc12c8f711d023c6a7e1c3d92c113ef67de85b9082245dc26c83f30d6a086c7e193551e36036c9a980fd00ce320a7e1d17b0256019ca0d4fbda2ee1ab435a85bd0b721bfc49482591ee304243268dd70466) (ReplayFast.packedGroup 6 0x20e2690d08505de34841d9851f2346052c7e34d2192d2348288fc1af047e04e4956812723fa04140848249061e447c20c870520721162896c4e526fd447e124907985de41e244dd44108b1157e44d833f0abd35262268d48a22f455c1e880a0a22b4d4c8ae814b2971025614792ad227602548bc82c0812b12ec2718094a1f3105420f8139009e08fc12490f8a1ff191c28b50f985de0c0610e81dd060143ce0a590e589c6112286cd0af2b2a4bda868c54314a93dae08c8f6a97273d644a3d27f1726251a858c4eb215a4be42a093bb0d5e165c45f50ad849e0a64b06501f939e28ca7e4c83112d930e649e890512b230e44af429d89a20a7219bcd8925a50a7614e833680ff101403f44b9881e01fe03f84b927c505e64b1896112b605e44ac4ac5958a24125d1d0851252501a4a1c07d27c616848b148fb80ea0fa247cd01f12852236446888291d704e45b54879a346087221ac87911f623e447284d329c5069647688f911ea23ac47b81a50869275e9cb89d7132904be8f3812e94c3014400b43379f923f845d18ebe86630cdc1988a6110f142ae187906b0bb9429e486915f122d27be4f7939ea11b24144a48ac592b2248c562895aa0fb086467f44b989720fe282ac139084940fe487895512a2467444145dd827231dc2ee8980a07351049e39562a05f23bc97588e69fbf13ac9534f6b806a506a7b4c14b1b0529a65348319182920a611d85dd10513c666d894a89ddb01f418c94872bc53b760388c1f1a2610c45a942a194d20a824d5c9e52835230e1818bf9114b1b24876489ba7fa230a14dc29b052e0ac469148999132229219ec33d11360cfc4d54ed59f7e239a449c2ef112533ae477834911050cf619e83491185283650993a71419251e90a927f19d6251c14f83b928093b4e6ab8945030924962c18929124922a610e81ef03bd229645488a485430a849e38da89d9b3f7c1a74df391e2257c442895d099209ea1fac4b107e9232e46589489b2b36cc2318d949adb34041e58ecc9407258c8cb8a029a43355cabe49b3a3ae346a449c9b3113222a44494a57a3da08ecaff93ec89cb49fc2728cd8912f225c459494594ae251268ecd031de214c47794d038a5e14ac2948ef4963f3484684829f1af5251e4a38d0294af295c5c583c1163d25167248d1d128a3b9a68eced3053e34741e18f68828f06bc09c830304860dec0a3489385de224c4c88989108a12844c3830d1421346e5608582927f24fc6f94bb9890a02b25c5d20f1af12c7e76a9029053e3daa52bc3bf07963b4c4a3cd1b053e35724a2c29f1ee524fe7769049142a40ba3d1cf191ada2e2c77245078ace1e8a0a3cffd163e3b72049c507028e49744d4942d127e25144a180928a0f051c283894714ae2ee2283c147128e26a495489430a0e25124a3c975111625044b98567128d125624a890e8f5347f489d9123061e568474f8127020e4ab417781ef064a47cc8368cfb02de1bec382852107661ea467a895328ed40c6616915124ce1d34292501fa85a4a5a5cfcb9f19f5355610c8d9691fb23f447a8d551c8d401e47e93a111dd40162a094229da73b4c1e583bf1a053ab667d93c72579355624b88f899eb03b475683c11af2519467a40ed877e0f2c0768d549fff1b5c3594ffd832e29a45b34eada052406c22d8e529cd340cc822845b1cd10b161628eac924b4ac40c28faa8fdf51bc1e583c11f95141e28380930fde249441695089ff318046d44ff7921a456c48b4f57951e21e250bd0c105b6535246ac8d5142d043e618810e9d2f3d6483389529b8b3a5c7ab48a9ab9622a24d9c899136536a66e28da89faf050c7eb830d0ef13fce184825a905323b4474887911fe20a447e4fdf951e0d2c4484fdd81ee13aa7ebc60902493f4e0a185c49f7f23ac47f88e902ea23f27d8d12d14210cc61a4833110fd2a2627684f109e62a227b8d1f91dae4ad27b0c0632a893d6e26a88769e6b198456745718ae215741ef4d4589ce446c4cb88891d21336e0ea85572262520a656d13b1ca916fe91f8a0089a328342688a12846b08d47a041438286092c168812488733f7c7e9845b1c71050e0a186090d69050e304814302490d4e2a09355071a019c095414386a60a9c168825906d2050c10d82c3057a19cc81e80f10a7a15cc2708595087251ea1a9c2a705a209641ac81cf0462050c9d58d45293a1924aac842b058619cc07c90fd06a60fbca7b45958b724ca2270c59728124b7a21cc5bf0e0a571c85693452442336c2748fdc865f062493d42cb834e03d42ca42a78c0a19ca0a1c609028509a67eb82cb054e0a8c777414382860b440a182690b7216f4ae2426984d209640a18f3b0ce615dc96f83d12a8509a612c81430ce64494627954104360cbc134812b1be2577a197c673224a15dc627874d26aa10e4382832f2a9a13a41ee91370d2110e627584e1267e10e43484269a6d2192465692a509d6138499f8bdf04d10a7671d8ebf053a3d6a4ccd0ab13313c9e75694311f293c4e15191689e1b57d415641df83be0ab2639d0a318e50a461488fb096cf01f45b34eb3827256da516c3d325f5285610b8a14933b28b44ce4e8980923a22375c4fd0dd508e62ce82389d37048487c46918d22564a735c07d2a5137f61b194849bcb0bbc7354dcb85563dfa6e3c64b22dd365679a82091d89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3420a841f040a04e405982c122f202b42a0821b1d660e34818800d147e30546fb8c4f0d5e12ec444807e815b45e410e90a30976138c35c8d44814b252467a8ee11cd2358c9b89018812701f40d78093031223cc89d409380fa08140d7823f018223cc844819722460c3c05288eb043a06a4056809305de0a644fc41a98f523cfa056c299121d02960d7807d0182448c187865711e6081420f83cd014a33ec0b78f3f28063f7c275923f2bba2c32052c0b32b420a6419280a52a064d92052c4eb04ce0a72049c3b70cae04140d7813908321c141c380d117b640e467a8ee11cd2358c3bf901880ff265c519407d818601fc0d7813900fa024c2c1949b031a4eb43358cfb015a03040d484190a1a570c0528119210a065c706927f286e3fc45c9898b042a093c7dd8d90835301fc03e809302723a640608583293606bc0c6866b0cd2029408c90850352065a056c13900fa024ca4d81af031a01fcad480ad023203045bc8197001a570c4da898327ce26ca0d4d5a90b06109492d8d47097102b695691fd1135024e03e81af0182024c184830d06f602b420c877d129206a408592ad1fda422415090850762233c28c851f09fd02b60498243061a030403e807f015a33649bf92ab02724fbc1099007086902b61868309035e02b408c8197026240fc0fccceb121d02b6956890f289e254a049c0c100fa01fc0d78093083202b438e81f9275a0c2c3829085129233649bf889920a6500c3c88cfb088a33b438393871aae084c4a28491131d07e60d7871d05de04e44a48cd926fe07e419b821304324cbc2e2955520a611141d5c98d1d910cde803849f1362275445189cd033a46aa150d2af286e4c9a0fcd3ef042623c20d4c13902f102b6049841900fe01f417781af027202cc9568127006a2f6caa2806d015a532c4a48cd9270e4dfcac8912d042614d448540ad835e4ab403e80930832049c5ed807f129233649c38d57274a084c9bf4093818201f403f82ef035e024c08c819703520c2c842894926fe336444980ad0df607e4a458bd90c8e2f4425b41f983f2225c109868b1d8e09fe62983b283f325b424d889e835301fc03e82ef129233649bf92ab0159051e1e383c51a0d02b69f782131c8d024e17781af255a049c89d81090126532c4a4937f1126500c67d8a391166269424d8a04812704e404940a1878e3d92049c9970125025644680eb256101f603f81af0272107c20a80950ac20f44ad780a106120304056811901f203c40cb8e0b1306212403e952a815b0c2409c830b059a2c6417781af255a049c89d9441215200d4aa280ad010212ec7e340ad820a0c241288f6b0bba38641f984eb24f1028609c807f012a56bc1e88415083e06bc06080a106060c34121837b16320b3415080a5023242145bc871d032e003478c81ff13b6260c418898a814b4ab444d40a1827256bc0d780a102322de438e8197001a02949f380ad0aee15cc7358ac0815b0c3c58c82cd186251048798200814b04e4ad79212814309449568127227600d408281092a8a0c3c334866b014207e4040822f19f222fc22440a19306049c084810522760bbc4b68b9f0531025620a841f00fe0bbc0d7813907be028417f830920d6030412880950232065c05285c52aaa58042ee851b00fa08040a5937321c9029607880f906120f7c18582ef014a01f400b83a5234223f2052c54301e203e415d830904a20f7c17f906b061609fc70c85df130642ac36c86d31e663f7431288290dbe273c6d68df2812b0f7c9568127147a00d408281070aaa025400b40a1882a107c03f81af0272028408c80c10e3a2de40cb800d014a0c341218147015a1714942919911e236ac1988fb11b2a3712056c243035e484c5d281ff0296148c2718445089102960d78119032e1c7484283df05de04e405294bd2aaa0ed4383959526e611142568fc9112e28aa052c1af16f2003408c8197210a0f7c09c921310923bb4052830f1912145c44c89db1455029659792a1076902860d78415255a47f451e8521113502564c0825103ea123c19b407f818604e487c807f29360c2417f830b051e013c17781af016608fc06080950576046407c80f1043a065c03e8017014a565c050900d141624fa050c4190a1202840ea85570ab6250a050c0a1015a0eac86884e90296236c4a440ad875a4fb42ac8942814b4154acb88b7015a445496d8448812b04e4027807f21f20304a4d81af047e0bfc1858205255a049c01a821d20da0204036809508322f6c4654095835e44ecaae92ad1e7a02cc04a937f09ca558429094410976138c44491ff0f4501fe87c8139009e06bc11f911f023206a42c186690cd601fc20c89ee80ff04e487c81a90b0606bc0c6911f210a08fc33586692b5204640278d21014a2d2c03f8d472a3a103c8ae86d326ca13ac2244d4788124b2425b8bd89a4304e487c85830cd619a408c804f035e27be4f7821d0182250c0cb41a9849206a420c8139009e447c8428119035e08fc87c8205016608740608b79032e006469093ad21b20ebc465483999b220e49bf4d21a1463cf41878705129233649bf883917a232244a148399aae3fc46a38589011a1cd4aee8815262906a688f9085023206bc11f90f90272013c0608249032e087441c93ad21b225240d483b32232147c9508319234520e61878d2121fe) (ReplayFast.packedGroup 6 0x75204fc06d059e03dc0d281af027202b404f905f00c204b4882867301460ecc5ed82490a4210646888924813f01b416780f501de02b406081af0272046404f819702822ac41d2836d04860dec1d583a9089245bc9e38816875706bc21a436d80da03dc07a80ef0232027c0d78197027a05045308c3d06da10d459790db0e0d0db6036814101ee04e41878e9f13020db462c43a580da050408c80c1074902b603682cf01ee06940d780c10756417c88286730146092449491071e364d4c36a8a6b015a3eba1d5c06d01ea03bc0d78119013e065c5588e8707560fcc867961487e701b407b80f501de046404f81af032e05047438c3d24ea0fcca8e8435917a11221f9c1a5035e0c3c121877d06f61234769890f289e3d621d5c11900da05041d2cc3d0272013c1a9836d8a461a7219bd2812619027e04f8162860323e4abe41a5866e19cc03682cf01de03d419b841f035e0c3408c8301079a47449aa951d0a36027c61e819702820d4c62c81a486030b3c08c806d035e0f7c060819702c6050455883a5060106964c181a4866f01b41b680f7083e06bc19b91050756474482f80a3049224a44cb8712875701b41b680f7082a06bc19b910520be11ec0518521049245744948f1a86db0cdc03681af2a750cde03682cf01de03d408c80f7083e06bc0598337079a4d548e8851b0a3a027c61e819702c6187c0a08e87088a12141a98c591306273c80f8f5913d90d4e11f8878866f01b416780ef01ea046420f81af07be0cdc0608c3d032e058c09e8ab114c20e941a9824311e22e94887435380da046461e80f705de04e4187825111fa468461585c52aaa188c90d433780da046407b81af047e03041248c3d032e058c187814125060c069a98448859f50a40364275875609d476442c5820a28a2150c8df06d90a7617295ab240d06b68e08c9f1749024e29a943f1cdd01b604995eb00d9024e0618093040a01b40678191035e04e4059812d257e4b14038804f035304bc2318ad1078e076c56888111701024e061806d032206bc09692bf012623aca2584df0dae0d9436783630d66237476e8ae88127024c0d7806d032204b409c841f082a0f3402782ef06d20d8c180409380da4afc049944b00da0b3c049c06d0dba49c4067841f2576265a036c0c300d901fe345807d8dfe1aca036c07d014606bc03e9105226e01b403f960b012606a420c81af047e04b40849105211a241c4a441a9825603e409c8861035e40d42c195a9084a40f42078081043a14f4ae2958e812706bc03e910500da04b4082813900fe063408491372c1604aca448289047e024c0bcc419211a25244a384911229024e03e81af025621845bc823f001a04b4082806d027201fc0c6810905124414a2091372c1604e42c195a9031a1094049853d17ae563ca50840f184a2662049c1392b5208746a9820280ff01b403e807f012610640d79105025a2f6c09580f9070e19cc46540ad929a124c4aa409380fa01b4095944b00fa01fc03681af025a44144b4812b01f2092481a8093043626ac052cd571291024e10e81ef28a636249bf407f835e01f40958861025a04245bc8249003223cc0369105226e04e4059807f08322f6c049821b1f8619cc7498ba3121d024e1028f3d043a428c41c894880ff06bc03e812b10c204b45bc801911e601b41029105226e02cc4b4894919b24dfc6ab93ef2ac22794290944109762224271902b1f524984151942680db01f420f841500fe0f5c095809301f206bc0969105226e04e411f806d0ae615dc052821b0bf216547de406d835e08fc09580f904920a3c430812d0212441489b813901662c6481a94412b0a01b4056821b0c2617e461281ad283502b610e90a3097622242718e810589024e0d7812d021221848829137025604e411f8249012615cc2bb80ad0bf2165462784eb28821122056c577014b0874851936926ca13ac4d3844881272c6449494411e3501fe20a841f00fa21840d78205220a44dc09580b301260d4c1e691d10a3a19cca20807f1f4e12ea049c093049206bc0968109220a44dc09c847b0a32148411f8673132e029410d90311755029610e81dd1871024e1db8861035e04b41028109220a44dc09588f316f211ec00682490a3e14841fb9441097622242718f270ce624a203ec07d02a2030c03e80a5012606bc1c383852046512c8fa800d0a32146c28e818702160424ab080ad0612090c67d81ff130640ba056c13900fa024c05281af2046042c056841903520c2c0bc894883530e1428d8387001a06bc81185190b6e04240c3851d027233ec1878e9f2b422c9c4c040ad80fa02940d7902301260944085818f070a1474a2081870a3255842db81090a360e1c006944b05de04e421295ff0d7608046c18fdf015a0c2c0d440ad835e33ec51c40a580fa06bc0528309015a030447940ad814a0c341818309082a107c049807d035e04e4956812722760414121837b1d5a23c485690b125f217141cf85d6814b107c83c4093849201f40d780a5030e408c04980a52276062417f807d035e0f349aa91d10a3208fc0ea8e9b0439029604982ff0616081403e81af016603048448197020a0464056829d08320e1c06893db058245e4052429d861601f417781af027206a64a48387070a0b0428c91792ac233d447c8e6880ff2224271807e815b)) (q (ReplayFast.packedGroup 6 0x8fc0148f7d11fa050c15e8e930ec719cc9584029922a01141158f25043e00a47aa876321aa36dc750802512651d8e750802f1b6e388c15488208053245411f822b1e4a087c75081211eea00a477b8f671b6e0f14638876318dd00a67508e2300523c946db8933876e3a842978c6f0ece1ec41c083d91ecd13de2978cc7078613da48ac933040a3a8448a8f7b0a5e44647b689551a4647e495a855b127e388c01489690532070a4b4d1191eda24547bd8ea1126608144aa8d2323f2146495a851f2af23dd41df8001060609642f4855b127e388c2a3852f0ea21d643a990950e661dec2b48969000a36dc6308f5e92d344647b683bf0a8e124c1cc482787b2209a4aac52f129b0f0c4a3c03d09bd24ce12889331a4647e495a85190a3e0c0cabc4933922a3dec75091191eda23e466393710ea602cc499493f8242481a499c77b122a3dec750852f22323db412a83c315bd24566db91fb1a462436750801f122a3df449991191eda39bc3ac8729121924ce75089151efa242c496d0910ea239ba485c21f0456242a492c07500e63dbc6598f24922b154c302853d0afe23ac1db8ea128620f5c7b348eb91d63a82486d2911ee9242e6378f24920f12a46c148fd8242388c7ba873108ca20947b348f99d4236dc475c2131ebd1cc60618fd6867701cc83a873121e24cc4048833b01d1237e46e8d791aa20f146b948dd91ba0f1c1e4904491bb40541e5900a91b7236c1a683471219236e43d83411101232e187929321b62cba462c6c90e160c8a3c9c92d285a24ca309c09d04b103060608577897647d2060d3410d72087456c857723a2512c28d851d018215f407b81190212344448840c180664d2483480c129ca4a0406c87928afb1ae40b1905b1ffd15de49d86b9043a2b6499193412692000472a8de70dfa09044a1448d8002123429e860f268215dc36f86128747069c03383a28aef12342bb860f269215ce000842e891b183c2b98001091a15f42a893c30c27183c10e82cd269243846c1842b081e1aec8348db104b115ce307848d0b0612ee0008142891b0544307848d097600040a18612891b0b44000860f2496087412c81ed045e528455d85730c1e12320c5ca31031522fe01d84de916f4c5c45148b38c06570a444c02525d2138223dc56f2b4107de0c791d280f7228c44f8541000207dc7eb847b1112182429e851d0b8a10bc21481b920a63f5c1b485c50e0202bc2f288391762116409088b304ea2004109807b13152006400913891674dfc8108dc891533c4473b829f1df1222e370888b209d07de00088a90c1207dc21748a98c12000429e86730249228e00087788cbf2f74330865f1de5227e304889b8002095244bc4430891224e06180a291130004444488b8db2478c20748898c12096c30488491fae22243be842e9113452c2e24879abfe10b2424c6090ef24c5c2e24839918a2d02418c51d0a322f22414c3d3085d01b6599806c902306c4a7547e58a1a1c242144427a32a2e12212c42708491ed6000825a8f53141c92b47a39ee60a5c7ed43ab87561bd470143ab92e61bbc4ba43a599b24dfc1d58213041a0e941e58e8c8f23092437146df87a2160a36ad603049d1a7649b804e8d37525c9b246258b16079a015cd810055188e4bb89331116187e9438c968c27160c2de857f0a9e4cea305c205014517e68318e088bbb04ac0d9869a8b6f19ac305858289ff110c8ae80df0251139650884911441138601281be89bf007c98244d1a0da08040ff80ab187901ae007801300d512ee2dd804e816301040584419878e1062247c609085d12369a4842e88f718247f98609086b050c5b54419877235621f9c2df03a90eae9bf8cd904264fba1d2cb6d042634321a9c609009d0b3e16783bf07963572176d2fd11e10b3e81483c11af109262d081fe848735fc9688d8c835f1b0c59d41a98a824bd20c5cdd91d6905e616c8eed032d03ee03a858922a502b607d89b0813f2a1c2d78a8280db578c17640699fc23f641e58d3c80c32d143da86e280af01d40398f44800301841b2836700da027c07b927506c604e40008069024249542c1892917322f3c5ff8a11053e2d42000c06d013e03dc030836506ce00040ef89108003018404f8001019e04e405992c52bd601c4027820503510006036809f01ee01841b3836304d64aec494806103b62a9c01d806d029e02cc57395eb0036081402b87270e62000204fc061031639540364065a42204a2030c0c30486028c09c809f015a160c9d681af031a03040368065168204ac0309105259204b483092c5047e0b2c10e817904910b2e2c195a90a7a3d2cac794a11849092681e959e848704e404f80ad035e0634060806d0596065c093839d02824b1434e40ad813e0f441eb806900da06bc12480a300ca03041658197024e0e7409e813b028203d45588e872a5e02b412181a5089254749a942cb80da04645ef4249813e0f441eb841f00d201b40d78139047e03041248b8505962ac40b59061229e013c88b8353275a0b32124c069049201b4032823f013e06bc09c839d030e0414083810b02122f7caf9959d01ea04641d285730aee40f4167821b09c21f92167d369043a22a49b281ef05660b3a1d2cb1912520db62218f1a859f13447fb409f8186027a0d2ca9d04a1027e0d282cf2896027a056c2510606) (q (ReplayFast.packedGroup 6 0x39cc06185b71cea3f5c1ac880b0eb60ab461b4359849a39cc06185b71cea3f5c7178e6d0cc245241ac45b7876e16ce70784311b0912de1ec8e4c879f2044128435987a6395a126c24d07b6393217cd4c50f950936307928907ba0634061806b1cda0be484f8e0f1cea09346c242f986fe54742218978849b39b4061821707a60f3c6e08e4d05f239cc8e7868d18f215441fe840b1cba4ccc3e5824d0eb6048c1568c7e849b1aac5ec860f16864b5c2d990891c260d641268e2e86b31aac2db8669096d0be61e28430849b383c73787570f1a0bbc0e280c307ba01ac0c692890cae0d6417c800505860a22014cd85134e24b400f93830eaa43c43ac87330ea2425c29780291cea26cc1268e4c93670f342c78e591cb900a670989a70a5e00a473649b18a5e0f2445f49ab842a39024d3cd85134b084c720499d85260012014c03b0052137a4ccc54125cd00a61db83cb078239cc0148e56828b05bc647863f0289263e2cb84a918d6166c00a8445102e1474357860725bd263680c8d63078640ca4c0c05313d125d68f695ff28e6295a4b9c75f085d044608882e492db1c0c33846dd87b2512a367c6cf0dba19b4067944b083a0f34ab8899692d3077ca47493f99861a8465e46a38002096234fd22f047a080a340cb0304b509b63518f8b1f0a1a7c7c441378d0209b409b410f821e45e2499c001085124b64aa8e56924b0004a674835834e0d168c283448c3b0004186861c868b069c72a928f05d644ea19cc99d067227f44ca832b13e10ce634c883506720d144f3461d815e09620b3c16728c5092618687b482cf09240b3811901ea03bc09f8c3d01561874ad08324922b299c520834113fd1876183830d024203dc0d3800119f61874336870304b109260b38119187a03d407780ab061a0d94000866904b253fc5ad41f580f208e41248ac082cf04fc1b281f502ce415c5b8416782ce03dc82f832682cf069c1b2813f01de03d413781f500f207bc0b380a284df010c81a41f584de07d2486c00110c201e40584327827e0c9c190426f81ea03bc09f8365034e00041ac905f2246013405586e11e8247ec89f91e083eb0b4407a80f701de04fc0d38001124a24543708b3320da24349db826f03ea095a486c36505120c9c81e85210a3a1874040890c922b04fc492836518e624541448327207a148428e861d121b2aec48649258e0624944ec8324924b53fc89f4915827e0c9489f8693085124360b7828906361874952933c921708bc2a64839968a20e247ec8fd042e08546ce48fd9e1e084c6d048f984260a5c90648b98b2e4be2456c001088a10fc8b7806b25590fce36886c915d60fca433c6c905b636a2408cde104a9164e591825887ff050c1ff45778aee013a1ffc69b27010cb6000884c8653164c19688b9065222b2196c32d067e27aa111c00110cd088689f8f4d2b9906ee00a800d03ea38620d4c535117d04ce177954881170bfc8b340298c0a10da002c0051ece3a844088f7d0a6a06ec3ac87330e5204cc05980c31a4636dc04582171eda00a46048b871e4904ce75080051ece20447be8db7086204cc7b683b91ee904ce0dd8751212e36dc75080051ece00b43ac87330eaa43c44088f7d042e14d421883b71cb23dbc5c384031e4a10a42f490f680b70ff421440059b6e00149458d22800b23e47508025035220447be853503761d5487887590e661d4484b9077000a3bfc72c8f6f0b1e3db499c821f00b6565c792405b97ca3a840d481bb0ea2425c47c80250eb21ccc3aa90f110223df429a8e591ede163c7b689551ef64b147119077000a3bfc99c803b21224cc496a8c0900b6088411188fd0266066c06483fe9023204449b8d2311f247d247ec0051dfe425462383c11ee923e60d48ea1079a0f5c7b689551ef520467b380051dfe3a8447c8f7b1022348c01681bb0eb21ca47ba83c7152d204630481bb0ea241dc0028eff07ba030c47e9289086e3db499c821f1022096247cc1bb0ea61dec3ac8729000a3bfc750856b1a4623f47aa8e211ee915ae1e48b12837715ac7bd8ea11b6e39bc7be802511f242d40dd8f6707ae55dc14c48eb8a7a183c7eb857e8ad736dc475856a835308147508db70412085c7928f7d0c1206a22b5cea10a5e13846db408b807a0ef492c40299b6e3a849308f6e800b00140148d22800b24540028f7b011609048e383dd2362160a045c0051ef6022c0148c9d1a4500a60148db685bf01540514029800a24347bd400580520014045c91504563c947508f5f057a3a4c10388e68053001475080291a4624541158f25043e081411f8cc70ea242443fa8f6f125a022c7be8143057a3a4c487408b8052348c48a822b1e4a087c1028ea1198e1d4484887f51ede24b429782de800b3a840148d230a5e24541158f25043e022c1028241047e08f466386b50ea23df4848858b0fea07947b78005125a137a045c08b1b6d0b7e2c581e5000a137a045cea10052348c00f852f122a08ac7928233043e2f9c492820909c21d443ac875321221ccc3bd890b0fea07947be8f6f0a2624b4477856d0ad6195c2f489550b8a3db483582df184a3d7c7bb8159011602cc092492d87920f0c7b3858f1ed900a6750891504563c9410f80291b6e24b463740299efa23f47498f7d11fa0af448a822b1e4a00a4750950f11cd00a62b089150482) (ReplayFast.packedGroup 6 0x2f5c7a640cb8cbe3abc7554071847e10a200ec00304721e42001c01d03060e1c001401d8a060074038801d0a06000c0198031003217a4519800303b618245828cbd15962cf46648d0300762bcc3a887530ef6305c1e18c670b1e320403a8711019603345f192e31929007628185e9000600cc0188019003a14d414881bf0eaa43c4067930304e1033e006818300060d941b49587040500762d38a330306000c0ed836506d22b6c54f8b0f1a3a2af401d801d0f861cbc40780cf16924c24aba8b63040a3962067c0730e2900765198b7703b600ec38c801d019d09c629a81bf0eaa43c43ac87330ea2425c519818300062b8c5e18aa31cb209c2148c00d06ca0da41028217041607ec5714271977613dc2c78bb6832314bc10484e08307000c1eb83d90322060c1b483630002049c367825884d718ec33242658a76009c0df87590eaa43c4399875121223024516951e83cf053ca8f41e38a5a49aa038c60916f5000e001805500e20004309407184d6182402795ea800709ac5d08a3300e2000caf58353040a2e845a88bfb154e2eb45f58ae7005a4e0c3a89091212a1ddc30480c30286078c9718bf30896033a0f1c07316a2076c5e782910626078c9f981e717e214541388429038e0ff42018bef0776421a001ca3304ca01c41b38c1b17862ddc103802d037e1d443bb800300e24b8c64c400385462f0c17781db17c2000c16383130a2a09c21b3ca3305de01c449f861706ca0d9c57b82bd12d1185e0ed8549004e185a49fc2ef24a9184e1b483630c2509ae13595ea8c2f3cd4067426b840a28cc03881db04d62bdc56d802d15d22bfc5728b051612087415885490c2e077494d8af484d70814519807106ca0da410e930904d624fc65e8b7b19922b2c60f83c92a7d24fe0388027147224fc51e8d13286128f60ed82b1198626c4568493f80e231fc90687551a2643c449f8c7b07922ad249fc1db1c3a24fc4d88aa894732ddc5b18b5317022a7c1e4858915b909ae0388a33147228f4090826b05824b8c22c4a3d86ca28cc1b381df147a2fdc5bb8cc318361a848f54a3d80e228cc01381db0a92033c5cc8ace9473081465e8b7b1992307ca9f83c5019d28ce1b48363146300049604a2d833643dc63793312a3e03a426b86e9234a1d1487345038002492a236cb8f2be500761e5801c88ab125c28141578432162403a9129247a31820aac45502ae05546e844559a1e3f820d5c91d08b105960d58164826704cca36846d08aa40da375c6eb0a0928a60ce930e944332bca1e8e2908d6410225acfcb0cb63f3209dc13b096a369c82e4a0b81860edca268d5a93fb165c72d49f980023f5a4f8c0c3217628b216ec2dd2ab927be668907d1a1108a62e9822893db081412849eb8dfa505a4f3c521275607624f2c547077e15b24ead4ad071a003400790cc872f00f41e08396939b1804217490b978249a2049c5350125230e2ce890a8daf14cc88044818362230a18ec6d7063905fe0bf84808d131bfc34448678db2219a413c0c3104d01260248c4883ef1b640fb402b86fe00aa4d9c0a9293108d60248234935703845b349a7834e3a1a4d2c11f1d3516c629985b0929b18146524621a0122cda18ec621063912060c7848090a7000442948d591aa0aca344c689281d1b161af86e70c761b12496cc8d03fd23ae0d388b48ed700cc83942578ebe095a3b1c45319dd1bde10d869d80f6508a2d9c4bb129114a6000848e841b365c746820d12d50ec624484870ab20ec21acc3590dee1bb45424359949e1ba452940bba0e202ea126d4bb058504cea368e90805304cc0148e750a5216cc72641339cda14a472683c7078a24b2014c001049a33dc099824d19ee383c294876b1c5e013ca5e88eb1b0a00a4739424d8ed61a741ac8d85085e0d641268e730a5239343b585c526922794810469d8ed61a740a182ad05860934739876b0ec514a629483d725ca14a2405c0c3028514a6294928b19ed024e03a8e6f2472162410b8889099e024a334c7cb0eb64e0a294ce731b0a14a473a81331c1e00a671780290a5e19a4102821b198e390470b875100e64244405894d1cad202e88c9111043e078c00246698a5e00a43348e57078626944a345299b0a39cc70782170a52006c66387510eb21d5484b873321e2202c4d98e56901714a41e189a68ed726ac3048e751b0a202c70b8e0f042e1dac67b85e9005213dca608e56901736143048e750b16084470786091cea1dac67b85e926e91dae3b580471cae275449b880b1c1e0934739876b008a384c0238e570a8e00dc29785e91cea36140128c41042e0adc2c58589043e279a405c2051c1e0934739876b008a384c0238e570bd2202c1df8e6c901714bc60b880b0eb613846c2476b939a395c4ea83d9139a395c3b589d493cf385ca9e8e5c939b36142f489cd1c1e31042c585891c2e2e1c72e49e5878a39b24eace0f1c9a00b41268e730bd20eec2a390e8939b182473a49ab8c1e39ca4d3c9ab128d25e602290d4925b33dc1268e728cd3530470b9119043e24b467b86691ce608240398cc70c121d4484881e50b0e170e03d85c2925b19a473980510aba0d648fc8e0f0456076470b8d8504121824061900716ae096a3b5c03121a919a65a1824d0c0a1dac8939113096f2b04051435986b212da2dbc24506064ad21acce0f049a)))) (q (q (ReplayFast.packedGroup 6 0x512c02580a50852183c6ab8a40814b136c1f7875f061a32b4a258aa30d560292025c04b149a1d7a551c1a7023203bc07a816102c61b8454fc009075d293626d83ef0e1a4d849a48001061a32b408c80ef01ea058c3708429049618244db84919556060a245d35323fa1cba1f7c1a708e22932025c4db00960fbc085848b264e371ca6c404b89b64d240d3849127be1c140b38969008e041c025839c89232a7c248870709b611c454f8fed000201ac284876088e3042c0d394d7073a03bc07a816100961b8423883b10a4245ba54fc4910616294424f8a40949b042c243848b0c9622b2248ca9d07df29042488a4c8103166c04083ef153e190e3218670953f1a5c10e81f4819b313c0668673224a103a54ec4db034e042c8828e6501ee03bc07a87312a621b841d8916f0a42192c9d94a8d82162ed4882496d831a190c4b64a6ba9924cd49b4918314d31914a2a4a29a75654dc6f747a791fa361a2fbc6f30f4e28a2229c5350bee06fa099c453026639840144a619bae36a252dce630786393a3b1cd6500521d8c679445382663a4401484531cbd296630484290436391416ec24b12e5000e00182dc94af000c96c4a53800657da4c7c003131d09be001826e949f000c91a4a3f80063232036c00300d90886001822084ff000c13f4839800620e20d6c00303590b2e00182ca947b000c5344a3980063bb2479c00311e501860018060873b000c1ce4a3380063cfa516c003231d27ce0018d1a9183000c46045958006165232ac0030ca927360018cda887b000c21e48cf8006233a0b1c00302c526960018a8c8877000c21d45e38006178a2f3c0030bcd266600193fe88e3000c238417f800605fa4b4c00314b124fe001930a925b000cb0548c38006510237cc0030df122f600189a49157000cac0482580064f5a210c0030841205e0019560901f000c6764807800655723fac00326ad1e460018f36809b000c02645c78006171a004c00300111e1e0018c528eef000c62645d78006175a3b0c003102d1d260018c248e7f000c5d2473180062dd2397c00311791c760018c068e33000c5e6471580062e52371c00316f11b3e00190888d9b000c5b8466b80062d72332c00316b5197e0018b448087000c021464980062b0230bc0030e39184e00186e2832f000c0cb45ff800651f22a6c3d9014512dea8d895888d7097407382c0867b11ac19e440d800632341014319801a423a18ac02f20f50c161688649060e00044b6825a85b306cc1db87131a5604ac0968c8323a2041c7c983c9077a3eac9648f9c83fb39c474041f5800612da0bcc0012bb1007600e817903fa007411781f483fb047c001801d02f2036415d8867060a230c3358613081a07f408c8ffc82f3000c33582bb15822d3c345817883fb0b6416b9385062905e600182bb01b2219c4858b4f142e018200ec00305760364433811f02f20b6400e81fd0c2617fc58c82cd26be0c6c18c86e3032e10342a645ff800617fc68c8b5a83fb0aec06c8867023e05e400e80010c1a0dec58c8fa504b105e615d81fd06f60c3a00ec00305b205e464691c3045a007430682cc860b000c2ff8e8483eb000c15d825103ea0c141bc80011e7e4f5412a4613800607a41178b4e83fb419c48585ff1631029e001820103fa31640538806835f4c442b381ae8447066c0ce822286e7000c0d3928c859306741ad867f2782135c1b991a705921d222e4c965124624c40ba89108b57042461045a583661d822b5d0a32689152e2018ce08a5f10944e6840e8a5b00c48844515a612376a27bc46308ca00a20f0c1a703c10e6610c912886d3000c403436394b606460c883c1077234d20c8cfb9078e34da059c0511839016e1b48e3100b6054471e405b9bfe0da47188001016638fc28a8ce906c638ec6bf8e6f01261d440c88e35212a163c1cc8e330bd2016c86f43639afe0da47188dff0a2a33a400f80b31c7e14d410b8e6f0ea21d643aa9095212e1ccc87881911cb238e41b18e3483231d643948dff0a2a33a400f83691c620f340c843998a2a33a46ff83691c6202cc71f858f1c660e6427b451586d24a2c7184399842e35fa0f1c5330b4a1fd20e6c54b007e00b42998c711822078ca1883e10f5616ac105909520ee1fe484383992672073491882f304c6040c3c38c0c8a0714cc1c0436986fe37a21b3c20b26050d963668750867b11a401443138006180c16542a580f627f2059c0b319d20a947128731016633a41898825129238c41b28e3c854b02cc67483131c7a0cf44128e31054a0d961e28e38867b02cc67483b7054a24dc71842a59bfe0a941f040b3816635fa0c8cc271c6502ce6ff801b062638f40598609200a38541b2819081670c4c71e8e310792015419e8609286202cc10485c91c2a3844000909c867b0c4c71e82051bfe0cf46748cc70eb21ec41b387fb1c610d9e1898e3d1bfe081419e8ce91afe009466383658eb21ca46138e33079a47d21b1c58f13aa38cc94a8e36867b0c4c71e8dff0a5e35fc0128205126e38c40df87590f624bb471c4313933237a2148c0c32c364a22059cdff01660a4470840b39bfe08140598d7f04123854304909c852333a43fd87b30e5615aa138c0012041076e19e898913e60d0c45541838306076c76282171fd5076e10982191de9060e6cd873f1bf1033e001892c819b) (ReplayFast.packedGroup 6 0xf0464283fb15a6030c0a182a487f70f046428b83076e0fec6368b87079a2f2c5858c51041250c220ccc9b131e32e21fdc3fb198a2e0c00f83b725e21efc3958c2687f70f046428b83076e0be466583dd07ae0f4430190dd15a6314463682050a76251a1f7d2f1211601da1e0c3c116150f8e85c807687832e0c1db831d18a20f341eb8c6d198a4bc43dc87c507c90c7629d83ea85f32e0c585831d18a210c417c831d18a20f1c65843a389e613c401e83bd07290c76585831d02a2331218ec21705f213cc6638751212a425c86f933318da163c64242f995a6030c5698b0b042e0be46288c2307460f9464283c1198a0f8c18e43c198f20f7435584f118da54741e08a5c87c71d643d88c7107370f1465842f99616009410b853507b60f6466282f9190a163c636839b1dee2e9a1cdc54709e613c401f81bf15c20e6a17ccb0b09e60be499943c1877232c21d1c7cb0eb60c769cd95d31802048401442e98da20c74174426384c619ec3c5439d87ba10ba1a9c06700c648448774345a5463b420dec05b1db610e20abcd5f1ad635a46778cdd02ae34e207dc3e3087d034e00580111ec1019692b93cd0fa5012e02581a700ca03dc1a240658096069c1a280650002012c20e93491fa608740d380ef01ea0d4c0b0808101f6012c000841d26923f4c0328205034e087407780f506a60584040839d01a606f41c68527190e360c0a79035299e2aac7e88ec5111237520dec0d300960194000841d26923f4c0d3821d01de03d41a9816101020e7410283b7037a40d4a678ffa837b107400080fb947e04641b840d3834e0194000804b083a4d247e9821d01de03d41a9816101020e7407d8c871b0608141db825905a21d7c9278119100e26641ef8b19059a0074222840d06220e8c555812f000a034c2888297037a483480143a39556001480b8df911f23bd21cec41d000204841b8c75f04b1020605581eb010103ee0d3804b00ca000420e93491fa608741a9816101ea0e3428c837101de321c28e84450a4e360c10283b704b20b443af924f08220f3483288bd1e8200dc07d8aab073903ee555800501a60a5c48840d39a163b8c76f8d9b1db239f400d861901a603ea1cecef509be35ea1b8c22b14590d4e07a9349034e1df48a788b511aa012c03181a702d644dc8308f3b0efa000420e93491fa60edc12c830f039e269c1e680ec80cb0004025841d28d2019407a80ef06a6058c05580010096107412a435380ca0b6608c8117014503b65558183098d02961d194d680cb20d4025c04b014a048403284db01da000416c87090c0201ac3b0845885b3012c05282d90242019426d80ed034e00043da82550e1a1f9c5d8845885b3029407683530096069c052812100ca136c07682d90a4622b422c42d9834e012c032821d014a04848e2811b09b64d242068241045e0b644f9818d0d2d0b6602580a5024201940d380ed238a24ec10e811b081a08f4117822b05b20bfc160850908750b662a18a250a122bf20c8c6bb0a29029602581a7014a063c020812901ea4352052c1a70096019405280a9296504ee72183bf1c9502960058011020e058c877406581da012c0d380010a1a1df479d87e50d921b2c09d806500160044023804521de4abc0528bf901ee24a42fc40658096069c00087e50276019427d80a981ea045c1b94065834e063c02080a900c904ee025812102d903b6931804b834e012c076813b2896536489d84270a32205a09dc04b1e764d2409d87df0866012c79d929f0b0504ee0d3804b0a1a1b1c00087e501da100c8f88f3b0efa4d243ef89c314ce290448a8a5f1556132c1b840ed809603b45c240cd819a355a076c04b255e069c00087e50a1a1b2c363929f0efa03bc07a86e1081e02945fe8d8320c2195410e825a814b03d407786e1081e069c9a9813b1366020683681968097136c1f784db034e122c16c89490102059c09f80ed0096029435580cd83220f1420c404b834e136c24582d91292020409f80ed02ce012c1b580f7073a417c0668cc0873b03d407780f7034e136c24582d91292020409f80ed02ce4d240008119073a1b84214860f086506460c883c1077e35320c8c3fb1fdd02064a482d900960dac9a48cad01ee512c0408aa303210206656944b01ea03dc4a482d900960dac26d9349034e0004430812d20be40d4083850912d2334c066809d010210a2066c49f09c9020681e8673019a0204207419191aa0642076c387070a4b940688519102e03b480d83c11acd11c607b8cac85b325249a481a7195a03dc0b0944b05b2205c49685190a3e2894219caab11bd0b66656944b269200046ab82d910c2183c21484330e9a03348cf4433995a512c1b1804b05b2069c07a903520be337c1b58ff1043203dc9a4800111aa059c19381ef13810b66a258d5701ea03bc0d3800102320e743708632814b535c083850909b64d24a3189688097136c9a481a70096029416c812b29b2535c89d82ef091604242198471070a4b940688519102e2632238c4db05b253640d3848b08b110ce5218a4b148a286c21984a70c821f6c511882b02ce4ed452442d9834e4d2426d804b014a03dc07a944b08e22a742a5905f14820b641b1891f02ce23522a5c12d020e40d443085090a9625a470d80a288e3136c52684711545293607780f50002069c08c839d0dc2)) (q (ReplayFast.packedGroup 6 0x399a1d1c3b1075d0e6e41c8298873306c4956436580964212189c60328a90b2e3358580854b084c1578c9282ff1d3c284861280ef0b2c0bf807715ae119c57d4077854a05fc03b86dd153101de0bf82a5258a2c041658077160e14c4a258afb076e0f3432d8af113ca424c27984f129610a960bf8aef02fe0f8c1654193818651320bfc19305960e6c0bf82a5166a512c61f417f8626064c165817f07460d94a2580db073230bc98d83ef2b9e186c938439989e616249999097101a0e64602436587460eec23384f3164205444ea8b1124c62ce4594821715360d9466343bb89e630eca2589d516de2cc463a83651a290e8e231846f1662036c1d1802706fe14c427983bb0a120efc8418c750952166c3b043bf8d42304a1ddc53109e613bc2768a79299a31d499987cb0e6a420c96e869915490e8e10c8c1282ff0e8c0bf848a8747512c06883a308ce322a1d1c0d116550e6e165819308be11a4865944b18750c4e03b8cab00ee0c4c625819300ee0b2c233944b167d0c4e03b83a2832701dc0c9820506260e6c62583a39956118c165439b80ee0b2c1e683d707b231a465f8cab159a196c3bf8b7c8627064c10283b705960c4c1e683d707b20e8c226839b18ae2ae4648865b0efe2da21d1cc5b077e329a1cdc4f308be0eec1cd83a326661f143f043bb89e62acc5648ac325e227543dc8bc7156d0e8e22f853109e613c4276839b210618ac251439b89e613c41cd8751212a52c462a89d518bd0e6e1cd8cb507762dca1cdc9d518fa0eec5b2431385960edc27984f106260f741e8839b18762ab4614803d072a1efc3dc87690f8a4ccc617844d08be533461a8c3f01ca241c5ea8bb3199a30121cdc31307a20b2c21f83b7004e140c3d5909505960c4c1ee83a308c62afa189c2cb298e0edc1658313004e0e6c2818463296e1eaa189c2cb076e13c42768313155a0f4c6148c3b25e2196c1f5431385960c4c1dd8b5886270edc2798751212a425c9789333185230bc61d8467089a117c5908c3507de30fa0c9c313076e01dc16581931956312c1e683d718d232fc978852b0cb6425440289e483270c4c1db82cb09e613c40c983c107ca0f5c1ec8c65194e2b2401e83950f721f149998c7d1672113422f91d1192252b465a43e587820edc27984f1185231141ee8aad007a0e543df875b00362d643e08c0487830f341e88c4483270c4c1db82cb09e613c427683c10cb6064c1e68467089a117c5908c35187e0fbc617933307ca1f1a1f7c403299a574498d419385960c4c1e0865b0ac20fbc61482cb09da119c2268b2518ae036c8e8851d16be110c10b89c5032627221f7c3c10cb60edc27884ed25e20fae3dd83e58fc6128a1e0c3b718760f341ec8c5b077f2afc97887bf0eb62dbc1ddc217198d0c4e18983b7059614dc1f584f309de13b423182a518ea12a4536841114f10e6e18983b7059614dc1f582cb09e613bc23182a518ea12a42018a6c86270b2c0bfc45708c6322a03bc2cb00ee0c4c1f1839b02fe0eec1df85970b850efe27984ed0826107453743bb859601dc189853702fe0edc1f582cb00ee106418940778a8205fc1cd82cb00ee27f41dd407787ae0f341db807718b6119c9aa8b2480ef150496384f309e201dc9788395007a2b2203bc7b9212a1f14402807707ca0efc1e08bc4877f151c1df43e5977e0f06304869c877f14ac2a0865b0ad2119c2f4935525ea2c5a1ddcc7508ce4d54594431382fe0edc1cd84f309e201ec18983dd07a22ab4614803d072a1ee43e2860325ea43745d98077185d0c4e61d817f059613cc622865b0626107c2088fd70ce629ca189c17f09da0c4c7eb867314fd0c4e0bf839b09e613b409c84150b8a2a2487f8a8a82ff47d4165817f07810a9623194be82ff0e6c16591f5084e01ec1fd82a5087210cc21b85c7094e0c4c5778b2118760eec2268c350e3a45740bf864f129a4f6462283ef17650eee61d83bf188a180c34e83e516b10c4e25383e30a6e0fac1dd8313298d129e614843f88c6316a219c39b087201ec21b83fb23ea0b2c21f88cf0866122e61d844d186910ce1cd82cb07f610ca21fc433164110e630386af0b8910de2fd93ba886701ec22b846319162cc430485c527761abc4674427854a0b2c8fa8c2f0833118c63a43fb859647d4237846718750a96152839b8002050c16591f507362bbc1f1c46315f50e6e1658001028647d41cd8c0508c6304a1cdc2cb00020f8c0a191f507f605cc3a8821b073630ec84b8457177e322c03b898f18e90e6e012821b089a118c1cd898f18690fee5ac846316dd0f96012839a87c7050c16591f507830f0461f846319410f0622f846918750e6e5d98c2f180a0f8c3ec42f98e0a5532165cb0b17060b2c5e582f919960c7630486f68597082418e8c8505962b4c1cd8c51078231b41d187bf0eb642da1e0c2cb15a60f0417c8ccb13ba48ac2018ba7002238344d88cc487370f0417c91f519950c761e082f919960c748fa8c50863b0b2c56983c105f2332c1f287c3212e18243db87ab07461fec636843719890b2e17c8ccb0596427c66283fb190a2e0c49b8c5116160e6c18e42cb97060be466583c1083233140618603073a1aac1658f3a883331b417c8ccb126e31441dd83fb190a0c7458543fb85f2332c49b8c5119620be4665845d089610621e0c2f91996) (q (ReplayFast.packedGroup 6 0x79c12a822b29ea3cac10f8fad27223eac7c98eab005a36fc6379091175d04360e682df1a561c4c0f38f93000e3aac01680c313fa0f3c3bc82551f423cac6df875f043e08242c8872d029e04320f3c6091d563eb42f481cd000e36fc620858b0b123cac6598fa0839b001c16f8d2b1e063aac06181e71f5a14d41108fab04ae0f0c7c981cd216a17a43aa875321e21dec36b8c171f4213b465d425785be34ac06181e70e3d073675582df1a56001c06182211f56079c7d68f0304ae0edc1ec83d31f2607347ce425785be34ac061800704aa087c78182211f56152475581e71f5a14d412b802f21aa00dc6df871f2b45095e16f8d2b0186001c12d81b104423eac0f3928b1be2063c367871f200e0a847a695e70bfd0886307829083cf001c0b9860909f6095a003c2df1a56030c16e821b06223eac7558fad0a6a3e0c6df820505be34ac0f38031005e0a0c65d84bf076e0a943ac8733000d079e11085e906223aac16e821b1f5a14d46df802505020db462085891f42079c8514281844209042f482dd04363eb47558dbf004a081416f8d2b0e2601148fc92b50a3e1484abc8281249254cc1458fa1051e50621b6cfab1d5608147818383182d0a0e755820505be34ac018802f05065812003d44d005e12fc157815318c2001c989431185be34ac38980c307ba183c1ed806b031a56a4a1d8cb706d90b7616f8d2b01863cac16e83110c120882188cdbf1f5a162c6208eaa85bb17a4110c221076e1c4c16f8d2b08520e740f3924d036650ec2bf8583217651fc2a787050c2612bc16e853083cf1c4c16f8d2b076e46547c990d307fa08147d58cbb08063e842348fad043636fc7958f8305ba4c0441e87cb06221cd40f38d8888d33aac33493331b7d08861e18f93073a11a4110853b1d55088620883fd21a608141c087ab0f661ebc84a90970e6a43c41108fa126023cac10d8fad1cb236fa234c3c31f26434c1ce820505be34ac214841f07ba3eb47da8469070216243d990a50e6a58146df8f83069a4b72234c39d07863e4c2a5853321a60e043d790f10f5a1dec3d59095040a0b7c6958bf51f42088421490a307ba0f4c7958fab1f3a162c07485470bd61fe4234856c84430b7c695871307fa100c2088f9d188e3c0c58d80451f56403438282208a9714cc86983810f5e43c41028a6326061b5c7958fa10822428a1cec2df1a560e744148713258e32ec2ad43c385be34ac38992c6877b01ac59642df85be3eac0a8854b00aa0ef43ca42df80aa0ef42b0805505be08142b483c31f5915a62b485178c12145c8fa456980aa028c7c983c90ab708143ca454b80aa182a1e1c3c30f2911a631b867b0c4e1b9c1e090bc878711a41e18fa088d33ebc86384690b4e1ae44b244699f5e1c4c8e889d5097e116c7d143c39f56028c7d782050b120f0c8948f82878734ac0518205102a1d6c6638eaa877b152c2ad95e50ab617a47d583bd1a560f0c7ce858f1f42169c2c484688ab73eac33988948a9705441dec3b71a563e4c04e8713077a0f247ce95e91f5514de29b914682ff10440bf4537876e4b2466945319e5a10a21d1c40b0745038e071939c87370a3c1cd82ac8a570abc15880288417082c8c3451789760f3445c841f0002240a28ac2ab133914361478e9489f7000420f8143024a3f5c339839d0145107e20f8fd709f5140e31f847d218113ee20f81430ebe28ea279d0c9218907864038141139902a605481e0818f031c98144f18a6a085c44444ef8cb6279225fc4ef1c5612fc01444ef89de054471344ef848e38aa276c3d313e1136e0b6888484af10bc21495ff04ad0f3e000822b079d12fe15682c31c5a19cc9664317804e00840168cd0854f0c5c87182a726450c5e3028316892f002c0089615209d0d4e24b929c84e707a412d418f82fa52420b9c1730002086c913877882e7086c5e9410d821a0b0c0d8810d0252063c139917f22ce14840c391c7048a2d04339823d0456265c3398a0514220df41908ded28b217bc4c2410d808a05cc1a9810d09b50d4e022802f21aa048408b81b100023084276835282e7011401781b1116a048408b804502e612fc14e81d2897f01140178121036212fc1188420897f00bc00a80fd02420af40b9c045005e435409081170362000406c90fd062a293c51f8c7713ce0b448768de10d921b1c25f8445247e122413d84e504aa273c10f90411dca40ac7ec8deb1e8e49cc0b9410d808a00bc86a8121022e06c400080490462156c0e9810d09db28fc40884e58286087226dc02f1bfa1b3463b814909d109ce0d8810904e513464bd892b05e6246a05fc0010216441489e8129008e42ec05f44cb91861162263d3230a2d02ee37880ba894f18043094147828e35b213fc6d10c8e09fa251cce319a2085466b448b8082103a237ce0708de3baa234ceab1f5a1c7c9ba4443a42a23246b0426d84da265221fc84d1eb621c221cc1b3224510ce3489358884f51d412a44198002215220ac33f13a10a0600a8281040507ee11681fa875b10241d643fb845e4f42131c119114d01de03b8262859301dc16443ef80ee1b121f5c0770b090f9603b909a86bb01dc1ae417b80ee05ea1f1c07710050f0603b87fe877f069c51f84d0821b43f408643bb81ea0dca17bc2f711ce0c1447682f111d10ebe02681d8867b38a46578a21067a) (ReplayFast.packedGroup 6 0x2aac0d441cf986226646bb41ad81de03d409f80ed024a014c93380f70096069c181824b064e07bc0d6831b066e1a7a0d4ceeb1ae6411c0d48f1e835b0c0c1b486e102420c9467d851d278e0dec53040ed824a014c09f80ef01ea069c07690ed20b209ba0b1c00108550496029813f01de03d407b81a70156509442191230d1e2d02076c05300020964304821d00a604fc07780f5034e07bc137405381de03d416c805301da30f4055827a81db0b640d380ef01ea03b40cb80ab00a609ea076c05301ea069c92281ad06da43b436480ed039e2fe2076c0ed01ee06b416880530a0205040b0812505b203bc07a804b24ea3a4c5088be903c2260c0b8816303060efc32e82cd051641220f0d61304d906b60a0816101da014c07b804b0672058c17b934b1f09058e0a0816101da014c09282d901ee03bc07a804b13060efc291850d17d20c42076c053024a0b6407b80ef01ea069c000931704a2096c05588a70bb6554c37e819702c600445b086b7073e0ba4100898304bd014e09280ed00a636c4076837b00a6049416c80ef01ea06b40b19479077e484a0d6c12500f2484a029c0ed06f60c0c186812505b203dc07780f5034e014c05581a5130613120d2c189047236a40d6405381da0c3407b837b0606049416c80ef0096069c1b48b3302c6050493a805317da07844c182332696275c3b08a0120821214b06405385b2069c59980f701da0c34181812500a6260c76a405382420b6407a800106e6014c0768303034e2ccc1b48141027a0dec18680ef00960efc39f93e70a4616841228761127e2ee40bcc113085903b6090812505b203dc07780f5034e0004128825b0156098c1b48b3302c6095c0d28681077e156c0bc851f0a362314358833923a24dfc076425781de03d412880ab024a0b642be82d9034e03bc07a825101562ccc07b830524ea0da40a08163043e0494025833904ae2fb44c1934b1fc6373c5008ebf10423cba12bc0f705b2069c07780f504a202ac59983390002058c10f812100961a041df81790a3647448be8720824b049416c80ef01ea16641df412585b203bc07a83a511460dec0928609113602ac131836902c60e7c22085d71c32014425c8256824b0e94451812505a203dc18184c5864e3b521d2c001109109ee1b68250824b0e9413d80010ef20004168850102490e964fc827b81ea520445182a1113e048416882d901de03d402582450156160c1b48163074a050413d894f098a25421fbc3df26d60fda2bac04b0ae50eee8f6810b01de03d402885750dc20eea2cac0ef01ea1b84a0083728aab4a646f28006892f129447d4279892e09e223fc28b287110d61ee8042875b16ec21a43678a6a0d9a089c1132c1d000e0c3800281bf037c23f41fb8aaa0eb203cc07903f5030e06194928ab706242ad43c382720f0a2c8c03b0e4916160908f708b0341844d3457f8cbe2ea219dc2050da9083e107833a835b06b40cb44b9831212e22b6ce970d050a76084829c859f0b3c7244569828e4fba2adc17d14710b9613b82e48a9f294c160447f88fe556ca4644d7811221cc2d7887682ef1b6c432415f950249dc0bb815f0fd907c626b93dc83cf07c40f3913689af19445144201845e08043438612899b221426b84cc8a97208c840453b87ba028a299c533251610742f94533a5161844299824b014514ce251896312be127428b893d285a566c74090bf282e46a20fec1fd2b35128e0a8867284ff09fc3364213894627bc10b82131a810fd6201842507ea1d3c28585090012203a123c247000d14c66f193a28997352c6a48d5089170874272919e890719546c1821c85cf146428f81d105cd11169fd941081ff4e4c07f43db84ce08ee0f4821c8087030c021860f0e0a10ba021c0c307b60c2c85d806b26d240f45bf91c7088a0474021830b057a062451e82d104764b02222c3db06160b0a1edc60f031a030c03583db0906048422244838186120c0d990bb00d655342458189008637c2245c60f031a06cc79d83db0e62132a241c60f23151116ad98459067a5474aa6844502461e4218bc3170a22340400d8d8e88d3293ca5d44379e7610ba015c0c300d5008e667802b251636046c780231c010f0e2ed85d927290e761e087ea8723081c0b98170840f264c6d18d8b040e36e21c1c9c70272218a106c96b041a081c1098dae86db00044084313a146168c2f343119fc63afc10b8dce85bf28fc10e42dda0fe19ca165c67307b604aa150c0010ebe37842174291aa6a0a2c6fa8ef0851708546aa4283808e122a140c8312319095e00082570ebe10aa12bcfd708510886084916c841308f410184e483cf018c03389e8839b1ad412d40cf8232047c067407babfe0e42038c07b00e216ca03dc60900f601c433988b7039a00048108dc31b7226ec469834312e629220e6c07b0ce61824449812480f7181403d410d935221a4463407b89f61abc356866b062501c635786ad076e0434038853d059501c603d83b7000e01c48fa8f9e80e316ec2b986ad0d5e1e1c30a850b00e2192c5c681cc80e316ec35786ad0e92178c2048070839b120c096407b876e1abc35691f500f632ec21b87870e92028c65d83b7171a11f478d410d8ce60edc35786ad0a7a19ac086903d0b2904364598672800f0b7c69581cd008a209c086871305be34ac00381cd0186))))) (q (q (q (ReplayFast.packedGroup 6 0xc340d880010176093c076811b217601ac0d240ed81de093a05dc0ed02f20c2412580a5048a1c2c18681b1000217f409e91fd255a0e6c0c28a1102ee02ea09ec0a504960c24181830d036200040d440ed8612092c0528303061a06c40b28bdf12764a3c09e80ed053207fc47341a9823642ec03581fe82f306a40258309048a0c0c00081790c12260c20b81dd10aa240443d9209122505e612581b100960a1c163860902f10a1e025800123b2090a0d4c04b0612092c122870b060606c4177889d064e239c14c825d050e554442988e9035223dc0cd81350f120e6447a4337814a0cae18686aa864f0c241258305014a1c2c0d880010e2a06243008326860b0294122824b0e160c24181830d03620004006800f060a048408d81ff0622105c30093e9064f0e6c4c5431191ce274c4a941ff848a1c2c19d8609034b260c0c193e703fe0694a55839b1422196c1484305848a0294125870b06120c3418280330c120c9c18888e6864f260c067851f295643442484311861a0294122830300160c141848119001e092c38581b1000218046d48f59136e274c20b87e527d20ec41b488cf286d0c16052830306121c2c007824b060a18046d48298860b00d4122800d0c12239cac4898282f31c2c14c8db1050d02ee48b885501762402052c9f902f20134122830903620004052803308262692052c245060605e40268309210a074c052841d0e160c34307804d05c2505c46c8aab2096060c8088f211dde26c46ba4179814a1074125830d036218249569610814b048408d80a5024210741848303061a000418282ef09d623640bc430593f21c2c20e941685ef09143858303036216dc001826d16990ba65c69137102d0b7e0268b2c85b30f7408842c7869e3b347ab4287850e1dda0afc4d502bd0ace0178e64855f202c031811d022e0b7ca5d428ba2be188a143c285078628ca05dc099017509ee4c38a1113221db44c4426d809a535a131c5a1285d097e54a8ce684af14ec3394239809a00041de4237853a4ad211ad28b202e3bd48238235209a0f140c19430846b08d43078110846b08d41ec9016846b08d47db8121195108d617783dd0aaa080e3398962840314d4a2f41f397560a1a0f7c28f1e1907862a9825904b608ac24541df81b2013407e41d58ce628420e7cfed119d05de0bb8884835b44dc43084388353026412288e482f3258c555876500523f941578eee82db07ac2724169809a20d20b0c4b51142196c4a38d4282871884265413f9f823c1c2c88d3481eb0c24177804b01ea391c09f804d28c504fe07a82ef009600040a1813f285a217a09fc143027e03d417f830905de0684987879d0f1e1e84416942d009a012c0b0863b0f260cac9da897702d20b04861897082c350b44934143861224f209fc0f506160c240258a5105de50b453f40f58616126c07a40f7809a05b207ac04b24c903be95691fe8183013441a80c081db2ccc51940e3809a534a060c24b0ae9014e0268cac809f050c150404d800203d4029804d049603040a19481009e0a82060c00101de03d406086e100a60134125804b08550306029804d047a014c10e800101ea038c9228141027a058407680f7009a0304240927500a6092c168804b27ee468c91185230e9604fc090837b0b0224fc1d48178827f3a4c5f48aab12123ecc00282c71e41038e07680f7009a0304240927500a60b44102804b0d9a0da43fa931705420edc749960d03510306029804d01da03bc07a80f7034e087411e80e32b4a030410140e38a3e075418188a515d9013607680f7034e0134071813f039e08ac0d641cf8002014c2728575027e014c071804d01da03dc0d38241035b161495c413f80a603d4000813f035a050ca40804e835b04fc02980e302d700042c9413f8242038c07780f5027e05ac8de851923a215c20b5c00100a6050c08c80ed034e065c10e813d046e08ac1f98611128504fe07183bb0232014c02581a7000204fc0cb8141090614ba09fc0ef01ea012c0b540e3827e038c0258001035a21e412c41ad81c653e4029416b8dc2109209fc05301c6049600084e481c7014c07780f50096069c00080e30102061c9228241024a018c2ca842a824b038c0298001009609042174111886a160a071c1a7009a03d44fd816b0a46038c08881210b0204941e68448824b146c1c58448822303dc0d3804d13f603b4291935f02d6167407a88eb20ae4c2402581111d2644dc092806305061252026c00100a601340a1804b091d03060408a3f0212201a026c16101de014c07a81a7043a0204060804d100e48440848a3e8183014c07b80ef034e058407a821d010203b402580c103e64844004813f0a464d7c10e85a10002096428d851f2612130c8c181ad039e232c4cb41cfaa3a10cc99e41ad85de3d6420d413f81de03d40b081a700a6087406081f320da065c370808112190306000805301ee03bc0d3816101ea08740408259098603b402590690e620da489187f5013a03040ef813f0566429a09fc1df2c1a19cc2bc896d0add049608b80f50d9a0dcc0718047090d03b60d6800101de03d409f80ed06d21b84092805304b218240e782350439073e0b380f7000206b4092825900a61824aa980ed061e03bc07a813f06d21b8408c8121040a012c0d381cf03c20edc54f92c115560b3a0f0c9970353) (ReplayFast.packedGroup 6 0x24e76081951f0e024c7ae8293057a37b40ea4203a5163f04017803d040650c4106d28b1415080e0ca81730419024e6e8803d1d8200947f48539032a3e1c15581c10ea2425c9aa8fc108ae3f5457c80e51f9e12945c481731e6102366f68202807b37440738ec11fce0a4473787510eaa4254878808d01263cc401e8fc108624dfc2768d5a807b4a2c2c790a31a7e3f2c7ed83fd007a1fbc1ca83971fd211dc28988471faa27547f040938a6a039c1328fc12516163c69f8fcb1fb600f43f784de811b39bc3aa90f10eb21ccc3a890970a6a00947e7809300ea162404692dd266644042da83e9033604d42e8815d0e8a4202124c4651fb502fe53f80bf10e108060d1925121f504e63048982817f2784a8540b1a51604e420e8417009606cc05f806b2176183c124875f0c124e641008949048202c46ad826d005e09bcacd82bd1e863622136c18f0586410a124c60f251602fc65d819884034e6427a8139083a4e64100804b036642ec945875f049202fc13689490a6209e49b6888f0112216a13cc60924be00bc13c85430c9902fe20e81b3082e23349a68559017d09b665d82711b862992124c4170272107428f90f500964a2c4a48ddd0a61080620b875f00aa566c30485e902e226fc4d683832a3227220c0c37b06120c0c6d440c980720324388417d98c62052001c0031286065a099c30d0ebd041649789570c3e220a07ec023023e03f2011c0151e7603f4011803302c60134185841a804700040118015086d008e08280fd061a0c2c0ca8023002a3cec0008657079a0f5c1ec95a1292a04f410281950532096450683db1619041612480fd81fa0f5c33940fd802a3cec2b94023804600cc16e802301b20134019830b01f9008e00a92d705960c2c0b78132802b128c185801506fa008c0c083f680470414251830b002a054418380231682148c28e9403144a13aa011c201020a004c251817d0366008c275420189460c2c00a8307061a0bbc2618a3303663d22082c4a3061600541be8307034e059c1fb8a3280470c340008925248e096a009c20100260414413826d0402003c01142018e060054251830706163fe2011d28b0e06128c185801506fa0c1c0b78151070e0e34336913b0826107428d886724a64dda00ac001094600540a8819500461c0c10081792646549cae084e28403008c2518015032a4c8c5a3402382a200543818201004601348c4944a84030f341c3800b04fd008e251830b02a2008c10085272516195c4888b971736212c6724201802a0e141c6841d001600344ed41cd8a72080200ac4a306160544ad08015053207321fbc001031247f41ec80310e290736251807d8616244200ac195000200cc0268121023e0464a2591d1039a03f484283cd0a36005406b842908220fdcaea807d09d110a621585e726ed106e30e86e287ff22c448b43c3a10a44ea1dfc015001a38640f5825a877b0ef40148e4f08ce4072014c44f089a00a21dece51204a116c80c43bb8ffa5782087c459051e043c19d43ad8c1e0b620d7c1af08de3b2a1d4d3f5248e291a1d2c3b707ea03321d1c46108be00a2030c06105810e7e2b3896287174004400821704e9074e842823103a50df601981de86e70f2c2c841af89ee38042338ed0815b02b44dc81af135e50cc28380ac84cf099c6ad4111997604449b3436d823a00bc0908a4f080e10821a7c02f0242000486a8045047231dc12d8a5904720004090802f21aa011463b825b04b2047438a818900d64d049918e191ce20af40f4843b0dfe10ba19dc7d109ee2812171c0af05c50ce67858f0708963c2219bc70922e50c9e30782cc833b06840ce8850847f174411f43118136174484c91ee847f1bbc2fa41e1912e112406d833c818b14f4062851b03c247dc008923a83c314f459140c58d1614f49b294e50d7236c403f848d03c208fc06289a308d9069611f81a485ef0bf42a7407b8aa204e4128807b0d010a1e86d832284e713a479d41f5861619cc81e936914d60b640fa40ef8ce60f740774255980606541be424b809a3172122c6bd0d8217d20ffc03b08f10736026876a832b0914181800103fe07341d6860913f210a4a5e82550e1e065434e9120848b00040ff83ad0ef107fe5e986090aed0736304800113f210ba0d4c0a504a1069699a8185830a51542a9922714b2096a0c2d22704b616e42de866e82f3038c0c2817929e607320c2c17922961ae20bcc6fb0c124c8c307866c82cb09ccaff40e1831205f430b80e1058105868759524827b01345c240a980c6019c05440ef80020c2c1ff80a281db062491440cfa10a1b8c07e80db0745029630480bb009a092c18481b1019e260c44e8121014a09143858303061a0cdc0778d0301da41ac48c82f711ce25147ac89bb137a0d340b040ed8612092c18280bb036204640678983066e03bc18683030e16029409080ed11ce04f4833927501b2242c0b7868f24862e7c2ec93b1130104f67ac896311de196c1e5829b1a8503be184824b01760134067898302420294181830d11ce03bc6d8927528963d645c58dc5078e23ba077c8e712c60b1c9c788fe81db147c28d852314aa419c47390a11f7d033e05d804d049606c408c8309060a091418180cf0e7e148c2d09067064a062437140bb82f20c2412580a5061a0c440bc830904960294122870b0606)) (q (ReplayFast.packedGroup 6 0x1d1c153804b17210b8e17183cd076a14840f042e38a12080a153c0d328260022101c04b036645cc15382e3079a080c3c38695123a0b9a101c1b322e60a9c17183cd07a20f4c0258203095a052c173cd8904bd0b8e38c84b3153d0a9e02581b320a645cc20b8411080610f431f82a70d450b6612f944b03790a9e4ba81dd06b22214111893d1b120dd43ce878f242d09ae17485510ab219d2107c6e70cfa133c3538841107620b41e085eb0cc50696299809c830b004c0714179807604da09ec10108f104de2c580730036017423c87230e4e42443fc820f026e1892054c04d28ae02a409e4129a32209aa077c38b2002114c13a40b3816604a415380ef05a21ed40d286a282530c2c059c0b3072a0acc26340b38df602cc0bc8184816704a49b286870d0a05e438781b305a222b4ad0847b0f6a1a8c4998bd905b202ccaff8d830d764b241e1892c85c31ce428242c9a5de0e32159c3950d350a262f282e2850b04d43a54235846a35ea038c19500e109ee14780dc84370f6c44c42118a6e033203bc63d00ed06ae06c89d8818f084406341a78dda0b220c2c397282d05061cb82e081ef25b496140f583560cf2076c16900a102ee05d83dd00a502ee00982d900a501b605786a280d70edc028c575002701340288e55028224ec0d3870301ee004c30086f908b10146028806b01ea013402580f7098602ec26e406b809a3954025839700a20bfc10e824113560b02028c051009a02ec0d391c512762f7c02980470a5a03fc8f1806d21b60a644ff806b009a387c488406d834e1c1caf783b30a4201b2028c04b084a176407b804d1caa24ec076840f0b3e014499f41738c22129a086c609009e1ed2001c27b1352000c0864135877e0e5a094c609032a0612084c173040d037608484bb01ba065429d41098a5203743048195083e042453492a482130374304841f0b0503761ca81950542037430486a281bb03740ca8e93063a0e544878195072a04d42948517021232ec4ba82b3018504260ca8673072a04d429483bf01ba09fc49481b305ce464c0848049008a04a40178420826b065405183950a2e065433980dd0c1208f410d8e93256216cc33988df019a25d486b8929000e118c7cb40dd872e0a1409a80dd051214840ca81b3075d0a1609a80dd050a0e5c304841f077e1a8c0b28932875f459c89b83ae81bb036406e83c5032a45ec29443c581ba036425d8609032a04a409581b1268d04d61ca8134877f06543af4135872e065409a81ad021208e4094413583660e5a027c04f02690ee644289c9011209221cbc6090ae60e5630484fa871b01d475a4383985a499c292420393ee00241ef40038342080a000c001000502fe00080be86e300041df419d800206720b2c00102c90616000818482f300040bc416d800205b218dc00109ad0436000810c84130004104430580020dc20bbc00102ed0bf6000842685bf00046ee42dd80021a02165c0010fc90a7e000843e852700046f3428d80021142145c00123b10a1e0009388836b00040da427f800242ea13dc00110d109e600091e484db000438a42658002217212dc00110ad09660008858849b00044354249800221d2118c00110d9080e000884e83af000443b41a9800221ba09dc8d912720a2a059c0c51635022e81381c080f74e2c09d83b9078a394a035c4350d1a11f403583d5008e43540ca82ef0aa252348e78583082e0c1403d8b550166259c14c898304f501ee2c1860d01fe1994961812300022cbc14388c10636122c0d4406b87aa0004035855106160b0404582ff0612526c961828d0cca0c6c245807a83ab036c16f41d183ae34d40e885171a8107460eb8d351a760744a25805b08ce350a0e8c1d71a6a0f3469b8cff1a76335c101803d1a860754233829f051e0742101c1d702a234d20ebcd4308c634ea0eac217004a14d40e187530ef634ec2778d42800708ac1f9825905fa0de41bd8e890aae000a0e8c05b06fa345a0bec0a30162038c30489ea82ab421476b81d6822b182434586b681ff029418740f3814a3782028c6092b05013e00080510c1209640ca804e80a3086c25d8195000208f4118823301e6014402290bb049903ce00084bb1ea5014625d8609032a014435d842f01e64b7c38786ff057a369432f9151282207445d540f38a8212ec041c0cd1291014625d819500a2157483591ed01fe0454222865305861224046893901e6020c1f6897e826b065400080fb0976296207dc001032a18243a0825a819308540be94b480eb01d428b8ec280eb01d475e944b0127016c2338ec480eb0f5c1e68eb700ea202401e8ebd251633fc74e8ec480eb01d494583d7079a3adc6c6803d1d7a33fc3de87c925964a5423a8ebb13aa3ae424b80fa80eb3afc75e845f1d8900f603a80931f0e06547f3803d03aa3f0203ac03d1f82080c124403d80ea024c7c38195007901d66e8928b1a7e006c0498f87032a3f9c60c805b02aa3f3c03a85891d8211fc7f482b50fd2285462191eb0ea21d6405b80b5212e032439983e907ce4b7409a85d102f6152a0aac15500b627547ea844f1fb505560aa805a812709947e080930493092402d415582aa136a132d28b01260bbc09541d5a6fe0752049c03d04060bbc04984bb0145024eabb80931f81080e1018ec083ab3b0423f943081273f6c049845d1fc1) (q (ReplayFast.packedGroup 6 0x1a02fc9c5139617544d040578b9201b44ae4049809622140328223127a015c02482ef01ce023ca1987a10f02029c02f82050432085c1dc81770c5e0ae2053c2ef28661e943a385610096221400480e71e76104426191ab26c6469c2e58a350d26192202fc065127a012c442822305de015c0478009072a04bc2b0804928661e84416841123564d8c5398a090d8617342e785f72396017a047c009083a2582032c12100ae0c5c2b08049009622140048395083a0edc181830d06120b3458c841120ca023c0328a71138e283c6e285b10b16162491b823d13bd019618480651222028614d81d0811f081410c831b1d0636c4053406588222564184830d06060bbc1db82651246258c488863b0dde08fc6e28311103a162441691cb29f9015e1328057024200241ef838f00960bbc20e83b7011e028449e806512c1028605a8885010a006c1778303061a0c2416f89611246258c488823d0fa618ec48287cf0faa1e143ba826103fe08a2047c0090822256202fc6290eb900e601c803b2239015e004841d0096048420883df071e22144ac896104ca066c3e6404980120484024805707be012ca60812505bd015e09080090092012c4428395076e015c809808f014250c4044805e811f0e541db804b1a9e0a2ca1840579a1239ec01d8f3d14323b3a024c12100120e541db8317025e023c1c087b30e56012402b8ee908c63bd202bc009076e0e540908057162635c4231823480af00241ca8f1d08c63c8a024c55300120edc0908317072a04bc04783810f56158420e81b30096012430b83690262030c44d87b5051208cc1158303061206044c18057294a266c0bb8853138e26fc01b835f163e02dc2f8809b0e22208c080817a818700241ca841d019e05aa047c009072a04bc090841d076e06cc0258d4f1d9e023c78a85530092185c06180cf164628c2067c303047a20fa061c89b0f6a08cc18481811b8a05da050cf15011f0a2c45f401983661b1c2cf801922e501b60a294d480331c6c2f394db032d00260088195008e012c004806d00320c2417f949b2896403401e8d89011e01fc523408f819a24cc8358188803301b400c8aab129201b400480472896160c46f4019929201b4004804b110a004408c819505de011c07381b30d321bfc8bb893320a60d94a2584c307fa006420484030816233c067861706d220e40068131029a53a434583b30c2642bc31a80a10832283c50889e30336159c377849f011e1ea43338833127a1d1c195815b23363cf481640a185de028449e8223067e1e7a050c32b201a15a49bf82971ee6028468f406d8012004408c81b3061a24cc061813100da065a061c04b110a00441868223127a3cec261830b00120bbc07380b306b2577458a8376813b3cec38280c28013004408c8709066e0024185809d0187522c0e78bbc813b2524008800906160cdca2584c3009622140528223127a06cc20b82ef008e039c05995dd06de1e943a3815d02622a7c06b400980220cdca2580a50e12012c023860f129200649bf80c3001202746c440c380324dfc1d286011b12140c04ec7dd09d1006635580cc8023011c008944b0139004606180471906039c0d9804b025a44dc0d68107110a006400881512592160c3828f3b0356130c06f80ef143a299c126819b277e28bc9b4832481df08442218515052a0d1206fc6572592037450789ff142608447f885ad279e0c5c93f81c30eae1e3406f95dd06c5037e1b582fa802300640258047035a24cc0618c832896037c79d82730ebe004206fcaab11be287452e8a6513fe124c1798fae803306cc023812d10c2030c641804b20a6512c3719353003219cc78d82750286037c46e82ab1221006637f86990032003406e893301de161c1fc81f70ce2160a06fc75f050d030e07c944b008e320c0d9804b10c204b489b81ad206a030c79d833722ee45cc165877d0d8e1b2c088800701be12f42668d2d1f2a0f1c4a440df8e5e037c4d941118bc2044406680df089104462bd81e08187011ca25809d0185035e30780cc8187011c0d980f9206a030c0d691372896320c025850901ae044463b905326a6064406685e11e350646412868b1b120b62088c933008e06cc07c90350096320c274811103f647b40d9804701f240d43af83710d4504461f686bb0609035e02381b301f240d42c180c3990606cc025870504d619cc81e860f126626cc0fa84e8808f06cc017826d024202c408b802f0366012c06b804722e624cc088834f018506260b286a281874354022827f03260624061411182421d7a061c4e9029612c40c8888b0519011e0c4812101621b24365870d0e0a011c061840f06da0114a25894903fa0442061c02f0185011e05889328023002400884170a1206cc430812d226e103c0fb86d30982457428e8671277a020a008c1b320a6105c1ac85090986039c0258885044624f42588405080e0fb430b91230d9a09bc07c857f2bba0dd43d28747234e0d8ca6a8a2e80130a9c208820300120ecc0088519070a142419e401180120ecc290851904060e2428481e08013080c372804b110a088c0d9893d001600440238009206a5514098814b05de039c6c483770f4a1d1c0ae84c3289628aa153c2030e1224cc10186e50096221411181b320a624f41e982e300160044004903502960bbc6c483770f4a) (ReplayFast.packedGroup 6 0x29600589328107002c541407180162a12035c00b152101a60058a9280bf002c351404780161ed2020c00b050100c60058572802b002c0b14005852e0012009c113132d003e090806e8017002c20e8040801700c4009830b12c6003c0058949093212844af895b001229ea009c05f0062029430780130e12105c20e800922e601c40d9860123fa3ce400a80cd10720cec4ff401380261094020c169110a00c405280471279004e300861100be00c405284130026252402081410c1201a435c88d880d3183c034405f806202940058121083a0f64005800f00620f4c177810f07460ffa020c031008203fc035805e8083105c007803100d60c1caee8d890cee47fa007c60f001e02c420b841d1e76002c00a80710105003e007841d12be00c417780a5127a003c9be84c301524c74442400f80620294177800f082e0102007c03100262214007842501d6066401880a5127a003c073800b084a02d401880a5127a004c442800b084a29ec48880a711e216941208ac4816b29ec35f86f3049229945398a77142210042d28a1e801f00c4052893d001e1bcc4b1400f8062029449e860f05de18240588417083a012c004800b110a29ec11183770f421f5c05a8199016e0dfc1c3838501a24f6c007851d0d1211cc22384c314b61d8a05bc41d0016183c20b8071019902d601880a5127a02c40258885016a0d1c4b240b581621074004805a8163257c01880a52b1a24f2053c9590b82099202fc0b32bb900c601881a480230044095403180160f7433980e3110a03cc49e80310482002c20980b100aa029c02f80bf108a540414f820114e9017e07980310482002c1e980e301623a04acd8c31053a09dc02f40a781e600c4120800b08260f4c07180b100aa029c26181151b1202d47408c31140502d607980e300620154058800b07a6104c12080a7110a24f426980be814f24f40538845017d029e740959b186207c402fcd89140500c6079825100be08ac079800b082602c402a80a7072200c2053c1dd00160f7433980e301e602c4740959b186605f43fb405f81e6002c20980e3016201542f48257110a029c740959b02fa04e48b0805e814f081c0184041927a50b44af4031938a24f44298201137d002e00580b1030a0104018802f0c120cf427184eb0dfa549a023c2ef06aa257a005c00b12be029449e8185110a0bbc1aa400b808e061412082df030a0bbc38491730986183c052893d110a088c05384170236048c0208031001614c49a690f5101e0ec429084ab1159029e4428271136a09341a18160808f015417780a5008d025e04b80bc808f24f413289050132542c6ef8963008b02cc4b240418c1e03cc061939903260e1c020959b19762522020d0d50082011c21280a7016a02dc366953301864e64022827f20da01541728e81018f091c01240b5a1aa010402280b48187011c21290d50082029c0228a57014a02d405bcf692a6502d6304821d05b9011e1c3804703262524106853100f6054c44240a78bb20a0a047c8ab05ed01ce354888480e300240d98a7b28b901be14c82ad00e60b6c147807121b6039434a817300dd01ce147816f00e306f429583ba80df1ed460586a280db04d410288a2807f087c0f14027804e35f2012c065075a01b46dd808f00da01940388f99014e3a9449a8025007e0f3c794806f079e02d201fc03f00ca01b40388f991f1e162404780a71d4a24d478084e109e2214c6208751033617a483b909711364ccc10f93390f9900fe047806d00ca00fc0398f28816b01c47cc8f290b163a946dd8025014e24d444d85e9018e0d9c105880d2122450c1998f7e80e701cc048c89b01e60942039c0711f3236ec7528025014e24d4037c21f1042162c039821f03ca424440687670e660244074834d1efd00fe0368ea500ca023c6dd8025014e24d47cb8cb32a7a3c0410f8f7f0a920adc01f8f8d07a60fd47ca815900dd023e03680b51b7602dc04784be816f01b403280b5029e36ec05b8ea5126a029c0388f991b763e5c10e80c31e02152427087510eb21d5484b873321e23dfc752802501923a94012811d022e0abc1898e591f1d03260178b2d03be036c06a811d1e9e3e4418982970c324a6c7c740c3805e01141158979256a08dc157924902a902de7ca81591efd02d60368dbb00da019405a8f951efe01be036806500e23e643528ea5004a029c49a8f9709c24d443ac87570eaa1ccc3cc90f10122143c03785ed05a63c4c1ab40b5816a013444240b59f2e01c47cc80b70f961efc25f8ea5014e02d41db83d31f1a030c1fe821d004a428c7bf8f8f25d20a92061cf970a8e001c25f8393266611d423b8f8f1f2212a488d8f9b0ce60afcae440b7897e3a943ad82a51efd02d600384bf1efe3a9401280711f32029c49a8f97054a08743a887590eaa425484b873321e239647c784ed2146241c7cf8f8d07fa3e442a392f280e3029c7528f97063a36ec794802500e601c425d827b1efe324c3ac8733012236ec1cb8153008e12fa038c27b1b76009464987590e662f4c0388f9510263dfa053c1091d4a3e6410a8f7e811f054c7bf406da51601960328d2500da145c698406d99fa023c0368d2e811f01940a88d2480db33540e885351a6601b41588d290b120322036c0651a4a163c6938e6f0ea61dec29a8d3309de001a032cd3308c6)))) (q (q (ReplayFast.packedGroup 6 0x21c16a80390279040607786f50ba60d840eb829f04b618ec09187eb221a0d741e0822504b219f40ee93450351035e077895f0dea24142e980c103620d84181810105a242cc87689630d9239c40e2911924e2035c0cf811703ae0a7c12c823108aa19fc31c839c822f03bc2e988370ee61fcc93b835312dd035e07785d301ad0406181811681af0cb4443883723be0d4a02bc04b12be489c181804b0166035c4b18701120a03bc2e980c1072e0d8402b832d04b6067c31d810102461fac1e086790d65040626184c90201048e89580ee80af31dc488922706060bbc05989630182015a039c073225d015e0778dcd1246127431781292399012e38691730822130c025888502660034992896312ca099402b875e810713f41cb82f501064df208ec6831221046ea238910822f0274867829d0122030418a411385a2044c02f40f580be011c19780f4822b456c311411387ba028c11e804480c3023c1cd8db121820184488411181fa039a087c03d03a2030c04b824c82170024018410783a20f2c01e40e792c603ec08380e7001a0edc35593251556127c822410781f6012c44280fb020e24f41a3800d12c9041e07383b70d5600f2080c279050903ee1db8030818b031446b40f5808e2e7402f40cd9646017a015c0cd0056039c32b86ab00da0a42015c0f5020200aa07ac0f501f601b4102810703f209c46e94107819a195c02592aa81f7010c18480fa82070c244884101801a00c207dc2a1008503d6036824e81cf195c08840d1857a3a4c48840cd80620814023813312c502ae055820504560242047c09d06f60de41cd808f122102ae10280fb130502961168090813b0ab41618910813749dc3f6910b0fd61e3c26a8743194646942358910812f1df42618133001a025c208896312ca015e07783031222248c4ac809b0ba21cf40ba88f10606244407789230c760d7c316834d05de08f44988905013a083c4ae856b00ad0276377835110364aca04bc94900aa00241cc832b0efa06e43868133122204444b1862f11be0b3c068843d2075020e26186b880ff08141688046807f02cc4578167066900a60038064804b087c048400da2ee4d24014800d09b2221409082ef012e039c261803f060e433c49e8223004a01fc3d28d890e8e4fe48d38a36807f02cc0069177001200a404b803f09b21bfc9a480a5013a31dc07880f90106362402f80470156097c0928b23079a22f2052c319061e36c404193230d6644f434382090369027604b807e8053027404b800d22ee1d7c37f84d901064d24014409d812e003437f93492516177403f86b3035a46b418c4097812e003201fc00d007e025e1ca8008807f45dc00684d90dfe00fc041d16f0d0a1aca03dcaa100762c7201fd177001a08144c1850b0dfe4d2403f86b3071601e4131928b11e60da40d691ac8053097c03f8d88801b45dc014928b007e0654006850b0dfe0b0403f934105fe47f421d4029801a45dc26c8028807f0b0c0064029a56e1162013c2d10d5500368bb850b004e4a2c95684d923fa1cbc89d80dd0dfe4c8c3599341073600341db817f079a0ef406e81510776073494583bb199e07043ac87290e2e055c0148d7308b633c2006d1770a1602941c283870a32003440b95ac804f45dc06e850b0dfe009c1d686b3255a03d2013c6ff01ba434406e9323004e460493883a70149009e06e86ff01ea1aca005c03d0016016a012d30f2866020a003c055018e001c1478055004a0e541db806308d2045c08e94bb055e05c451f8027241a024473f8eb1007e3a9a003c055018e00bc012800708960edc0ef81d51d5236f47a888f91f01010e10280468057299c2d78108803307b42ef401194ce004402180a502360c2c18681b300461c14a4e804b075a00ac13380df01e61aec00c8ad4805709fc015830d1e761c14a4e804b081241ac4be840b0c26295c259810f0299010e008830b061a06540d980231e7652740258a67008600240528127020e037c03d92c904364dfa03dc5e5019a1aeca528649020212ba021c10b013a29ea008c011012e012c0158b2d0e0a06cc17c826b012e008c533804319763b1c03d82a91235025e04b81b30206010c3394103825603e481a409784fe004201cc039012d01de10f805e80e705e41144045808a038c03b8073110101de03b86a9127901de03b894100e701dc071807312bd01de208895902261a6479d80e309d21294a4e80ef0dd2174449e835b0246236c08a85ad0b52099444289111246256c04d9471240a476c17881030f4a021403b879b2449048e3828643022606cc27f812d02464a92096d5410ce5048e32286d903660b14071893d01de174434c8f3b09d2130ca4e87050a3604b409180e72996063c17583f1281904b627981e71271048e07786e90d32045406a8265110a248ca2481a702620e0c498411581de4504901832c822706cc3238a8c82230e7c07740eb840a024204ac88501d627fa005c00b0129043e00581888003002c00041098016298a07ec00b01f9008e00580228203002c1b840ff80160672079c00b02c903be0058960813f002c04f40e980160bf2072c00b0dbd037e005892481b7002c37540d780160eaa06ac00b05d9032600583008187002c44640bf80160a4a05bc00b031902d60058b188163002c9a340a9801629f2053c00b11c1) (ReplayFast.packedGroup 6 0x4dfc1e483cb052e3d8a021c06b13d901060ca89110032093c02085910f45010600c8f0b052e3bf2016c029020e073445f401f876e042a002c0190562001200cc01f0032010400f801906fa00640a88195039a00b400f8911005214ac0e8803d1bf6016c12182b5042e0b4407388bf12aa3c448888fcc80830df404e402d803e00640a8802d032a017c0238b2306fa065448880290a56016c121895303a200f46fd82b5020e085c2c88f10805b006404e837d003f006400f80470612011c3af854d010d007e00f8309003e08f404d401f80be007c0ca82bb043a07a417f80ed25c200b40068939037900b602f801f032a08740f482ff25c203b418582bb005a4c8c89e8963132e020c0de402da5c20aec12e81bd1ade02b200fc05f00320544014805d0066036400f804f0366087404081872375007e02e8019006624f402f820502a209740148397043a2c8c0e681e903d643f407e80e7009a00dc4b1808d09be07444cf8064803300a400c801f005a081402180a305a206c418180b519f500b600f89110032029401480b1016a0884016822b0082027489b804d03de46ec0519247268a48fc2748268805b007c00c80b1016a1aac488802d011200748328303010902c600f80a5003202c4183816f01660b4405d95dd04bd02c61688047122200a40229369226e03dc93d81ee803f029400f819505760c2417f804704764b8422c401f80320294014801f014644dc05886ab016a0e5411d81f2816308f4022936901ee49ec0f9401f80320b0c026825d005209dc05190cf035a24f400f808d018a24e446c8114811b0e5c9b78e71132e4c8c056401f927a02cc022801f0c46126c082401f81660b44a4e80ac803302940148019040a01b402180a306f20dec18483030afe08bc4c140198032007c023808d12220654181816f0236013493a889d1b622a3c12f401f814a08f40468019032a3cf4014805301620c3c0b78657016657740e8803d26fe007c45f84df245a00dc2a281d9067102c6046801905ae0c1c073896312220654052862f29c202c480084311001023600c808d0612011a046c0a500320aec17f8459256e302c97040198052028c052823d003200a404680e3226e0ca492395dc810724f4490893901065142056c13b1279006605280290586006407180f9226e19cc073823d127a04344b1808d0a860ea41ef906b015a4b8449082f51e3502b60f4827c80330294014827701c606b41cb85430ce6039c11e8029011a4fd41ef8b23003102a64e980ac814b02e4052805f06f60de40548911032a00a405e80bf009a433c2bf805711064d041a68956817f02a4014825f219e05ba05ec303023502e605280df01cd02c6014900b202a35441b98f16815f00a409f40a9814a0c2402f40a580be026e0488039054100b6488809b005a0374097811d005206fc3ac80a505460ac40328f0526f222fa052c72903a2118c1e38a971e21026e7898dcb1f8902662188fea80bb00a4095402f816a044c05b4019abe20064607402980ba0f640148121005e2444044c52b1bd100a602e802f1222015401482a305564a2c1ca83b700aa375411a84311f89017602e808900ba02641d686728133011c01d808b861a039a02ed28b005e08e4102805d01ce50c4017818b1221017602e802f12220c34037405d805e24447028055018d00be01783d9013100be045804d013600bc1478099076e018c02e80b1072a440c63b86cd029213a43be88d901aa0f84807409b81160abc04cc3ad063e01c2045c2c30616022c039806300ce0c2449e89630de60bfc177805507a6023c05786bb14ae05248288e8e811f12dc132408b85860c2c03840898056039c4774087805603ec4774085824a011a03fc05f1646011a03cc36f26ba03fa038c0e71291012e11e8904807700ac4774015802a010c0158089009601fc0428397033601c403c926f13060a440ee803b13ea241201dc21301561e9c01d8205043e072c06a90771ba636643a88349011501e6055820502a20b441e880eb015e179435d81bb01460c9c05a83f906f20dec0a58a17218253540cb9067006a108a038c02b0156081403883d101d101c603f8089015608141cb87a71306084c148807907f6453405f831701d600ac1db806b843e01ea025c0850096057c038404b810a08141cb806b0152012a03fc95f00aa0214044819b017241bc3f8807f01b6053c46c4085808608141cb87011b6202149a086b3010e260c03c82630d99021e102808f014a260a042c397040a028c030c98306f21c043599341264636c4102807904c60da4030407380ae017a02ec25100af00e4048404b8112487a01cc0c1040a012c1db890501de015c4af86f501ae00e4196889110fa068c168896300ba21fc46c82e080bb18ec0d185d301321bd41b0867f06ba0fbc1f283eb07c61cdc3b885650ac61e5c2c68073017900e6025805701ae257c48282d112c609940608039033e03bc2e98205076e026404284d524ee026c9968aaf2a8e1fac2d4808700760174886872326f6089a042c0ef0132067c37a85d3076e0d84495863b0392071c04287eb0fe244343c783c120de207c11382450b1a02f49598565026d021607788d9239900e60cf80ef0ba60edc0808099106e1dbc3b9910d0f0a1fcc39d8819253a49dc2c680bd2a96198432c892b010a)) (q (ReplayFast.packedGroup 6 0x120412d4003801e1d7c007800b002a006c00c8013002e195c0018011000e018c913805500a6224200bc01712c500760038010803703bc005806d0012004a00cc01700e1004e0078103001e1d7c005802b00220f74007802b002200d40038017072e258c00c8661002600a200cc3970026006a00bc2d1001d000e00180248027000c06a40118006028a007c003008d002e00188f0801316bc002c34b0015000e00280030215001604e81950002000c013803b001e065400080030d560c1c01380bb007602dc0a880b30ada001401f80a11b8a0f1c1298a670c62004a001c00307ba004400180090ebe030491381b1220a00bc0a884eb03c1004600183dd001200b4095800900060344089815109760edc102893d2b3200bc03b8021004600c401b8341144e005c852858b003d002600183dd00120b44019801100060c9c25d821d003a0284001815109760024025821d003a010c6e28379076e030408c80cf110a01446d894d50072012402e83d10032367c02c403989ce16fa019c0110012000c14c80b506f20c0c02040118206002600183dd0072013401e800300660acc03b84bb00ae004c0048463002100f603e80338976000c01c802d00fe054410e801d1b8a3d6402793231fea118c009402d80ee00e40228003006600b401e805b07a22b1a022c4bb00fd00e6001800582a20012001c0030072012c001c0030976000402240038976000a01cc21f00710176147809680930a3c0244005800a06ba02dc16d1209015e482828f0435015614784d080a716ac4824051843e1032027c28f064501061478cfa807f0a3c832403d9222440c482403b89f2244201bc28f26bd00d663b8910806703c44884031800a3a92016c0f9122100a60028ef0804700147514021800a3ac200fc0051cfd006e0028ee8803300146cc401783d22412009c0051d8900460028ebc801700147614009800a0e32001c0050002032c4b1400180120c0c002800302420004147829902de0eea004c003024201bc00040038012022c00140098026000c004802b018223c2004c009002600c2004c00300260004006895702660a3c087834d1105000e02980050016000c08885688007002c0098001051e0bbc004801f00160bbc009810900020024001801b051e017c187802123fe1c1ca70807f165d002e009800105de005c005801101ce24f4002828f0592051ca16803e802300340738011127a0d049bf400b8026000414782ef004624f400580b30031002e023913b0015007e059893d0033281c00f400b851e017c00c92470abe002a011c00100260a3c0068a0700b6004c000828f0129005e002828f05de01d400b802301ce02cc01f893d036e50b2011c00500ea094c14781db0abe44ec923805e804300140648ee6803f001403c87a10f02299c74588450c625074468401b805602a200cc93d140e299c01e89510d52030a00bc00d0366281c01180e6802700140098017024206ba00bc3d9002705a4009830d0026005c0398001051e08f400c8db106610066000828f058d004e02f821f00260edc00c82ef0002004c7fa800d003624f414784c32682211445d868b01e9006e00d8013076e00040398379051e087c11e8019058e0954198401b80be087c00983b70002006435c8ff4803300141c681d10042007a00bc0051142258a009c001051e004c03f801707be433c835401786f20c0c0e988f2802701fc000800506f20a3c89d81270606034c403882f239208f41158321066201d2000c00512220bbc18480010616048407380131d7a005c028957d001a291a00bc00507b206ba009c9110612000418580e700be24f40778121008e01541778013019a014412681a124ae1e9439d90fb129603cc9fa80050125004e48883090002017c023816d00ce018c00b821d045a038452b4001808e244400980051a0a3b9c10e8d930002006c73c80190616039a00cc06b00bd004e4888019002600a418592aa8053004c006804d000a0c2c0738963148e2282009c02d043a017c00081eb045a00a4a5d80b3002500b6006821d00be00a600281e9061601344b1893911410066023891108e2244402f830b12c6039c17f8ccf043e087459181e903d6006400f8083093a514200fc005007a074403d8e768033001400681b31272551403a8034800b00140ca8018800b001400cc01901a10016014805d003e001448880f901e20c2c18484f900be011c066816d220603945634005803e00140a88029003237140508f591b660f1c2318098803f017408c811f01de0bbc014802d1e7a007c01d82050066244407c80f106160c2410e80cd12c624f402f8949147e08b456386ef297600dc1d084df011d00ee014805d005a144400f8091008e00ec10f830307be41ac02788f080670174016804d006608f402b810a806708741478029127a017c59181e9008210540e8402d80ba00a4019810b00e600b448880f10612440c02380cd02da0f34563402d80ba013400c8005005a0b7c6d9402d80ba00140858073003200a4102823d014203347ac802d1151017602e891100320b0202ec0190a7d013e109829100f623f2021c21f2b2d01060ca89110032010401e82971b6a3d947b98f79078e10c2020c0290a220654488804f0082010c47e40419222013c02085910f06244400c80af052e3bea027c0190052) (q (ReplayFast.packedGroup 2 0x2c03682d10026000c000800d00d2027c0024001801e000c00582d1002a00040534003801e002c03682d100260024001800d150d000e00780130016000c036800905a20054000806111c5000600780030606002c036800105a202d4009804d04964bfc14c40038032005c00e800f0016000c055801305e6) (ReplayFast.packedGroup 0 0x4ca0004005806d002618bc0c14001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33529 : (runProg 6 (evenMask 217) (s33529,get4 s33529 0) p33529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h70 h76 h82 h84 h88 h94 h102 h104 h106 h108 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s33529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7757,(R u1 Z4 1)⟩,⟨(R Z1074 u81 81),Z5545,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2002 u40 40),(R Z6491 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7043 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5062 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5813 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2231,Z6622,Z2231,Z2231⟩,⟨(R u63 Z3137 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5208 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1424,(R Z6091 u70 70),Z1424,Z1424⟩,⟨(R Z2476 u40 40),(R Z6754 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3294 127),Z7333,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5316,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z6230 u82 82) u122 122),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R Z2697 u84 84),(R Z6891 u70 70),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3566,(R Z7637 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7788 u108 108),(R u1 Z39 1)⟩,⟨Z1141,Z5641,Z1141,Z1141⟩,⟨(R u104 Z2075 104),(R Z6528 u94 94),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),Z7104,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z5085,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,(R Z5964 u82 82),Z1298,Z1298⟩,⟨Z2259,(R Z6675 u108 108),Z2259,Z2259⟩,⟨Z3195,(R (R Z7226 u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5237 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1494 u94 94),Z6131,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),Z6816,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z7394 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5354 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,Z6286,Z1798,Z1798⟩,⟨(R u113 Z2744 113),(R Z6930 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7662 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R Z7845 u108 108) u122 122),(R u65 Z115 65)⟩,⟨(R u88 Z1212 88),(R (R Z5708 u38 38) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6556,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z7127 u94 94) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5137,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z6012 u108 108),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2347,Z6704,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5264 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,Z6164,Z1513,Z1513⟩,⟨(R u113 Z2573 113),(R Z6837 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩,⟨⟨(R (R Z888 u17 17) u20 20),(R (R Z5384 u38 38) u102 102),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1827,Z6336,Z1827,Z1827⟩,⟨Z2801,(R Z6978 u70 70),Z2801,Z2801⟩,⟨Z3661,(R Z7694 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4782 u20 20) u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1238,(R (R Z5757 u38 38) u102 102),Z1238,Z1238⟩,⟨(R u42 Z2149 42),Z6588,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3091,Z7159,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),Z5190,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z6040 u70 70),Z1377,Z1377⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6728 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6860,Z2647,Z2647⟩,⟨Z3506,Z7588,Z3506,Z3506⟩⟩,⟨⟨Z1038,Z5484,Z1038,Z1038⟩,⟨Z1871,Z6438,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R (R Z7004 u70 70) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3727,(R Z7727 u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3799,(R Z7761 u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,(R (R Z5551 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u104 Z2009 104),(R Z6498 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7049 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z261,(R (R Z5068 u20 20) u84 84),Z261,Z261⟩,⟨(R Z1285 u81 81),Z5824,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2238 u108 108),(R Z6654 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7197 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5222 u20 20) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1432 76),(R (R Z6098 u70 70) u122 122),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u104 Z2494 104),(R Z6762 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3298 127),(R Z7347 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5330,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6242,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R Z7641 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7795 u122 122),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z5660,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6535,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2969,Z7112,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z341 79),Z5104,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1302,(R Z5986 u94 94),Z1302,Z1302⟩,⟨Z2326,(R Z6682 u108 108),Z2326,Z2326⟩,⟨Z3201,(R Z7232 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5245 u20 20) u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1501,Z6139,Z1501,Z1501⟩,⟨(R u49 Z2542 49),Z6821,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7424,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),Z5362,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,(R Z6292 u122 122),Z1809,Z1809⟩,⟨Z2755,(R Z6937 u70 70),Z2755,Z2755⟩,⟨Z3620,(R Z7678 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7849,(R u65 Z126 65)⟩,⟨(R u88 Z1222 88),Z5715,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u42 Z2137 42),Z6562,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3051 127),Z7133,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),Z5145,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z6019,Z1345,Z1345⟩,⟨Z2352,(R Z6710 u122 122),Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z7251 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z6174 u82 82),Z1517,Z1517⟩,⟨(R u49 Z2598 49),Z6842,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7481 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z935,(R (R Z5388 u38 38) u102 102),Z935,Z935⟩,⟨Z1834,Z6344,Z1834,Z1834⟩,⟨(R Z2805 u102 102),(R (R Z6982 u70 70) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3668,(R Z7701 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4855,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1248,Z5784,Z1248,Z1248⟩,⟨(R u42 Z2153 42),Z6595,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3106,(R Z7164 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z5195 u20 20) u84 84),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1390,(R (R Z6058 u70 70) u94 94),Z1390,Z1390⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6737 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5299 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2668,Z6872,Z2668,Z2668⟩,⟨Z3525,(R Z7600 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z1051,Z5522,Z1051,Z1051⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6448 u122 122),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2859,(R (R Z7026 u70 70) u122 122),Z2859,Z2859⟩,⟨Z3756,(R (R Z7731 u94 94) u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R Z7765 u122 122),(R u65 Z24 65)⟩,⟨Z1086,(R (R Z5557 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u104 Z2061 104),(R (R Z6514 u94 94) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7057 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z5072 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1289,Z5870,Z1289,Z1289⟩,⟨(R u42 Z2244 42),Z6663,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3164 127),(R (R Z7201 u82 82) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z6103 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6784,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7352 u94 94) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z5336,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,Z6256,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7833 u108 108),(R u65 Z65 65)⟩,⟨(R u88 Z1161 88),Z5668,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨(R u42 Z2984 42),(R Z7118 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z349,Z5112,Z349,Z349⟩,⟨Z1306,Z5994,Z1306,Z1306⟩,⟨Z2330,(R (R Z6687 u108 108) u122 122),Z2330,Z2330⟩,⟨(R Z3224 u122 122),(R Z7236 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z618,(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),Z618,Z618⟩,⟨Z1505,(R Z6151 u108 108),Z1505,Z1505⟩,⟨(R u49 Z2546 49),Z6827,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z7441 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5371,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u97 97),Z6310,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2776 u38 38),(R Z6944 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7683,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5723 u38 38) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u42 Z2141 42),(R Z6567 u122 122),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),(R Z7140 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z5153,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,(R Z6026 u122 122),Z1356,Z1356⟩,⟨(R u42 Z2360 42),(R (R Z6714 u70 70) u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3253 127),(R (R Z7256 u82 82) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z685,(R (R Z5273 u20 20) u84 84),Z685,Z685⟩,⟨Z1521,(R Z6186 u82 82),Z1521,Z1521⟩,⟨(R u113 Z2623 113),(R Z6847 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,Z7572,Z3488,Z3488⟩⟩,⟨⟨Z961,Z5406,Z961,Z961⟩,⟨(R u104 Z1850 104),(R Z6408 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2814 63),(R (R Z6989 u70 70) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R (R Z7711 u94 94) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4872 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1257 u17 17),(R (R Z5793 u38 38) u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u42 Z2157 42),Z6608,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7169 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1395,(R Z6067 u70 70),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6743 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7290 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5303 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R (R Z6216 u82 82) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2679,(R Z6876 u108 108),Z2679,Z2679⟩,⟨Z3540,(R Z7623 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z1058,Z5531,Z1058,Z1058⟩,⟨Z1917,Z6462,Z1917,Z1917⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7030 u70 70) u108 108) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3761,Z7739,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,(R Z7782 u108 108),Z35⟩,⟨Z1096,(R (R Z5589 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u104 Z2065 104),(R Z6521 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),(R Z7096 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z5077,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,(R Z5955 u70 70),Z1294,Z1294⟩,⟨Z2250,(R Z6670 u122 122),Z2250,Z2250⟩,⟨Z3177,(R Z7218 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5232 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,Z6112,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6808,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R Z7388 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z758,Z5341,Z758,Z758⟩,⟨(R Z1789 u33 33),(R Z6274 u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2733 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,Z7650,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7839 u122 122),(R u1 Z90 1)⟩,⟨Z1171,(R (R Z5678 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2122,(R Z6550 u108 108),Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R (R Z7123 u94 94) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5129 u38 38) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1314,Z6007,Z1314,Z1314⟩,⟨Z2341,(R Z6699 u122 122),Z2341,Z2341⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z7240 u82 82) u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5257 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,Z6159,Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R Z6833 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7448 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z794 79),Z5378,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1820,Z6316,Z1820,Z1820⟩,⟨Z2788,(R (R Z6971 u70 70) u94 94),Z2788,Z2788⟩,⟨Z3645,(R Z7688 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4772 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5749,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2145 42),Z6580,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3079,(R Z7147 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5161 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z6032 u70 70),Z1370,Z1370⟩,⟨Z2377,(R Z6721 u70 70),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R (R Z7264 u82 82) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),Z691,Z691⟩,⟨Z1553,(R Z6195 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6853,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7583 u94 94) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5421,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z1857 104),Z6414,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2840 127),(R Z6995 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3713,(R (R Z7723 u94 94) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5057 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,(R (R Z5807 u38 38) u102 102),Z1264,Z1264⟩,⟨Z2212,Z6616,Z2212,Z2212⟩,⟨Z3124,(R (R Z7183 u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z5204 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z6082 u70 70) u108 108),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7321 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5310 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1649 88),(R Z6224 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2690,(R Z6882 u122 122),Z2690,Z2690⟩,⟨Z3557,Z7630,Z3557,Z3557⟩⟩,⟨⟨Z1065,Z5538,Z1065,Z1065⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6476 u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2886,(R (R Z7036 u70 70) u122 122),Z2886,Z2886⟩,⟨Z3765,(R Z7747 u122 122),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z7758 u122 122),(R u1 Z5 1)⟩,⟨(R Z1075 u81 81),Z5546,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2004 104),(R Z6494 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),(R Z7044 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z5063 u20 20) u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1280,(R (R Z5814 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7192 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5212 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R Z6092 u70 70),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2477,(R Z6755 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3295 127),(R Z7338 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5327,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1754,(R (R Z6231 u82 82) u122 122),Z1754,Z1754⟩,⟨(R Z2698 u84 84),(R (R Z6896 u70 70) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3572,(R (R Z7638 u94 94) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7789 u108 108),(R u1 Z40 1)⟩,⟨Z1142,Z5653,Z1142,Z1142⟩,⟨(R u104 Z2076 104),(R (R Z6531 u94 94) u122 122),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),(R Z7106 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z5086,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1299,Z5970,Z1299,Z1299⟩,⟨(R Z2267 u12 12),(R Z6676 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3196,(R (R Z7227 u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1495 u94 94),Z6132,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6817 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R Z7397 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),Z5359,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,Z6288,Z1799,Z1799⟩,⟨(R u113 Z2745 113),(R Z6934 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7673 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7846 u108 108),(R u65 Z116 65)⟩,⟨(R u88 Z1216 88),Z5711,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6558,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3045 127),Z7128,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5138,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z6015,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2348,(R Z6706 u122 122),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5265 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z6166 u122 122),Z1514,Z1514⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z6838 u94 94) u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3452,Z7459,Z3452,Z3452⟩⟩,⟨⟨(R Z889 u17 17),(R (R Z5385 u38 38) u102 102),(R Z889 u17 17),(R Z889 u17 17)⟩,⟨Z1828,Z6338,Z1828,Z1828⟩,⟨(R Z2802 u102 102),(R Z6979 u70 70),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3663,(R Z7695 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4790 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1239,(R (R Z5758 u38 38) u102 102),Z1239,Z1239⟩,⟨(R u42 Z2150 42),Z6590,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3093,Z7160,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),Z5192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z6042 u70 70),Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6729 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3263 127),(R (R Z7282 u82 82) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,(R Z6869 u108 108),Z2652,Z2652⟩,⟨Z3517,(R Z7592 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z1044 u17 17),(R (R Z5512 u38 38) u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1887,Z6442,Z1887,Z1887⟩,⟨(R u127 Z2850 127),(R Z7006 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,(R Z7728 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7762 u108 108) u122 122),(R u65 Z19 65)⟩,⟨Z1083,(R (R Z5554 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u104 Z2010 104),(R Z6500 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2902 104),(R Z7050 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z268,(R (R Z5069 u20 20) u84 84),Z268,Z268⟩,⟨(R Z1286 u81 81),Z5833,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2240 u108 108),(R Z6655 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7198 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5223 u20 20) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1436 76),(R (R Z6099 u70 70) u122 122),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2495 104),(R (R Z6763 u82 82) u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3299 127),(R (R Z7348 u94 94) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5331 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6244,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2707 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R Z7642 u94 94) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7808 u108 108),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),Z5661,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6536,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u42 Z2977 42),(R Z7113 u108 108),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z343 79),Z5105,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,Z5990,Z1303,Z1303⟩,⟨Z2327,(R Z6683 u108 108),Z2327,Z2327⟩,⟨Z3203,(R (R Z7233 u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5246 u20 20) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1502,Z6147,Z1502,Z1502⟩,⟨(R u49 Z2543 49),(R Z6824 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7429 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),Z5363,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1811,Z6298,Z1811,Z1811⟩,⟨Z2757,(R (R Z6941 u70 70) u108 108),Z2757,Z2757⟩,⟨Z3632,(R Z7679 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7850 u122 122),(R u65 Z127 65)⟩,⟨(R u88 Z1223 88),Z5716,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u42 Z2138 42),Z6563,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),Z7134,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5146,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,Z6022,Z1349,Z1349⟩,⟨(R u42 Z2354 42),(R Z6711 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3250 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5269 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z6176 u82 82),Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R Z6843 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7486,Z3460,Z3460⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5389 u38 38) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1838,(R Z6347 u122 122),Z1838,Z1838⟩,⟨Z2806,(R (R Z6986 u70 70) u94 94),Z2806,Z2806⟩,⟨Z3670,(R Z7702 u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4859 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1251,Z5788,Z1251,Z1251⟩,⟨(R u42 Z2154 42),Z6596,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3115,(R Z7165 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5196 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1392,(R (R Z6060 u70 70) u94 94),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u106 106),Z6738,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R (R Z7286 u82 82) u108 108) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5300 u20 20) u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1606,(R Z6212 u82 82),Z1606,Z1606⟩,⟨(R Z2670 u20 20),(R Z6873 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3536,Z7602,Z3536,Z3536⟩⟩,⟨⟨Z1052,(R (R Z5523 u38 38) u102 102),Z1052,Z1052⟩,⟨(R Z1897 u33 33),(R Z6450 u94 94),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2860,(R (R Z7027 u70 70) u108 108),Z2860,Z2860⟩,⟨Z3758,(R (R Z7732 u94 94) u122 122),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,Z7766,(R u65 Z25 65)⟩,⟨Z1093,(R (R Z5558 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u104 Z2062 104),(R (R Z6515 u94 94) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2912,(R Z7067 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R Z273 u38 38),Z5074,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1290,Z5872,Z1290,Z1290⟩,⟨(R u42 Z2245 42),Z6664,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3165 127),(R Z7215 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5227 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z6104 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6790,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z5337,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u33 33),Z6260,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2727 113),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7647 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7834 u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z5671,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2084 42),Z6546,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2987,(R Z7119 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z353,Z5114,Z353,Z353⟩,⟨Z1307,Z5995,Z1307,Z1307⟩,⟨Z2331,(R (R Z6688 u108 108) u122 122),Z2331,Z2331⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7237 u82 82) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5254 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R Z6152 u108 108),Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z6828 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7442 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5372,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u97 97),Z6311,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2777 u38 38),(R (R Z6960 u70 70) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3641,(R Z7684 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4768 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5724 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u42 Z2142 42),(R Z6568 u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),Z7142,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5155,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z6027 u122 122),Z1364,Z1364⟩,⟨(R u42 Z2361 42),(R Z6716 u70 70),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3254 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z5274 u20 20) u84 84),Z688,Z688⟩,⟨Z1522,(R (R Z6190 u82 82) u94 94),Z1522,Z1522⟩,⟨(R u113 Z2624 113),Z6848,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7573 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5413,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z1851 104),Z6410,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2815 63),(R (R Z6990 u70 70) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R (R Z7718 u94 94) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4873 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u17 17),(R (R Z5794 u38 38) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u42 Z2158 42),(R Z6610 u108 108),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7171 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z491,(R (R Z5200 u20 20) u84 84),Z491,Z491⟩,⟨Z1398,(R Z6068 u70 70),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6744,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7291 u82 82) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5307 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,(R Z6219 u82 82),Z1629,Z1629⟩,⟨Z2681,(R (R Z6877 u108 108) u122 122),Z2681,Z2681⟩,⟨Z3542,(R Z7624 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z1059,Z5532,Z1059,Z1059⟩,⟨(R (R Z1918 u97 97) u102 102),Z6470,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7031 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3762,(R Z7740 u122 122),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3827,Z7784,(R u1 Z36 1)⟩,⟨(R u88 Z1106 88),Z5598,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2066 104),(R Z6522 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),Z7097,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z5078,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,Z5959,Z1295,Z1295⟩,⟨(R u42 Z2253 42),(R Z6671 u122 122),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3186,(R (R Z7222 u82 82) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5234 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1491,Z6120,Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6809,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7389 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5343 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1791 u33 33),(R Z6276 u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2738 113),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7651 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7841 u122 122),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z5679 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2125,(R Z6551 u108 108),Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z7124 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5134,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨Z2343,(R Z6700 u122 122),Z2343,Z2343⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7242 u82 82) u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5258 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6160,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,Z7450,Z3397,Z3397⟩⟩,⟨⟨(R (R Z885 u17 17) u20 20),Z5380,(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨Z1821,Z6318,Z1821,Z1821⟩,⟨Z2794,(R Z6972 u70 70),Z2794,Z2794⟩,⟨Z3647,(R Z7691 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4773 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5752,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u42 Z2146 42),(R Z6583 u108 108),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3085,Z7150,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5163 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z6034 u70 70) u82 82),Z1371,Z1371⟩,⟨Z2378,(R Z6722 u70 70),Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z7266 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6854,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7584 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z969 u81 81),Z5430,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨(R u127 Z2841 127),(R (R Z6996 u70 70) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R (R Z7724 u94 94) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5059 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,(R (R Z5810 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2214,Z6618,Z2214,Z2214⟩,⟨(R u63 Z3125 63),(R Z7186 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z502,(R (R Z5205 u20 20) u84 84),Z502,Z502⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z6083 u70 70) u108 108),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7322,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5312 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1650 88),(R Z6226 u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2694,(R Z6883 u122 122),Z2694,Z2694⟩,⟨Z3559,(R Z7631 u122 122),Z3559,Z3559⟩⟩,⟨⟨(R Z1070 u81 81),Z5539,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1923 u97 97),Z6482,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u104 Z2888 104),(R Z7040 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3767,(R Z7754 u108 108),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7759 u108 108),(R u1 Z8 1)⟩,⟨Z1076,Z5547,Z1076,Z1076⟩,⟨(R u104 Z2006 104),(R Z6495 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),(R Z7047 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),Z249,Z249⟩,⟨(R Z1282 u81 81),(R (R Z5815 u38 38) u102 102),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2236 u108 108),(R Z6627 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7193 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1427,(R Z6094 u70 70),Z1427,Z1427⟩,⟨(R Z2478 u40 40),(R (R Z6759 u82 82) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),(R Z7342 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5328,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R Z6232 u82 82) u122 122),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R Z2699 u84 84),(R (R Z6900 u70 70) u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3575,(R Z7639 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R (R Z7790 u108 108) u122 122),(R u1 Z41 1)⟩,⟨(R Z1151 u24 24),(R (R Z5654 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6532 u94 94) u122 122),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2961 u122 122),(R Z7107 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z5087,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,Z5978,Z1300,Z1300⟩,⟨Z2295,(R Z6678 u108 108),Z2295,Z2295⟩,⟨Z3197,(R Z7228 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5241 u20 20) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1496 u94 94),Z6135,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6819,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3352,(R Z7422 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),Z5360,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1800,(R Z6290 u122 122),Z1800,Z1800⟩,⟨Z2750,(R (R Z6935 u70 70) u94 94),Z2750,Z2750⟩,⟨Z3618,Z7674,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R (R Z7847 u108 108) u122 122),(R u65 Z117 65)⟩,⟨(R u88 Z1217 88),Z5712,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6559,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3049 127),Z7131,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5139 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,Z6016,Z1341,Z1341⟩,⟨(R u42 Z2349 42),(R Z6707 u122 122),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3247 63),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5266 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z6168 u122 122),Z1515,Z1515⟩,⟨Z2594,Z6839,Z2594,Z2594⟩,⟨Z3455,Z7466,Z3455,Z3455⟩⟩,⟨⟨Z917,(R (R Z5386 u38 38) u102 102),Z917,Z917⟩,⟨Z1832,Z6339,Z1832,Z1832⟩,⟨(R Z2803 u102 102),(R Z6980 u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3665,(R (R Z7696 u94 94) u122 122),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4817 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1242,(R (R Z5759 u38 38) u102 102),Z1242,Z1242⟩,⟨(R u42 Z2151 42),Z6591,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3094,(R Z7162 u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5193 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z6050 u70 70),Z1388,Z1388⟩,⟨(R Z2397 u106 106),(R Z6731 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,(R (R Z7283 u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩,⟨Z3521,Z7594,Z3521,Z3521⟩⟩,⟨⟨(R Z1046 u17 17),Z5520,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6445 u122 122),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2852 127),(R Z7007 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R (R Z7729 u94 94) u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7763,(R u65 Z20 65)⟩,⟨Z1084,(R (R Z5555 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u104 Z2013 104),(R Z6504 u94 94),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2903 88),(R Z7051 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5070 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1287 u81 81),Z5858,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,(R Z6656 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7199 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5224 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1439 76),(R (R Z6100 u70 70) u122 122),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2503 u108 108),(R Z6782 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3300 127),(R Z7349 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5332,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z6250 u94 94),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u49 Z2713 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3585,Z7643,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7809 u108 108),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z5662,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2081 104),Z6538,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2978,Z7115,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5106 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z5991,Z1304,Z1304⟩,⟨Z2328,(R Z6684 u108 108),Z2328,Z2328⟩,⟨Z3211,(R Z7234 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5247 u20 20) u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1503,Z6148,Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6825,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R (R Z7439 u94 94) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5364 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u97 97),Z6302,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2764,(R Z6942 u70 70),Z2764,Z2764⟩,⟨Z3633,(R Z7680 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4759 u38 38) u102 102),(R Z7852 u122 122),(R u65 Z128 65)⟩,⟨(R u88 Z1224 88),(R (R Z5719 u38 38) u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u42 Z2139 42),Z6564,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),(R Z7136 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5147,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,Z6023,Z1350,Z1350⟩,⟨(R u42 Z2355 42),(R Z6712 u122 122),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3251 127),(R Z7254 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R (R Z5271 u20 20) u84 84),Z669,Z669⟩,⟨Z1519,(R Z6182 u82 82),Z1519,Z1519⟩,⟨(R u113 Z2621 113),Z6845,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7567 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z5395,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 Z1845 104),(R Z6348 u122 122),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3680,(R (R Z7704 u94 94) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4870 u38 38) u102 102),Z194,Z194⟩,⟨Z1254,(R (R Z5791 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u42 Z2155 42),(R Z6599 u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7166 u108 108) u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5197 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1393,(R Z6062 u70 70),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7287 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5301 u20 20) u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1619,(R (R Z6214 u82 82) u108 108),Z1619,Z1619⟩,⟨(R Z2671 u20 20),(R Z6874 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3538,(R Z7604 u122 122),Z3538,Z3538⟩⟩,⟨⟨Z1053,Z5528,Z1053,Z1053⟩,⟨Z1912,Z6454,Z1912,Z1912⟩,⟨Z2870,(R (R Z7028 u70 70) u108 108),Z2870,Z2870⟩,⟨Z3759,(R Z7736 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7767 u122 122),(R u65 Z28 65)⟩,⟨Z1094,Z5573,Z1094,Z1094⟩,⟨(R u104 Z2063 104),(R (R Z6516 u94 94) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2920 49),(R Z7071 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z5075,Z300,Z300⟩,⟨Z1292,Z5915,Z1292,Z1292⟩,⟨Z2247,Z6666,Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5229 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6106,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6791,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z7360,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),Z5339,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u33 33),Z6270,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2731 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,Z7648,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3864,(R Z7835 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨Z1167,(R (R Z5672 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u42 Z2086 42),Z6547,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3018,(R Z7120 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z354,Z5127,Z354,Z354⟩,⟨Z1308,Z5998,Z1308,Z1308⟩,⟨Z2339,Z6691,Z2339,Z2339⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z7238 u82 82) u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5255 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z6155,Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z6829 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R (R Z7443 u94 94) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5373 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1817 u97 97),Z6312,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2778 u38 38),(R Z6968 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,Z7685,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4770 u20 20) u84 84),Z141,Z141⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5741,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2143 42),Z6571,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3068,Z7143,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),Z5156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z6028 u122 122),Z1366,Z1366⟩,⟨Z2364,(R Z6719 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R Z7262 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R (R Z5275 u20 20) u84 84),Z689,Z689⟩,⟨Z1525,(R (R Z6192 u82 82) u94 94),Z1525,Z1525⟩,⟨(R u113 Z2632 113),Z6850,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7577 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5415,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1854,Z6411,Z1854,Z1854⟩,⟨(R u63 Z2824 63),(R (R (R Z6991 u70 70) u94 94) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3688,(R Z7720 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4874 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u17 17),(R (R Z5795 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2189,(R Z6611 u108 108),Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7172 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5202 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1401,(R Z6070 u70 70),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6745,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5308 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R Z6220 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,(R Z6880 u122 122),Z2684,Z2684⟩,⟨Z3543,(R (R Z7626 u108 108) u122 122),Z3543,Z3543⟩⟩,⟨⟨Z1063,(R (R Z5533 u38 38) u102 102),Z1063,Z1063⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6473 u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7034 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3763,(R Z7743 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3828,(R Z7786 u122 122),(R u1 Z37 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z5608 u38 38) u102 102),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R u104 Z2073 104),(R Z6524 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),Z7098,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5079 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,Z5960,Z1296,Z1296⟩,⟨(R u42 Z2254 42),(R Z6672 u122 122),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3190,(R Z7223 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5235 u20 20) u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1492,(R Z6128 u94 94),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6813 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7390 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z5352,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1796,Z6280,Z1796,Z1796⟩,⟨(R u113 Z2739 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7655 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7842 u122 122),(R u1 Z92 1)⟩,⟨(R u88 Z1210 88),Z5704,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2128,(R Z6552 u108 108),Z2128,Z2128⟩,⟨(R u63 Z3031 63),(R Z7125 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5135,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z6010 u108 108),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2344,Z6702,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,Z6162,Z1511,Z1511⟩,⟨(R u113 Z2568 113),(R Z6835 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7451,Z3399,Z3399⟩⟩,⟨⟨(R (R Z886 u17 17) u20 20),Z5381,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨Z1822,(R Z6330 u108 108),Z1822,Z1822⟩,⟨Z2797,(R Z6976 u70 70),Z2797,Z2797⟩,⟨Z3649,(R (R Z7692 u94 94) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1235,(R (R Z5755 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u42 Z2147 42),(R Z6584 u108 108),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3086,(R Z7151 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5164 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z6036 u70 70) u82 82),Z1375,Z1375⟩,⟨Z2384,(R Z6725 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R Z7267 u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6855 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7585 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z1023,Z5453,Z1023,Z1023⟩,⟨(R u104 Z1863 104),(R Z6430 u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2846 127),(R Z6998 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R (R Z7725 u94 94) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5060 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1267,(R (R Z5811 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2229,Z6619,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z7187 u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5206 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1421,(R Z6088 u70 70),Z1421,Z1421⟩,⟨Z2454,(R Z6752 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z7327 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5313,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1655 u94 94),(R Z6227 u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2695 u84 84),(R (R Z6884 u70 70) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3560,(R Z7632 u122 122),Z3560,Z3560⟩⟩,⟨⟨(R Z1071 u81 81),Z5541,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1977,Z6488,Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z7041 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3769,Z7755,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R Z7760 u108 108),(R u1 Z12 1)⟩,⟨Z1081,Z5550,Z1081,Z1081⟩,⟨(R u104 Z2007 104),(R Z6496 u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),(R (R Z7048 u82 82) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z258,(R (R Z5067 u20 20) u84 84),Z258,Z258⟩,⟨(R Z1283 u81 81),(R (R Z5816 u38 38) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2237 u108 108),(R Z6628 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7196 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5220 u20 20) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1430 76),(R Z6095 u70 70),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2479 u40 40),(R Z6761 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3297 127),(R Z7343 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5329,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z6234,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨Z2700,(R (R Z6901 u70 70) u82 82),Z2700,Z2700⟩,⟨Z3577,(R Z7640 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7794,(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z5659,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6534,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2966,Z7108,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z340 79),Z5103,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,Z5982,Z1301,Z1301⟩,⟨Z2318,(R Z6679 u108 108),Z2318,Z2318⟩,⟨Z3200,(R Z7230 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z5243 u20 20) u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1497 u94 94),Z6136,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,⟨Z3353,(R Z7423 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5361,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1808,(R Z6291 u122 122),Z1808,Z1808⟩,⟨Z2753,(R Z6936 u70 70),Z2753,Z2753⟩,⟨Z3619,(R Z7677 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R (R Z7848 u108 108) u122 122),(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),Z5713,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2135 u97 97),Z6560,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3050 127),(R Z7132 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z5144,Z406,Z406⟩,⟨Z1343,Z6018,Z1343,Z1343⟩,⟨Z2351,(R Z6708 u122 122),Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z7248 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5267 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z6170 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2597 49),Z6840,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7479 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z934,(R (R Z5387 u38 38) u102 102),Z934,Z934⟩,⟨Z1833,Z6340,Z1833,Z1833⟩,⟨(R Z2804 u102 102),(R (R Z6981 u70 70) u122 122),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3666,(R (R Z7700 u94 94) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4850 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1247,(R (R Z5760 u38 38) u102 102),Z1247,Z1247⟩,⟨(R u42 Z2152 42),Z6594,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3096,(R Z7163 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z459,(R (R Z5194 u20 20) u84 84),Z459,Z459⟩,⟨Z1389,(R Z6054 u70 70),Z1389,Z1389⟩,⟨(R Z2398 u102 102),Z6735,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5290 u20 20) u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2664,Z6871,Z2664,Z2664⟩,⟨Z3524,(R Z7596 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R Z1048 u17 17),Z5521,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6446 u122 122),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2855,(R (R Z7022 u70 70) u108 108),Z2855,Z2855⟩,⟨Z3735,(R Z7730 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7764,(R u65 Z21 65)⟩,⟨Z1085,(R (R Z5556 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2029,(R Z6512 u94 94),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7052 u82 82) u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5071 u20 20) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1288,Z5865,Z1288,Z1288⟩,⟨(R u42 Z2243 42),Z6660,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3163 127),(R Z7200 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5225 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u84 84),(R Z6102 u82 82),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2510 49),Z6783,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R Z7351 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z751 79),Z5334,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u49 Z2718 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,Z7644,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7812,(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R (R Z5663 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6539,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u42 Z2981 42),(R Z7117 u122 122),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z346 79),Z5111,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,Z5992,Z1305,Z1305⟩,⟨Z2329,(R (R Z6686 u108 108) u122 122),Z2329,Z2329⟩,⟨Z3217,(R Z7235 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5248 u20 20) u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1504,(R Z6150 u108 108),Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z6826,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,(R Z7440 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5369,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1813 u97 97),(R Z6308 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2768,(R Z6943 u70 70),Z2768,Z2768⟩,⟨Z3635,(R (R Z7681 u108 108) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R (R Z5722 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2140 42),(R Z6566 u122 122),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),Z7139,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5148 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1355,Z6024,Z1355,Z1355⟩,⟨Z2358,(R Z6713 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7255 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R (R Z5272 u20 20) u84 84),Z671,Z671⟩,⟨Z1520,(R Z6184 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z6846,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7568,Z3467,Z3467⟩⟩,⟨⟨Z960,Z5404,Z960,Z960⟩,⟨Z1848,Z6402,Z1848,Z1848⟩,⟨(R u63 Z2811 63),(R (R Z6988 u70 70) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3683,(R Z7709 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4871 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1256 u17 17),(R (R Z5792 u38 38) u102 102),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u42 Z2156 42),(R Z6600 u122 122),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3119 u122 122),Z7167,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5198 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1394,(R Z6063 u70 70),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6742,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7289 u82 82) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5302 u20 20) u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1627 u24 24),(R (R Z6215 u82 82) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2678,(R Z6875 u108 108),Z2678,Z2678⟩,⟨Z3539,(R Z7611 u122 122),Z3539,Z3539⟩⟩,⟨⟨Z1057,Z5529,Z1057,Z1057⟩,⟨Z1913,Z6458,Z1913,Z1913⟩,⟨(R Z2880 u40 40),(R (R Z7029 u70 70) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3760,Z7738,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3823,(R Z7768 u122 122),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,Z5583,Z1095,Z1095⟩,⟨(R u104 Z2064 104),(R Z6520 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R Z7081 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z5076,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1293,(R Z5935 u108 108),Z1293,Z1293⟩,⟨Z2248,Z6668,Z2248,Z2248⟩,⟨Z3175,(R Z7217 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5231 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1471,Z6111,Z1471,Z1471⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6807 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3320,(R Z7361 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),Z5340,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u33 33),Z6272,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2732 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,Z7649,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7836 u108 108) u122 122),Z88⟩,⟨Z1168,(R (R Z5675 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2121,Z6548,Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R Z7122 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z364,Z5128,Z364,Z364⟩,⟨Z1311,Z5999,Z1311,Z1311⟩,⟨Z2340,Z6692,Z2340,Z2340⟩,⟨(R Z3227 u94 94),(R (R Z7239 u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5256 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1508,Z6156,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R Z6830 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z7444,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),Z5376,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z6314,Z1818,Z1818⟩,⟨(R Z2779 u38 38),(R (R Z6970 u70 70) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3644,(R Z7687 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4771 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1232 88),Z5747,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u42 Z2144 42),Z6579,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3071,(R Z7144 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5160 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R Z6031 u70 70),Z1369,Z1369⟩,⟨(R u42 Z2367 42),(R (R Z6720 u70 70) u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3256 127),(R Z7263 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R (R Z5276 u20 20) u84 84),Z690,Z690⟩,⟨Z1526,(R Z6194 u82 82),Z1526,Z1526⟩,⟨(R u113 Z2633 113),(R Z6851 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7578 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5417,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z1856 104),Z6412,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z6992 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,(R (R Z7722 u94 94) u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4875 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R (R Z5805 u38 38) u102 102),Z1262,Z1262⟩,⟨Z2191,(R Z6612 u108 108),Z2191,Z2191⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7177 u82 82) u94 94),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5203 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1407,(R Z6078 u70 70),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6747 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7297,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5309 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R Z6222 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2687,Z6881,Z2687,Z2687⟩,⟨Z3553,(R Z7629 u122 122),Z3553,Z3553⟩⟩,⟨⟨Z1064,Z5536,Z1064,Z1064⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6474 u108 108),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7035 u70 70) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3764,Z7745,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R Z7787 u108 108),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z5623 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u104 Z2074 104),(R Z6526 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),(R Z7102 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z5084,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1297,(R Z5962 u82 82),Z1297,Z1297⟩,⟨(R u42 Z2256 42),(R Z6674 u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3194,(R Z7224 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5236 u20 20) u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1493,Z6130,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6815,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R (R Z7391 u108 108) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z5353,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1797,Z6282,Z1797,Z1797⟩,⟨(R u113 Z2743 113),(R Z6923 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,Z7657,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7843 u108 108),(R u1 Z104 1)⟩,⟨(R u88 Z1211 88),Z5707,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6555,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3036 63),(R Z7126 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5136,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6011 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2345,Z6703,Z2345,Z2345⟩,⟨(R u63 Z3234 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5262 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z6163,Z1512,Z1512⟩,⟨(R u113 Z2570 113),(R Z6836 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z7452 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R (R Z5382 u38 38) u102 102),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨Z1826,(R Z6331 u108 108),Z1826,Z1826⟩,⟨(R Z2800 u102 102),(R (R Z6977 u70 70) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3651,(R Z7693 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4780 u20 20) u84 84),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1236,(R (R Z5756 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u42 Z2148 42),Z6587,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3087,(R Z7158 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z5189,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R Z6038 u70 70),Z1376,Z1376⟩,⟨Z2390,(R (R Z6726 u70 70) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R (R Z7271 u82 82) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6857,Z2645,Z2645⟩,⟨Z3501,(R (R Z7587 u94 94) u122 122),Z3501,Z3501⟩⟩,⟨⟨Z1025,(R (R Z5478 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z1868 u108 108),Z6436,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2847 127),(R (R Z7000 u70 70) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R (R (R Z7726 u94 94) u108 108) u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5061 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,(R (R Z5812 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7190 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z5207 u20 20) u84 84),Z512,Z512⟩,⟨(R u76 Z1423 76),(R Z6090 u70 70),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2475 u40 40),(R (R Z6753 u82 82) u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7331 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5314,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z6228 u82 82),Z1712,Z1712⟩,⟨(R Z2696 u84 84),(R (R Z6890 u70 70) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3563,(R Z7633 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R Z1072 u81 81),(R (R Z5542 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2001 u40 40),(R Z6490 u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z7042 u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3771,Z7756,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33529 ok33529)
