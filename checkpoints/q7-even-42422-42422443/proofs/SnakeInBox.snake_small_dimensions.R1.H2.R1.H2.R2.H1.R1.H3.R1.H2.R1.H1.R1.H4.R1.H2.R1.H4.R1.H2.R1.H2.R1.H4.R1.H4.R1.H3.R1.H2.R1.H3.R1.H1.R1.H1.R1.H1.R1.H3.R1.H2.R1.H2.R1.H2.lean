import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 93462515236900) (lf 57349)) (node (lf 1035927981531652258) (lf 117653516222499) (lf 1098993765584797778) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 900818886352863272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 666607518621007880) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 40134926082057) (lf 3244381) (lf 1062970465587003428) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 7084369458605781860368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960629963) (lf 900815588623450158) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662547) (lf 972852293282758664) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 963877532305375248) (lf 1062942977796407338) (lf 15944596496403)) (node (lf 135801968320663) (lf 918833285130780696) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 918834385179476022) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 972878680487821324) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736230924) (lf 138551552344104) (lf 1062957271447273532) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 963856087935942684) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 1117002666804641864) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049406) (lf 8707628896098669903892) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1597575) (lf 3391803) (lf 972875381952888868) (lf 1597575)) (node (lf 1400875) (lf 136352529055856) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1135007169977434152) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960491) (lf 1098953083654012936) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033271307) (lf 3309929) (lf 882796790993616934) (lf 5033271307)) (node (lf 31339638579237) (lf 918813496337596432) (lf 31339638579237) (lf 31339638579237)) (node (lf 630801) (lf 9150404814656219037748) (lf 630801) (lf 630801)) (node (lf 112434528969722038816768052) (lf 990873288056143884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966516703364) (lf 109964249595928) (lf 9002902918560800620594) (lf 98966516703364)) (node (lf 66524279136281) (lf 900822184887795736) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973401673) (lf 8043645209526441345082) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 990899676335603724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551816850932691550222) (lf 864790095440904244) (lf 120953259130940) (lf 10551816850932691550222)) (node (lf 1564847) (lf 9297969746852769595420) (lf 1564847) (lf 1564847)) (node (lf 138553297944732) (lf 1117012562409111636) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 108856349261860) (lf 4630683653)) (node (lf 7315365931) (lf 1116971880478343184) (lf 7315365931) (lf 7315365931)) (node (lf 15772262603) (lf 918844280247222312) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 801715504489578504) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000833945388945089052676) (lf 3342709) (lf 1062940778773151782) (lf 81000833945388945089052676)) (node (lf 64325524299813) (lf 918820090991050776) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133264076883) (lf 900818889037381684) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 129749620129804) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 878300893853155356) (lf 7305793459875714990136) (lf 48932092846101)) (node (lf 105565532897460) (lf 963880277192015896) (lf 105565532897460) (lf 105565532897460)) (node (lf 16644776150) (lf 900825486107148352) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 990910671452045324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 963877534855512118) (lf 9002920942854914785348) (lf 2214797329)) (node (lf 1663171) (lf 9150449837458353291292) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 828753595129593894) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 9002893894868871446548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 972886377069330468) (lf 13355786375)) (node (lf 16040452263) (lf 981863889644093456) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 117655261069352) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 1098953083654209544) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3359103) (lf 909820588183748650) (lf 10805715081)) (node (lf 1499191) (lf 119852807553048) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 9150566944242804670516) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 909820588183601164) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 98966985670696) (lf 7969939296925250109496) (lf 14698111123)) (node (lf 855786745484361882) (lf 1117010363385823256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 1135012667536048192) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204256988) (lf 945837291111481364) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3557105701) (lf 1135009371618508858) (lf 7748542346939895201862) (lf 3557105701)) (node (lf 1026932878448541828) (lf 981870486714220572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 74770817318920) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9003001981259928535060) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548869) (lf 3162419) (lf 945849385739436068) (lf 548869)) (node (lf 31338833174565) (lf 119859854393428) (lf 9003002018643323879512) (lf 31338833174565)) (node (lf 57730333745223) (lf 981883680853491752) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 765686706262540296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 1099008059235991588) (lf 79791760605869320014209030)) (node (lf 133602945179827) (lf 837748703044780048) (lf 133602945179827) (lf 133602945179827)) (node (lf 129756131049668) (lf 9150503890549486485550) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801155093) (lf 1135014318145765392) (lf 7969822200036403380274) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 1116991671687872536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 100063075008566) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 1098979471933243404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 990879889489084564) (lf 837765199141748782) (lf 1062958370958917692) (lf 990879889489084564)) (node (lf 68723839311901) (lf 1134992876326158364) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369933) (lf 112157702914124) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 7231925398996240449556) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1098976173398310948) (lf 1335443)) (node (lf 7181131819) (lf 79167521751056) (lf 7181131819) (lf 7181131819)) (node (lf 119310502109321) (lf 102260219002920) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3375473) (lf 91266444918822) (lf 13624270987)) (node (lf 33538661834773) (lf 79172354080784) (lf 33538661834773) (lf 33538661834773)) (node (lf 925713) (lf 9150422829054728552500) (lf 925713) (lf 925713)) (node (lf 136905641320629) (lf 91262015537164) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838675991) (lf 13086916632) (lf 9003001997752602951730) (lf 5838675991)) (node (lf 31339638497305) (lf 102262098051096) (lf 31339638497305) (lf 31339638497305)) (node (lf 66526426882073) (lf 7527172404258653405242) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 108858631045132) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 963877534721294388) (lf 134148204068924) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 9297978754052024352796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1585337443753328672) (lf 1135043453861691476) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227907) (lf 909808493555843092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 120952453562404) (lf 13221666949)) (node (lf 7315169293) (lf 7379400270195359711248) (lf 7315169293) (lf 7315169293)) (node (lf 129206375243915) (lf 109958679560232) (lf 129206375243915) (lf 129206375243915)) (node (lf 110016824881924623630630988) (lf 7305739390291907379208) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956875) (lf 3449251) (lf 7748434245155675324458) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 85769423388696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 8043699249423435006004) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 828753594659684364) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 878304192388087836) (lf 8117450199120411656248) (lf 84628054252196339615170568)) (node (lf 136352328261812) (lf 112155823800344) (lf 136352328261812) (lf 136352328261812)) (node (lf 1794139) (lf 8043699256020504772672) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 1062970465587003404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 532513) (lf 1116999922186387510) (lf 8707809066472044118084) (lf 532513)) (node (lf 97926090784102505085681668) (lf 7896107269240841109532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 882810541734133802) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 9002920916466635718676) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 972888576092618788) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 6641611572038928285712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241755205) (lf 1117012562409111592) (lf 6241755205) (lf 6241755205)) (node (lf 16040911023) (lf 8117450172732132589576) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 95668450910254) (lf 1062942977796046890) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 810743593928343576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 9298276004821570879540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440295481) (lf 93465468026892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8043618171440365453450) (lf 102265520603176) (lf 972878681561825336) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 1135026961187029016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 990912328639266970) (lf 918844282663174216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 974959) (lf 1062930883167944724) (lf 974959) (lf 974959))) (node (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 7969939306820854759498) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 981870488190664732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 945830694041518088) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 765703198936973348) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1062942977795899428) (lf 1106053)) (node (lf 57728185999399) (lf 136350381572180) (lf 1098999263142936668) (lf 57728185999399)) (node (lf 7047028805) (lf 837769590141796392) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 882780298319003656) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79174032212100) (lf 3539297) (lf 8707628905994274553894) (lf 79174032212100)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040648847) (lf 1116988373153251374) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 81366276538380) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 13086556184) (lf 909824986230259762) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 900819985864507416) (lf 31339772813353) (lf 31339772813353)) (node (lf 972895731106496662) (lf 9298122883533751631926) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854497302812229816) (lf 118753161871372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120957017759892) (lf 963877534318641198) (lf 972892974139195452) (lf 120957017759892)) (node (lf 8389107741) (lf 6862999529118679597084) (lf 8389107741) (lf 8389107741)) (node (lf 68725718491165) (lf 981896876469731404) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 801722104512135188) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3440961) (lf 909828284765110308) (lf 872488965)) (node (lf 1053944579064422562) (lf 837748699420622864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 972888033719779464) (lf 900825483422728232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 909820593553129611) (lf 3482023) (lf 882796793409601574) (lf 909820593553129611)) (node (lf 64324987412501) (lf 1116971880479064080) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438002440724053245970) (lf 864790090139303988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 4026826764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 136350381572120) (lf 891813885987225656) (lf 14429642899)) (node (lf 66524816023593) (lf 918839882200645656) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865689) (lf 9298077849736501100602) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 990902974870536204) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1135006073083625524) (lf 8117459212916736180292) (lf 1237135)) (node (lf 17248559289) (lf 837755298235498524) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 105012487553032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 81370840268820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 891820483057057828) (lf 4764803079)) (node (lf 1433647) (lf 702640714223419408) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 112157702848552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 138554371817700) (lf 8707691939896383438856) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 3219847) (lf 7305739408983605051434) (lf 11745222795)) (node (lf 134702322573461) (lf 98959536488472) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 963869282075836468) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 972868784883023884) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 7969885253729721565240) (lf 3959660571)) (node (lf 67624059232299) (lf 1117004865827602456) (lf 67624059232299) (lf 67624059232299)) (node (lf 12765696388745191374874) (lf 963875879145603136) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224719069) (lf 1099008059235991564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105563922071696) (lf 918836589504331834) (lf 8707836088069808390212) (lf 105563922071696)) (node (lf 125907840344261) (lf 9298059818845317169180) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1062957277017636932) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8707809040083765051412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 115455700910116) (lf 22541666164743)) (node (lf 1425552) (lf 7379508356586416799760) (lf 1425552) (lf 1425552)) (node (lf 6241755149) (lf 1135043453861691432) (lf 6241755149) (lf 6241755149)) (node (lf 7584194665) (lf 891787499989942280) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 878300893047848976) (lf 8707755008982864412714) (lf 14161191059)) (node (lf 101717107957911) (lf 95663149137944) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 864791189650931766) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 97860561813516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 10939433000) (lf 9003002001051137835064) (lf 33537050976269)) (node (lf 68723839311931) (lf 783712100156768284) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 109958679658568) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 7748380189865518874644) (lf 2105583) (lf 2105583))) (node (node (lf 56628540153895) (lf 109962102440008) (lf 1062960569982451786) (lf 56628540153895)) (node (lf 13490512007) (lf 9298275991627431346204) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1062924286097981448) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 882796790993436708) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 882803388063301668) (lf 1597573)) (node (lf 57727112224777) (lf 117660831318102) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 100061195714600) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 972852292208590856) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 109960827576454) (lf 3309923) (lf 7969822193439333613606) (lf 109960827576454)) (node (lf 8929061900174174208146) (lf 9150485859658302554128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15973531790) (lf 7379517383576880857140) (lf 15973531790) (lf 15973531790)) (node (lf 66528306045013) (lf 882786895388639244) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 85771907383428) (lf 102265520603160) (lf 97863514685490) (lf 85771907383428)) (node (lf 35737953558553) (lf 100063074762776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 134148203708428) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 1135014320159031342) (lf 990910671452045372) (lf 221199)) (node (lf 516143) (lf 810733700471226396) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 117655261069396) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 101162049536036) (lf 1409392645)) (node (lf 4093992997) (lf 79170474541072) (lf 4093992997) (lf 4093992997)) (node (lf 50032947060747) (lf 981890277923356712) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 7231889363602151653384) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 3195253) (lf 9002956955159259398182) (lf 5167521805)) (node (lf 31339638464533) (lf 810733698323546136) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 9150449850652492824628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863540) (lf 115454224138252) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870385950048390) (lf 107212853018652) (lf 990893079265771576) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1116998268757737496) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426767385) (lf 9298276008120105762874) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366109) (lf 990907372917112844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830105) (lf 878307492667850806) (lf 7969903274725300846660) (lf 2214830105)) (node (lf 614467) (lf 7379562406379015110684) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 105015708942372) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 990899676335603748) (lf 4765048839)) (node (lf 11745452199) (lf 900799095143464976) (lf 11745452199) (lf 11745452199)) (node (lf 7315497035) (lf 119852807913512) (lf 7315497035) (lf 7315497035)) (node (lf 138554371768524) (lf 972852292208787464) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1433743) (lf 3441021) (lf 828755796904312874) (lf 1433743)) (node (lf 1098979476296319124) (lf 109955994943512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133264076821) (lf 1135006070466052148) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 828755793682972684) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 7969903268128231079992) (lf 10537361547)) (node (lf 102816351084699) (lf 7516880920) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 1135012667535818816) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975724) (lf 828743699055018004) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 417827) (lf 981891933633462330) (lf 9003002007648207601732) (lf 417827)) (node (lf 1026932878649893058) (lf 918820093407363100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258149) (lf 747672307484426248) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8707836061681529323540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 118754235842596) (lf 22541666164741)) (node (lf 1466419) (lf 8043591143241168617488) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 819750795330633774) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 8117513223126915891208) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 878307490117713936) (lf 972870984980430890) (lf 14161240211)) (node (lf 135802102669463) (lf 819754091852234776) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788950) (lf 7527172402059630149686) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643491687329514818043960) (lf 882806686598234124) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127537679366701088780) (lf 119859854393384) (lf 945863679390810172) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 864776894657396764) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 9298122893429356281928) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 9002758786880050085908) (lf 2056383) (lf 2056383))) (node (node (lf 88859811120682653817520134) (lf 112163272949836) (lf 990907373722501202) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 1116988373152940072) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 666607515668217864) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 1062940778772611108) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 882798990016725028) (lf 90117)) (node (lf 1035923583015338118) (lf 117658683621460) (lf 9003074072938827055186) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 918833285130780712) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 8707529810309797806088) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 1098999263142838308) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 819734302656217104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130306960629957) (lf 900815590502498350) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 8707836055084459556872) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 981891930814890000) (lf 1098971775352242218) (lf 15944596496389)) (node (lf 7010591510958326464662) (lf 98961684070424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 918834387058524214) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 990893079265738764) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230805) (lf 810743601377476654) (lf 1098986069003108412) (lf 121506572230805)) (node (lf 68723839311925) (lf 981870486713860124) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 1135017065582559304) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 9002776801278559600660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3440955) (lf 990889780730806308) (lf 1204363)) (node (lf 3959808043) (lf 138549404860528) (lf 3959808043) (lf 3959808043)) (node (lf 119310502125765) (lf 864793387331960872) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266891) (lf 6272640657369000624136) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885804043) (lf 3342697) (lf 945847186716327974) (lf 2885804043)) (node (lf 31339638579221) (lf 9150503874056812068880) (lf 31339638579221) (lf 31339638579221)) (node (lf 925769) (lf 9297978767246163886132) (lf 925769) (lf 925769)) (node (lf 112434676543674628493180980) (lf 81370839941132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 112161125400600) (lf 9002920932959310135346) (lf 1237015)) (node (lf 35737953542185) (lf 918836583665713176) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 864793390553235514) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 107759119400972) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 878307492533633076) (lf 1062970465587003452) (lf 1319067)) (node (lf 1581121) (lf 7379517370382741323804) (lf 1581121) (lf 1581121)) (node (lf 1135028616763637916) (lf 1135026961187029076) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 111055640952868) (lf 4630814725)) (node (lf 7315218445) (lf 1134986279256260624) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 109956800512040) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 9002812823478508863496) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973575) (lf 3252619) (lf 1098969576328986662) (lf 1140973575)) (node (lf 64325524299797) (lf 85767544340504) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369477) (lf 9150485879449511854132) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147507) (lf 134148203511820) (lf 8121147507) (lf 8121147507))) (node (node (lf 48932092846089) (lf 819744752848519196) (lf 7453367412465659838520) (lf 48932092846089)) (node (lf 1116998273120780468) (lf 109958679560216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354006221000) (lf 9150485886046581620800) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 118754235842572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346521) (lf 981884785264377910) (lf 7969939303522319876164) (lf 4362346521)) (node (lf 1728707) (lf 9298023790048298139676) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 105014501015590) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 8117459186528457113620) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 108858631045156) (lf 11208351879)) (node (lf 96218744414351) (lf 79172353720336) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625469003) (lf 1117010363385823272) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958123) (lf 7305793433487435923464) (lf 1958123) (lf 1958123))) (node (node (lf 87970662170760) (lf 3383707) (lf 972870983906459690) (lf 87970662170760)) (node (lf 31339772796967) (lf 7516520472) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 9298140896832749518900) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 945849385739436044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 107214463729704) (lf 8117513249515194957880) (lf 12550627467)) (node (lf 1126004372998078634) (lf 1135024762163740696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138003407855771) (lf 9298276011418640646208) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056887) (lf 972858889278357524) (lf 1056887) (lf 1056887))) (node (node (lf 2751766533) (lf 1135014320964337722) (lf 972886378143219782) (lf 2751766533)) (node (lf 1630279) (lf 85769423847452) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 882780298318807048) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 1062930883168501780) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 972870983906312228) (lf 155655)) (node (lf 22542605918217) (lf 7516880931) (lf 1062968266563846232) (lf 22542605918217)) (node (lf 48933166964745) (lf 98963563118632) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642281) (lf 801715503818375176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79791760605869320014209028) (lf 3473761) (lf 6789167522324991524902) (lf 79791760605869320014209028)) (node (lf 102816485367955) (lf 7379562399781945344016) (lf 102816485367955) (lf 102816485367955)) (node (lf 129757137707210) (lf 963865983540953134) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846315699) (lf 1062924286098735112) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 89620666875928) (lf 8117396152626348228658) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1135006070465789976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1116992771199762486) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 107756703416332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489084564) (lf 878304193596047406) (lf 972888576092618812) (lf 990879889489084564)) (node (lf 4094074909) (lf 7379481341585722294300) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1117004865827668044) (lf 6241755165) (lf 6241755165)) (node (lf 8658067521) (lf 7305712375291212873748) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3350935) (lf 101159096746020) (lf 1597587)) (node (lf 102816082649227) (lf 783705503086870544) (lf 102816082649227) (lf 102816082649227)) (node (lf 118760746303684) (lf 102262098051112) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 7969741112153366380552) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3408241) (lf 1062940778772791334) (lf 11476885643)) (node (lf 64325524299827) (lf 1116971880478834704) (lf 64325524299827) (lf 64325524299827)) (node (lf 1513271052548505616) (lf 9297996781644673400884) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 139104664576181) (lf 93461307228172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691175955) (lf 117658683621400) (lf 1098976173398753330) (lf 3691175955)) (node (lf 66524279119913) (lf 1116994970222805016) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385289) (lf 900822185693216826) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1062958370958917644) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 981891933230809140) (lf 1099008059235991612) (lf 1269911)) (node (lf 11806492703664705601568) (lf 7084387479601361141788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 1135024762163953750) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 945837291111677972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 107762072748165) (lf 3227975) (lf 6979813412) (lf 107762072748165)) (node (lf 7315365901) (lf 7526974222785304559632) (lf 7315365901) (lf 7315365901)) (node (lf 14698504331) (lf 1117002666804314152) (lf 14698504331) (lf 14698504331)) (node (lf 139104127639757) (lf 7969822176946659196936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956871) (lf 3506553) (lf 9002812842170206535722) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 1116978477548142616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045651) (lf 918833287546896436) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896983) (lf 91263491948556) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054252200188107210760) (lf 864780749122306076) (lf 882806689014251576) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 963882476215304216) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 918839884616663104) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 1098999263142838284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813393) (lf 1135007172595253302) (lf 9002956971651933814852) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 8043681221830785957916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 105015708975160) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 7969939277134040809492) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 990902974870536228) (lf 13356032135)) (node (lf 12953444497) (lf 6715425569931664982032) (lf 12953444497) (lf 12953444497)) (node (lf 7315497029) (lf 1135026961187029032) (lf 7315497029) (lf 7315497029)) (node (lf 1958063) (lf 882780300735184904) (lf 1958063) (lf 1958063))) (node (node (lf 10134659219) (lf 107212047581200) (lf 8117450191423830261802) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 819750793317302296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 837769591886659638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077785) (lf 1062942977795899404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 107214866432040) (lf 8707836081472738623544) (lf 1286173)) (node (lf 35738222026805) (lf 136347495825432) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126020867820241050) (lf 9150503904843137646664) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14093889000144529899582) (lf 1098959680723779604) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1368103) (lf 109962102210632) (lf 8707836091368343273546) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298140883638609985564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 972852292208394248) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 801731996492808228) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1098971775351734308) (lf 1138821)) (node (lf 57727112241161) (lf 136352529055828) (lf 9003074078436385194076) (lf 57727112241161)) (node (lf 4899512329) (lf 864791188308672552) (lf 4899512329) (lf 4899512329)) (node (lf 108807751488355205487820840) (lf 891787497707962376) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900799099506311300) (lf 3162467) (lf 828753594928267302) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 7527172381168909221904) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15973564614) (lf 1135002771931168814) (lf 15973564614) (lf 15973564614)) (node (lf 68727597867123) (lf 765693303332175884) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626131) (lf 95668450738200) (lf 945853783786094642) (lf 99516339626131)) (node (lf 31339772813337) (lf 918834384642424856) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270019068054) (lf 9298140897932261146678) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531563521802424) (lf 120952453562380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 270363) (lf 95668451278894) (lf 990907372917112892) (lf 270363)) (node (lf 532543) (lf 7084360458003596869660) (lf 532543) (lf 532543)) (node (lf 105181121517887267174711324) (lf 1117004865827897420) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056881) (lf 8707664924895688933396) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 945857082320945188) (lf 1409359877)) (node (lf 1053937981793255562) (lf 864770297587499024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118760746303624) (lf 918839882200645672) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250187) (lf 9002758780282980319240) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932939) (lf 3506545) (lf 9002893904764476096550) (lf 42333143932939)) (node (lf 33538930286629) (lf 1134986279256981520) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438020455122562727954) (lf 7896071253637961613364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461493) (lf 107756703219724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 136352529055768) (lf 909828284765143096) (lf 12282159239)) (node (lf 66524816023577) (lf 105558753935384) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 102262098264122) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 111057654333452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 1135014320561684532) (lf 891820485338775620) (lf 1564815)) (node (lf 1153027620231119008) (lf 837755300114546716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 860288693024784392) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1062930883168141332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 909834881834975268) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1117004865827602472) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 9002839845076273135624) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1171595) (lf 3375485) (lf 7748461266753439596586) (lf 1171595)) (node (lf 134702591025301) (lf 100059182333976) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 981883680853753908) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 91266444738572) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 8117459206319666413624) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 1135019264605519896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191309338) (lf 981890277923520576) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224653533) (lf 747678904554389524) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 918841538850160698) (lf 9002983993249698086980) (lf 303139)) (node (lf 112713432342661) (lf 918820091528314908) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1098997064119550015) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 9002956945263654748180) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 1062964968028782628) (lf 40133852209159)) (node (lf 12886327440) (lf 7527082309176361648144) (lf 12886327440) (lf 12886327440)) (node (lf 7315496973) (lf 7379508373079091216430) (lf 7315496973) (lf 7315496973)) (node (lf 8657969257) (lf 8707754990291166740488) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 8117513241818613563434) (lf 12013723795)) (node (lf 135802102669491) (lf 963865983540641816) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 864791191529979958) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 945853783786012684) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 13086916648) (lf 1062950674377801784) (lf 51129237020685)) (node (lf 4094124085) (lf 810733698323644444) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1117002666804412488) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 7969741118750436147220) (lf 2105535) (lf 2105535))) (node (node (lf 30239724199943) (lf 109964249923656) (lf 8117540285406610391122) (lf 30239724199943)) (node (lf 127008023060679) (lf 900815587817930792) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1098953083653816328) (lf 7047274535) (lf 7047274535)) (node (lf 3375401) (lf 972868784883023908) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 891810587452260388) (lf 1138823)) (node (lf 57728185999369) (lf 1135024766928781398) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047159881) (lf 963870381587218472) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 990866690986508296) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 109960827576452) (lf 3178857) (lf 8117396146029278461990) (lf 109960827576452)) (node (lf 8929061901273685835922) (lf 9298059812248247402512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130855441318030) (lf 7527091336166825705524) (lf 130855441318030) (lf 130855441318030)) (node (lf 66528305913909) (lf 891794094777597964) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966516703378) (lf 107214866432024) (lf 1062947375842558002) (lf 98966516703378)) (node (lf 66524816023607) (lf 1116992771199516696) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401685) (lf 7379562422871689527354) (lf 5973401685) (lf 5973401685)) (node (lf 8389615707) (lf 909834881834975244) (lf 8389615707) (lf 8389615707))) (node (node (lf 516123) (lf 819754099167117364) (lf 118754235842620) (lf 516123)) (node (lf 1581247) (lf 8043591149838238384156) (lf 1581247) (lf 1581247)) (node (lf 139103053652125) (lf 1117010363385823316) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050817) (lf 7748461254658811691028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1062950674377408548) (lf 2483134469)) (node (lf 2885984269) (lf 963849490866044944) (lf 2885984269) (lf 2885984269)) (node (lf 12175256454401242972170) (lf 105560632983592) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584194667) (lf 7305676339897124077576) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946263557) (lf 3228021) (lf 972868785957175334) (lf 1946263557)) (node (lf 64325255864357) (lf 837755296490422296) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 9298023803242437673012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 118753161674764) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 101162049568824) (lf 13745439023113)) (node (lf 136901614297269) (lf 1135012667535654936) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 7527172407557188288576) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366077) (lf 115455700910092) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830097) (lf 918841538581725238) (lf 8117477227315245695044) (lf 2214830097)) (node (lf 680003) (lf 7527136358968959959068) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 107764957872164) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8117450179329202356244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 107759119400996) (lf 9597689991)) (node (lf 11745452175) (lf 918813493921382416) (lf 11745452175) (lf 11745452175)) (node (lf 5167996941) (lf 7516880936) (lf 5167996941) (lf 5167996941)) (node (lf 1957999) (lf 990866690986704904) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3473789) (lf 8707691958588081111082) (lf 1187857)) (node (lf 1098979476296319124) (lf 112155286634520) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610181) (lf 963869283820683316) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 93462515236876) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 8117477220718175928376) (lf 12550643867)) (node (lf 138001260109995) (lf 136347495596056) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 9150548936441364922432) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 81367887282196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 102265521045562) (lf 1062957271447568452) (lf 1368227)) (node (lf 918844288368394372) (lf 9150503880653881835548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 765686706262343688) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9002983966861419020308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 1062968266563715108) (lf 22541666230281)) (node (lf 32439284441139) (lf 810727105280507920) (lf 32439284441139) (lf 32439284441139)) (node (lf 59929625468941) (lf 837765193840148526) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 8707809033486695284744) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 8707836073776157229098) (lf 14161436819)) (node (lf 100617327796375) (lf 837768490630152216) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713690646) (lf 7896107283534492270646) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643749955258445145505848) (lf 891813885987192844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 10939662376) (lf 972885277557686332) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 900805692213231644) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605909) (lf 981894677446475848) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 6789167512429386874900) (lf 2023663) (lf 2023663))) (node (node (lf 100617059360903) (lf 981896882039767116) (lf 8707854110164899299410) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 819754091852234792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 7231790284410349322248) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1098969576328445988) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 891806189405683748) (lf 155653)) (node (lf 1035927981061849222) (lf 117653516222531) (lf 990910672257384536) (lf 1035927981061849222)) (node (lf 7047028807) (lf 98961684070440) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 9002677715489687502856) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 129749620686884) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 9150404794865009737744) (lf 102816619602099) (lf 102816619602099)) (node (lf 1062970472097464516) (lf 9150485876150976970798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 9002983960264349253640) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 107212048302096) (lf 828760191998033970) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 963869282075574296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 9298077847537477845046) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 101162049536012) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682645) (lf 819750800632234030) (lf 972886377069330492) (lf 121506840682645)) (node (lf 4362575901) (lf 85769423487004) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 963882476215369804) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 6789203541226405904404) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3473723) (lf 97863514603556) (lf 1335435)) (node (lf 3154468875) (lf 138551552344176) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 900822184887795752) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3244397) (lf 972868784883204134) (lf 5033517067)) (node (lf 64325255864371) (lf 963849490866536464) (lf 64325255864371) (lf 64325255864371)) (node (lf 598033) (lf 7084387492795500675124) (lf 598033) (lf 598033)) (node (lf 112434676557187076642734132) (lf 1062930883167813644) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677910023) (lf 112163272884248) (lf 9002956961756329164850) (lf 1677910023)) (node (lf 35737953542169) (lf 102260219002904) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 9150449853951027707962) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 1062957271447273484) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 900827139937992756) (lf 1098999263142838332) (lf 1319063)) (node (lf 11806208975238779568160) (lf 819740899725983772) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138553297830044) (lf 136347495825492) (lf 138553297830044) (lf 138553297830044)) (node (lf 3195139) (lf 882786895388966932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 115454224334884) (lf 10000343173)) (node (lf 4093943821) (lf 702640709391581200) (lf 4093943821) (lf 4093943821)) (node (lf 129207314784459) (lf 963880277192015912) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194637) (lf 828737102253850632) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154255887) (lf 3375481) (lf 801734196187250730) (lf 3154255887)) (node (lf 64324987297813) (lf 963856087935844376) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 9298059832039456702516) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147495) (lf 765703198936973324) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054144109948558278664) (lf 878301993364799516) (lf 7748515317645549535288) (lf 84628054144109948558278664)) (node (lf 136351858475188) (lf 1117002666804314136) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006221000) (lf 9298059838636526469184) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672121417788) (lf 1062968266563715084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270361) (lf 981891933365026870) (lf 8117513256112264724548) (lf 270361)) (node (lf 1613893) (lf 7527172387765978988572) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1062954526560845862) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 9002902902068126203924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 1062958370958917668) (lf 13355835527)) (node (lf 131403384971407) (lf 1116971880478474256) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458688525) (lf 1135024762163740712) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 7748515291257270468616) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3441023) (lf 990885382684377130) (lf 3422724115)) (node (lf 30239992635415) (lf 136347495235608) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 1116991671688364084) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 972870983906312204) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 100066497314856) (lf 9002956965054864048184) (lf 14698111115)) (node (lf 1126004372998078618) (lf 119854284357656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407790235) (lf 918844280784126024) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 990873288056274964) (lf 1007735) (lf 1007735))) (node (node (lf 6778331173) (lf 107215269527616) (lf 8707836089169320017990) (lf 6778331173)) (node (lf 47833655336967) (lf 1116978477548601372) (lf 47833655336967) (lf 47833655336967)) (node (lf 6778560549) (lf 891787497707765768) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 1098959680724336660) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3326259) (lf 990885382684229668) (lf 155659)) (node (lf 57727112241189) (lf 7516880963) (lf 1098997064119681112) (lf 57727112241189)) (node (lf 57729259986953) (lf 1116991671687872552) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 828737101985251336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110510650499207) (lf 3490145) (lf 765703200144965670) (lf 110510650499207)) (node (lf 133603213615283) (lf 864770298930003984) (lf 133603213615283) (lf 133603213615283)) (node (lf 129757137707204) (lf 981880382318870574) (lf 129757137707204) (lf 129757137707204)) (node (lf 16309182643) (lf 1098953083654569992) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 107212852920344) (lf 9002839868166017318962) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 837769590141796376) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1135007169977679926) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 111055640952844) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120957017759898) (lf 95668451049518) (lf 990902974870536252) (lf 120957017759898)) (node (lf 8389107765) (lf 783712102706954268) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1135019264605585484) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 7748434233061047418900) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 882806686598234148) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 810727101253746704) (lf 129205167055019) (lf 129205167055019)) (node (lf 972888033719779464) (lf 1116994970222805032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 8117315064743311228936) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3441009) (lf 1098969576328626214) (lf 13624369291)) (node (lf 29140480991253) (lf 1134986279256752144) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 97859890610188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 117660831105048) (lf 9003074055346641010738) (lf 5838921751)) (node (lf 66524279119897) (lf 1135009369000722456) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901717) (lf 900822187572265018) (lf 8120901717) (lf 8120901717)) (node (lf 16846250203) (lf 945866977925742604) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 1116991674574110772) (lf 7748524331441874059332) (lf 1269903)) (node (lf 11806492703664705568800) (lf 7379535384781250838556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 1135026961187209306) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 972858889278554132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3260743) (lf 129749620326436) (lf 1105927)) (node (lf 1351139265865924644) (lf 702640712344371216) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 15772246155) (lf 1135017065582231592) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 8117396129536604045320) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745239183) (lf 3539321) (lf 828755793951522858) (lf 11745239183)) (node (lf 101716973740181) (lf 1134992876326060056) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 9150503893848021368884) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 882796790993436684) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252200188107194376) (lf 900827138327379996) (lf 8707746009480191049784) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 981896874993221656) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388745191374922) (lf 9150503900445091135552) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067180253) (lf 129749620686860) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953329821) (lf 1135014320695902262) (lf 8117540277710028996676) (lf 12953329821)) (node (lf 97926681115941660810297348) (lf 900805694897848348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 882810542673657912) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 972892974139195428) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 6862999522521609830416) (lf 12886327440) (lf 12886327440)) (node (lf 5167947789) (lf 136347495825448) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 882798992432857130) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 837765192095219736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 7379562420672666271798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077753) (lf 1098971775351734284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 109962102112296) (lf 9002983986652628320312) (lf 15944730714125)) (node (lf 4362575931) (lf 138546787516440) (lf 4362575931) (lf 4362575931)) (node (lf 1126020867820175514) (lf 963880277192114248) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105595) (lf 747678906030800916) (lf 2105595) (lf 2105595))) (node (node (lf 30239724216359) (lf 109964249694280) (lf 9002983996548232970314) (lf 30239724216359)) (node (lf 14430052551) (lf 1116978477548830748) (lf 14430052551) (lf 14430052551)) (node (lf 134156258156740) (lf 990866690986311688) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162407) (lf 828753594659684388) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 828760191729549348) (lf 1204357)) (node (lf 31338833158153) (lf 138551552344148) (lf 1099008059235991656) (lf 31338833158153)) (node (lf 57730333745221) (lf 900819985864507432) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 909801896485879816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900799099506311300) (lf 3195235) (lf 7231952430489609371686) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 900799095949033488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13557612686) (lf 1116988373153480750) (lf 13557612686) (lf 13557612686)) (node (lf 68727597867093) (lf 828743699054886924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339626117) (lf 107214061027352) (lf 972875381952970802) (lf 99516339626117)) (node (lf 66524279136309) (lf 100061195714584) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 1116992771199991862) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153058410315055288) (lf 6979813388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270359) (lf 1116988376039227438) (lf 115455700910140) (lf 270359)) (node (lf 516155) (lf 7379508363183486566428) (lf 516155) (lf 516155)) (node (lf 139103053766861) (lf 9298276018015710412876) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 972878680487821348) (lf 2483101701)) (node (lf 1053944578863022218) (lf 900799095143333904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118760746287240) (lf 105558753935400) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846250155) (lf 6789167505832317108232) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957189) (lf 3539313) (lf 945847188192903206) (lf 1140957189)) (node (lf 33538930286613) (lf 85764591550488) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 8043645206227906461748) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 108856349065228) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 138551552344088) (lf 945857082320977976) (lf 14429642887)) (node (lf 66524279021593) (lf 963875879145439256) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 1135009369000935482) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 1062960569982205964) (lf 2072701) (lf 2072701))) (node (node (lf 855771900466610318) (lf 837769597188259894) (lf 9002902928456405270596) (lf 855771900466610318)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 105015708942348) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1098959680723976212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 945863679390810148) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 810727101253877776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5167996997) (lf 1135019264605519912) (lf 5167996997) (lf 5167996997)) (node (lf 138554371817676) (lf 882780298319200264) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 11745222791) (lf 3391869) (lf 7969822195638356869162) (lf 11745222791)) (node (lf 101167217918100) (lf 102258474024984) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133264076869) (lf 98963563380788) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 1062940778772611084) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 89620667564060) (lf 891813888269008952) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 117653516222488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 105560633147456) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 765693303332306964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 107214866645050) (lf 990899677141106756) (lf 319523)) (node (lf 125907571875973) (lf 7896125283639350624284) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 666607512983797768) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8117540251321749930004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 1098993765584617508) (lf 13745036271621)) (node (lf 12886327440) (lf 810727103401459728) (lf 12886327440) (lf 12886327440)) (node (lf 59929625468997) (lf 7527082325669036064814) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 8707773004689676255240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 8707809052178392956970) (lf 14161207443)) (node (lf 101717107859607) (lf 95665028186136) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788998) (lf 9150449851752004452406) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445950943288) (lf 1098976173398310924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 117660831105064) (lf 891820483057057852) (lf 51131384569877)) (node (lf 33539064504349) (lf 819740897712603164) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869901) (lf 1135017065582329928) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 8117315071340380995604) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120685952419553314) (lf 1117002669690388552) (lf 8707836095766389784658) (lf 88859811120685952419553314)) (node (lf 118210990497927) (lf 95663149137960) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 666607514057605128) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 990883183660941348) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 909824986230177828) (lf 1204359)) (node (lf 10920724715757726105608) (lf 119859854573658) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5973286921) (lf 100063074762792) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 74773770305544) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3211625) (lf 828753597881057318) (lf 1138699)) (node (lf 1482805) (lf 918813494458548240) (lf 1482805) (lf 1482805)) (node (lf 630857) (lf 819754093865517108) (lf 630857) (lf 630857)) (node (lf 68727329169461) (lf 945837291111350284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966046916740) (lf 107215269134360) (lf 1098976173398392882) (lf 98966046916740)) (node (lf 31339772715033) (lf 1135007169977434136) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882133) (lf 7527136375461634375738) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 945863679390810124) (lf 8389615675) (lf 8389615675))) (node (node (lf 188431) (lf 878301994975412276) (lf 1062968266563715132) (lf 188431)) (node (lf 1564859) (lf 810733702350274588) (lf 1564859) (lf 1564859)) (node (lf 138553297944780) (lf 1135024762163740756) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249018049) (lf 7969822183543728963604) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1098979471933243428) (lf 4630618117)) (node (lf 7315218469) (lf 981863889643962384) (lf 7315218469) (lf 7315218469)) (node (lf 12175328511995280900106) (lf 1116998268757737512) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389501035) (lf 765686710423339016) (lf 8389501035) (lf 8389501035))) (node (node (lf 5167489029) (lf 3277173) (lf 8707836071577133973542) (lf 5167489029)) (node (lf 64325255864341) (lf 864776894657298456) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970752647314) (lf 7527172400960118521908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 120952453365772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 878297595318222876) (lf 1062950674377441336) (lf 31337759285257)) (node (lf 136902151184567) (lf 918844280247222296) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221000) (lf 900825484228100160) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 1062964968028782604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346525) (lf 100066497560630) (lf 909834883848290372) (lf 4362346525)) (node (lf 1614019) (lf 864776895999770652) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 129749620351012) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 882786897804951572) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 1062957271447273508) (lf 10134560903)) (node (lf 16040452267) (lf 79170474672144) (lf 16040452267) (lf 16040452267)) (node (lf 51132458688581) (lf 136347495596072) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 74773770502152) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 3506557) (lf 9002839863767970807850) (lf 1140957193)) (node (lf 134152566751380) (lf 5637472280) (lf 134152566751380) (lf 134152566751380)) (node (lf 48933972254741) (lf 9150548929844295155764) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 882798990016725004) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 95668450738216) (lf 909828286778523704) (lf 14698127515)) (node (lf 138001260109979) (lf 138546787287064) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 9150566950839874437184) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 882786895388770324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1400995) (lf 107214866874426) (lf 1098986069003403332) (lf 1400995)) (node (lf 8412634141899923931268) (lf 9298077833243826683932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 801715503818178568) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 990873288862040084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 1098997064119549988) (lf 40133852274697)) (node (lf 32439284424723) (lf 9150395787665754980368) (lf 32439284424723) (lf 32439284424723)) (node (lf 121509793849541) (lf 864786791604420654) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 9002956938666584981512) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 8707854088174666743850) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 864790088797028376) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 900819988549009462) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 909828284765110284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 136350381572136) (lf 990899676335603772) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 918820090991149084) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 9150566955237920948296) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 765693304540315668) (lf 2023615) (lf 2023615))) (node (node (lf 127005875364007) (lf 112161125695564) (lf 9003002015344788996178) (lf 127005875364007)) (node (lf 1646665) (lf 837768490630152232) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 7748299118475156291592) (lf 16577781927) (lf 16577781927)) (node (lf 3522861) (lf 801734195516096548) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 909820588183601188) (lf 286725)) (node (lf 8486322024707295297670) (lf 117660831105108) (lf 8707854113463434182744) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 963869282075574312) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738601) (lf 747672307484622856) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 134148204068900) (lf 79791760605869319544422404)) (node (lf 100617462112403) (lf 837748701165731856) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960038027460) (lf 918829987132964910) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 990866691792273416) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 1116999919636250640) (lf 7231952437086679138354) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 98963563118616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 981884780365381686) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283577) (lf 1062950674377408524) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 87971467575444) (lf 878301994572759086) (lf 108858631045180) (lf 87971467575444)) (node (lf 8389140541) (lf 1116978477548240924) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 981896874993287244) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 801722101559345172) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1062947375842476068) (lf 1597579)) (node (lf 3959775243) (lf 702640708586242064) (lf 3959775243) (lf 3959775243)) (node (lf 119310502125705) (lf 918836583665713192) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 747672308961034248) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3285391) (lf 990883183661121574) (lf 11476787339)) (node (lf 33538661834789) (lf 981863889644453904) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583899665) (lf 837768492375031860) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028083) (lf 1098959680723648524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 10939432984) (lf 9002983983354093436978) (lf 3691192343)) (node (lf 66524816023605) (lf 963872580610506776) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106505241) (lf 9298023806540972556346) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980598971) (lf 1098986069003108364) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 107214463991860) (lf 129749620686908) (lf 1319055)) (node (lf 11806492703664705601592) (lf 9150404801462079504412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 761945) (lf 138546787516500) (lf 761945) (lf 761945)) (node (lf 3219847) (lf 891794094777925652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 118753161871396) (lf 13221568645)) (node (lf 7315365925) (lf 6641530507245635469328) (lf 7315365925) (lf 7315365925)) (node (lf 120410282221707) (lf 981894675969933352) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389501005) (lf 7231952413996934955016) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154239495) (lf 3424633) (lf 7231925411090868355114) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 981870486713761816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 918833285667848244) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 801731996492808204) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 837759151358033948) (lf 7969876246530466807864) (lf 84628054252200188107210772)) (node (lf 136352328261814) (lf 1135017065582231576) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776136) (lf 918839882737614912) (lf 16644776136) (lf 16644776136)) (node (lf 114852675792886373586534460) (lf 1098997064119549964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270353) (lf 100066497790006) (lf 945863680867319876) (lf 270353)) (node (lf 97926681115943860034904130) (lf 900805693018800156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 860288695306485802) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 7969903248337021779988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 1098987168514752548) (lf 11208417415)) (node (lf 131403384938639) (lf 1134986279256391696) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 119854284357672) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958119) (lf 7969876220142187741192) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 3539327) (lf 93465468174378) (lf 5570207763)) (node (lf 65424633258023) (lf 138546786926616) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 1135006070466281524) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 990885382684229644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373275) (lf 107214597963816) (lf 8117540271112959230008) (lf 14698373275)) (node (lf 1126004372998013082) (lf 1117012562409111576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126020867820241098) (lf 8043699260418551283784) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007727) (lf 81370840072212) (lf 1007727) (lf 1007727))) (node (node (lf 3557072901) (lf 1116999922857476160) (lf 1062958370959196230) (lf 3557072901)) (node (lf 12027664485213765386246) (lf 1134992876326518812) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 909801896485683208) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 9003074038853966594068) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 93465468026916) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 13087146068) (lf 9003074076237361938520) (lf 31338833174537)) (node (lf 5973286981) (lf 1135006070465789992) (lf 5973286981) (lf 5973286981)) (node (lf 66527500509225) (lf 74770817515528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110510650499205) (lf 3514795) (lf 765703203097755686) (lf 110510650499205)) (node (lf 102816619585683) (lf 864770300809052176) (lf 102816619585683) (lf 102816619585683)) (node (lf 16040681671) (lf 95665028497454) (lf 16040681671) (lf 16040681671)) (node (lf 9224480056519836713138) (lf 9003074032256896827400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 10939072536) (lf 882803388063383602) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 864791188308672536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068102) (lf 963870383332311094) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058410315284664) (lf 115454224334860) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120956816408724) (lf 107214061338670) (lf 1098989367538040892) (lf 120956816408724)) (node (lf 68723570810909) (lf 9150368772665060474908) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 9150548943038434689100) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056889) (lf 7969795161945964691476) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1089541) (lf 3408193) (lf 891813885987192868) (lf 1089541)) (node (lf 837765199679471754) (lf 819734300642705424) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 110514207752328) (lf 1135009369000722472) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943819) (lf 747672311913824264) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3457393) (lf 7748515307749944885286) (lf 13624500363)) (node (lf 64324987412517) (lf 9298140877041540218896) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 7527136372163099492404) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 101158828146700) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 119859854393368) (lf 882806686598266936) (lf 12282159251)) (node (lf 35737953443865) (lf 900825483422728216) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 9150503897146556252218) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 972888576092618764) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 1116999922052169780) (lf 7969885260326791331908) (lf 1564827)) (node (lf 12953526433) (lf 7527109337371195686940) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 1135043453861691504) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 990873288056471572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 134148203708452) (lf 2617319431)) (node (lf 1351139265865924620) (lf 8043483056850111528976) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 129207314768011) (lf 112155823800360) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135037413930598604) (lf 828737105206640648) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1187983) (lf 3187075) (lf 7231952432688632627242) (lf 1187983)) (node (lf 134702591025331) (lf 95660598951960) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 9298077846437966217268) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 945847186716147724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 107212853379100) (lf 9002893914660080746552) (lf 1269787)) (node (lf 67624059232307) (lf 112157702848536) (lf 67624059232307) (lf 67624059232307)) (node (lf 12765561280206010400794) (lf 9298077853035035983936) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304224719085) (lf 134148204068876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329809) (lf 864793393975787578) (lf 972885278631592004) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 9150485866255372320796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 107764957872188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 945837292588253204) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3359063) (lf 990907372917112868) (lf 1122313)) (node (lf 1573038) (lf 7084360451406527102992) (lf 1573038) (lf 1573038)) (node (lf 7315628109) (lf 138546787516456) (lf 7315628109) (lf 7315628109)) (node (lf 7584211053) (lf 7969885227341442498568) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 107212047712272) (lf 891806191687614506) (lf 12013707411)) (node (lf 101717107957927) (lf 918829986595848216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7527136373262611120182) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 828760191729549324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143888187405) (lf 109964249595944) (lf 990893080071340088) (lf 18143888187405)) (node (lf 35738222026781) (lf 1135043453861691416) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126020317460381850) (lf 981894675970031688) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 30239321546759) (lf 963880284506996808) (lf 8707854105766852788298) (lf 30239321546759)) (node (lf 15503794375) (lf 1134992876326748188) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 74773770108936) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 91263491948580) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 97860561813540) (lf 1335429)) (node (lf 57728185999397) (lf 981902379597906006) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 918834384642424872) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 945830694041714696) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960357789828) (lf 3260771) (lf 7453313359374526644262) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 900799097828081680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973564558) (lf 7084369478396991160372) (lf 15973564558) (lf 15973564558)) (node (lf 68727597867061) (lf 81367887151116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733704834072708) (lf 107214597963800) (lf 990889780730888242) (lf 810733704834072708)) (node (lf 35737953558569) (lf 963870381587218456) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108003719927611542) (lf 1135007169977909302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410180837560) (lf 129749620326412) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 221207) (lf 1135002774548742190) (lf 1098993765584617532) (lf 221207)) (node (lf 516151) (lf 7527082315773431414812) (lf 516151) (lf 516151)) (node (lf 121510733389981) (lf 981902372551442516) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056833) (lf 828743699323617300) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 990893079265738788) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 918813493921251344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 963875879145439272) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 765686707470549000) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 3178869) (lf 8707809049979369701414) (lf 1946296333)) (node (lf 64325524332597) (lf 783712100156669976) (lf 64325524332597) (lf 64325524332597)) (node (lf 1089990970954113218) (lf 864790092018352180) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513076) (lf 111055640756236) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 89620666974236) (lf 972878680487854136) (lf 14429905047)) (node (lf 94300641436780481642561560) (lf 105560632983576) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901657) (lf 1116994970223247418) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 972892974139195404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 878304194132918326) (lf 7748542345840383574084) (lf 1318945)) (node (lf 581699) (lf 9297996768450533867548) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 105014500835364) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 972885277557686308) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 837748699420753936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241755211) (lf 117653516222504) (lf 6241755211) (lf 6241755211)) (node (lf 1135037413930598604) (lf 891787497708158984) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171591) (lf 3416479) (lf 8117396148228301717546) (lf 1171591)) (node (lf 134152768102578) (lf 105557411561496) (lf 134152768102578) (lf 134152768102578)) (node (lf 64327672078421) (lf 1116991671688134708) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 1098969576328445964) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 9002902921859335503928) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 119852807913496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 1116998268757901376) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 801722100888141844) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 352291) (lf 963877535123947578) (lf 8707854102468317904964) (lf 352291)) (node (lf 125907840311429) (lf 8043699236229295472668) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 74769206706184) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 972858890352525332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541129293829) (lf 3539287) (lf 990910671452045348) (lf 22541129293829)) (node (lf 1573008) (lf 7896017190651223769104) (lf 1573008) (lf 1573008)) (node (lf 51132458639373) (lf 810743596075876398) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 7969939270536971042824) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 878304191582781456) (lf 8117540263416377835562) (lf 12013756563)) (node (lf 135802102669479) (lf 1116988373152940056) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617969311018801217558) (lf 9298023804341949300790) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445950812216) (lf 101159096745996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 119857706909736) (lf 909834881834975292) (lf 51131384569869)) (node (lf 68723570860085) (lf 837755296490520604) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 9150548940839411433544) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 747678908983590932) (lf 2056431) (lf 2056431))) (node (node (lf 88859811084653856798556166) (lf 1117002671837872200) (lf 9002984000946279481426) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 95665028186152) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 6567707497755597504520) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 91266444738596) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 945853783786012708) (lf 1335431)) (node (lf 10920940896786378440740) (lf 1135026965952036954) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047028745) (lf 1116992771199516712) (lf 7047028745) (lf 7047028745)) (node (lf 7315742795) (lf 1062924286098178056) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3260777) (lf 8707691956389057855526) (lf 2885787659)) (node (lf 33538930286643) (lf 7896125277042280857616) (lf 33538930286643) (lf 33538930286643)) (node (lf 925773) (lf 7896026217641687826484) (lf 925773) (lf 925773)) (node (lf 112434676557187077582389332) (lf 972858889278226444) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 810733704834072708) (lf 109962102112280) (lf 9002893911361545863218) (lf 810733704834072708)) (node (lf 66524279136297) (lf 864793387331960856) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106603545) (lf 864793388674187322) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255135803) (lf 972885277557686284) (lf 8255135803) (lf 8255135803))) (node (node (lf 516111) (lf 837768497676632116) (lf 1098997064119550012) (lf 516111)) (node (lf 1564855) (lf 9150395794262824747036) (lf 1564855) (lf 1564855)) (node (lf 121510666272924) (lf 119854284357716) (lf 121510666272924) (lf 121510666272924)) (node (lf 141304157634752) (lf 8117396136133673811988) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 107756703416356) (lf 2483200005)) (node (lf 4093992973) (lf 79172353589264) (lf 4093992973) (lf 4093992973)) (node (lf 14698520779) (lf 1135012667535654952) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 8707628889501600137224) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167620109) (lf 3309941) (lf 990883184466690086) (lf 5167620109)) (node (lf 33538661720085) (lf 900805692213133336) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 900818887158333492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982748852) (lf 6979616780) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 48929945329673) (lf 810737553593761820) (lf 1098979471933276216) (lf 48929945329673)) (node (lf 136902151184565) (lf 109956800512024) (lf 136902151184565) (lf 136902151184565)) (node (lf 14564376776) (lf 7896107289032050409536) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419804) (lf 1098993765584617484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270365) (lf 107214598209590) (lf 8707773037675025088580) (lf 270365)) (node (lf 1630403) (lf 864776897878818844) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8707745989688981749780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 1098986069003108388) (lf 11208302727)) (node (lf 11745419407) (lf 963849490866176016) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 138546787287080) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 1062924286098374664) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3539325) (lf 882798990016872490) (lf 9731956873)) (node (lf 134152768102548) (lf 117653515862040) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327403610133) (lf 981883682330198068) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 891806189405683724) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 107214061027368) (lf 9002920936257845018680) (lf 12550627475)) (node (lf 138001260044443) (lf 117655261069336) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 1116998268758130752) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054703836) (lf 891794094777729044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1466531) (lf 1116994973108994106) (lf 9003074065242245660740) (lf 1466531)) (node (lf 1026930679425286276) (lf 963856087936303132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 828737101985054728) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 8707854076080038838292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 120953259130916) (lf 40134926016521)) (node (lf 63225878470707) (lf 9297969740255699828752) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886871749) (lf 7527172397661583638574) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 8117540244724680163336) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 107212048072720) (lf 9003001993354556440618) (lf 1220629)) (node (lf 135801968418967) (lf 900818886352863256) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 9150485880549023481910) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 945857082320945164) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663780156267462668) (lf 138549404860456) (lf 107759119401020) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 85767544438812) (lf 4362575925) (lf 4362575925)) (node (lf 51133398229021) (lf 9298140907827865796680) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 765693307493105684) (lf 1958079) (lf 1958079))) (node (node (lf 819750800901554310) (lf 1135019269370642508) (lf 1062964968028962898) (lf 819750800901554310)) (node (lf 4899528773) (lf 864790088797028392) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 8117233999950018412552) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 828755793682972708) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p36222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cee3c79331095e21e443d88e311ae2214438933725854ce60a89331095e21e443d88e311ae1f4c438817b266f065427c53358f1e14b42c39325037e22440bd87db90721f6a999c17b049605e2988c1c926214cc60aa871f265f12bc2a8532d8e4e0d8a978d2f120aa3d74266905887bf011c1ef4f739ee642940b88ed09faf473c7eb84e324094cae0ab802ca65306fc2c3878f25861bcc993c889118f23244635325837e161c2d45323a6464c9456b831b15a54c96199832118254c8e19a831f06622c3a990d321264605d40bb8dd4a64737fc0b88deca64337e46f081731cb54c7e02f931d808a024298dc25904614c66565837916554c267e091d3098e472a85ccfe123b213448fe44bb8d1a12ea67accf526113de67bc90b909a242ca98bcfb5232e13448c144bb81f612ea98acb3906da2caa989cf0f1d2e134478553118f2e16a494f923ca61f054c257854ea61b0f0431b85cea6171704010820486cb0e741b243e188fa0f8267accf5065e0c6460f4cf5987a0c7467a530996362b9418b8b38a60f03c425e5305803200840485303a5f24bea980c04502324bfe00e8090a5fb0a6c016822b02c60d9a97dc05f04094be62fe85f90f010a060ec8280a5ef0f0c07884baa5eb1c9c1b252f3a2f210a48c84e7fa5e639e42638e7ea5e713642668e76a5e34bc47b084c91ec94bc627184d120dd4bbe3cd83b2a5db0f0c25d52eb96220c5c59752e991421eee44187baa5cf011404b5263861204cc04b47ffa4c61ffa972c0c504ad4b8e0e5859b25bd0d9e1ce8366a5c30e743938366a5bf056c0c652dd8c6e02bc11a52db8f0a1a5c3a152d98bae185a8f1c6690cca173a1e4c3b5079146be54980b7178911d623a91cf081a46ba23ac4190806478a231c47508c63c8422f8f4888c711d4231845d1e494b5e20c85d70799118e23184759e6a3cc423a8f1aa47711c4236845b23753dee71a8f7b027e4352650d23b25ae4b6464b833319414b6618c832119714b5e91d8b0915f20c6c57e52d58eea1db438a52d38f0e1d0a968c46508c2475a967c39d0cfe1a0c1b148439106210a3e3c8830f8d4b3642287c990561f22744ce791d12133c73452cb8b7a16fc39952438bfe490a964c77707da124a963c10b02f54b163bc87770eea07f418581b104d14b0e29685a8a58315e457052bf8f361d7295ec8d511ae22aa1d5c789072607241c383aaa5770ed423585dd07954ae695487990f014ade09f84df021d20264678808a56b033c07142eb872e0baa959c7b710794ac628d852516914a761c9929ca55f00dc1e5420383b601ac1308202a55b146c2928b5c8367238c3ff41a9835206cc07152ab910e1f5646b87d4a5371b2494d52a98e461c842e752a783b6080a921c1db24854a9639285990eb94a8e0a98552a4d3036493452a18c56194a94fc835111b223c446529d83920eb294dc39703da198412b819d05d94a6638f815506a94a5e1ce87310f014a5634680fb052d064633e85cf0da61aea0c7c18f03460642949c2b109ce03940884cef865e0c7467752918bb207a2947c5f500b20faa946c0850fca1ede46887b68e2f074c3f1883b113607a41e6869b0c2d1c4e38b876f0e254a2e0a3928990de238c3e552878f4620ea942cf01206a091489b52838e72139435148a59186229239dc73b0d451eae3d588bd0d454a063708137060d49fe208916890a7214c467883aa4fb134c0738110a4f71b8409b8512a4f306fc0d085a90fba238c442527782221f9c3e2c8a70f8949d609486c702961bec939c7cf111e232a090c62d0b9e009c11a411b872e049c36482ed0df6204c47188c48137048400a811a8133026c0088098a4e311643f8526f822e49b607680eb036949ae28686e2a4bf185c3f6d25f0fd91ebe3d7925aa4d319ac24b52558cd6126a3b0c24120190f6e1de83da8ebf1d7c3b68760a467077c16892328fe3002400192548f671ecc3f852678fde213e441884ea4cb0964138526391c622a2930c8cf10a5211e1de83e08f471e8c4235257800e00141559256a4bf233c44d5251877a494208fc023023d1ebe42786170f5e228292ec84910a9218e3d58862a4b7002400092598be20fa244ec48307c11e9e3d3889ca4af0d3433c828290931e9c42452558c3e10f2929c3bd07bd49462f583e0a49f1e3437b524d919e1fb2925c5f30c2d196609881350059195632c85b50ca94926099812f0059491e392924582ba15aa921c06b0409490621f8496833f067c0cc871d06ae1d1491fc81f11c6234a91ec39307551afe16680ef052d1ae635f85b70d7148ee91d923d065a0c54587523da47633d41898b38a4770c9c1878325163548e6297852d0a362d82690c37f246e0dcc2b98d20a46f0dcc68f5235a46a130426a9144a46b451c2649160a46703bc3418296a46306940d5818c9b1f2d442928d8ea45f05640ae8450a45b1dc41df83c1093548ae3b99229830606140da5223834e06b40c65221883645fa90fd2212446487a913cef11d620abc78c5223a446413c150911ca443488415b829f056640a2912c7730eda056c1b25223854a0aec80b521fa43e488691082ab05824052910d03d054e443290fd02b220a0abc89f521d89522a4a90dc4a1152d486626184d51f99485e90b9219006200d47485219a42e37d401d8dd4a42f00cc01c803f1bad) (ReplayFast.packedGroup 6 0x33943c481cf173e127c2518ccd1986033c95a8b090722190c66e8ce1087e335c04d84950a5e041c2138faca7e329f42548ce4a7df490c21953ed808a04729f5c5b50b861aea9f4c87311114f9e3918234a7cb041c0bc53e390f6221a9f0d23d02fa1f6441a53dfa7520f329ddc15127754f760ab815900594eee1be93baa7b70cbc58453d9824e052a9ebc15d03194f56857818b27a71a0497b53d1836a0bec13453cf82b64b829e6d35f02994f2e2f586baa7931dbc3ba875c8db31b643c046878d0e1e029e3c1cd25bd4f1630b93c38f4e1f929c8c38927214f063bd8268a77f1ddc1b353bd82a24eee38e8356a77318b411853b78bd6494a9dad23d27671d149d8c8a7105d4ebe1118356a75b1c949d5c15d27054ea63f58844a74f4ce40a553a5a4920c229d1c7310add4e86367812d09f54e7e21b848a91bf1d143edc7db11bd4e760aa871f06ad4e6e772824921f54e660aa8552a72f017c95353958bd20f629c9c12902954e463c5923ca71f05742b6538d8bfe0fea9c5c1ad01c54e260a98581270f1c6c2a95385905623729c1c43f0ad94e062978b08a6ff110c058537d887e49a20ccc8a90366207c0cc8254a6f71c743a2819f11a606cc12a537982ce1cc42b64cdd837e16340a9871b0e8a2374446882b0b52154c292843719ba4dde1f6849490ff0fb424c877b0a291f460a287d110fd4dd60de93738f2a48f29b8c7fb10654dbe3cb923ca6db49a4138536ba55605f29b4c15102f94d662c38cd6a67720dc45a53398f9e20d20ccc19906ad4ca60a9871b265d4c8e38d8550a63716a43a29309914e221a941c12925054c0e2468489087e168297ec89511094b9602d805d03691eb63d687dea5af17849ac52d1913216c2961c3ed0a294ade38d92a2a55f1e2494dc58d0b514a4e4148890a52303ec3468298a5071f340a5527583be4bf238bc5e10e2d099e1d08266a4c715f499c52598d8e4cea67ac39f24c5239e0ed930291cb0c7c94d48e38a5249d2470c52d2651235e975930891ab00cc95b48d18f1e4b0a08dc321023504860ee8120919f176c94148c988ce4b42461c03725ad22f60ed931a87c30f041f048b187324b92447d32319e9220e1da92ae90fb0edc92c483983a64a421d6c04125250e4e1c983ac84ab0e6412a43eb876e0faa176c39705d907e60ea81f883eb07540fa41f783aa07da12bc39904ad10f61dc843c85d30e5c1744353872a0d4a129c39904a507a60e981e88507076414143a987260ea21d3c393074d0e961c983a487970ed41e543c7876a0f1a1e7c3b5079d12c61dd84b087cf0edc1f343e9876e0fa241bc839106d20a641c8828903720e440d48079072201a3fec8390ff91fde41c87f68fa320e43e841a1911e0682436c88f10d91f6644787d89057223c43e47cf911e1f3a007c82b001d1fae41587ea8f8720ac3e147bd90561ef2406c82b10191eb644187ac8f83220c3e0486591062192457c8b1115d201645888048ff722c43fd486b919221aa408c8c9102121ce4648872914f235c46a487b91ae21ea434c8d710d1208646b88208ff3235c3fc489591c622523d8c8e30f6121e6471887890df238c437481f91c6207a409c8e31025226645388bc9103230c440485d9186217242bc8c310ad1efe46187be90b7234442d481d91a220723f0c8cf0fc11e8646787a090bf233c42f476b91ce1daa44bc8e50ed52256470876a8b63225c2d84893912a16c23f0c8930b611f7e44c85b083431f840d047dd8fbe06823d8c7dd0341003e3d8800e8f5b1eb400747a98f52003a3d2c7a5001d1e863d0800ea6cf123422853658092211a1aac39506a90d5e1ca835688770ee421d44b3877612ca90cc4dd24314d560ee9354913b0ef444e534b83924d2a996c39d26590f7e1de83dea5df0e6c97752fb83b64bea986c1dd26194bd61ce92f4a60f0f0c983530b8f2e4a7294cc39525314a3e1db928ea48f16649234269874209a2117c1dd045d08ce0ee82328463077411843dd877a0f721ecc3bd07b11afe0ef86be860b0e7c1824309873e0c22185c39f061512de1e184b686d30e741b44363873a0d8a1b0c39d06c108160ed82048403076c100420783b6081a11ac1dd04690a4e0ef8292852f077c14b44bf878612fa25cc3c3097107fe0ed81fe87f70efc1fd4303873e0c0a183c39f060d0a6e0ef829a852b077c14a429983be0a6211bc1dd046d11461e08450897b0f0c25e43b387360eca917c3c1245d4b760ee92dc8b9b1734985529583be4a52940c39f25014d8e0249250a6c3051c9afc8890f9b23243e642038bfe080a3fac8c90fe921d64478874902b232440a535d9ef21a829adc15b030d4d663509357879a3de642188be9ee33dc47bc535584b6029c119535383661fca44ec5e911394d4602f806b0861099e3c08267036903560ef87270e420a6a068c0d501a200b29a7d2ab26490f361da83cca69b170401092a6a6971e5c2d453498976150497553458f2e14bc2c38107264a4aac9a252eba5d6131426f84db1f6d4bae97584d3099e3ee2975cfcb09ce470a676cced25d62b6418c8c14a5d70cbc97550af8e4a16643ad4ced965e33b418e8c3089770f0c25d4f71a6923dc427390aea693134c2678f6ea68f0e142c39310a68b06f41b7934382a205ea9a0c4d323894cfe27384d3238d4cf60b280c90369)) (q (ReplayFast.packedGroup 6 0x39c1dd87a1001e22dc43394e2919f092446782c32095233e1248e1d0cee039ca7084b110ce217c3e488b724fa1a8c467816b0e6a169483f54e1849213bc1fd94e120c5538e25886a109de1b942a14fe39fc63d9c1248ea2a9c311cca6fc4071ac9537628c84ad29ba0fec277927b29c6538474594df2429538e7a78def29bf04fca6f54e1a9c204fc1248e1ca9c3537c1249086a9bf039c33b84b110ce1f24087829d05620b1414b9024a9bb537479490630492479aa6ed4df08165372a6fcb3f027e53767458e1d049237baa6dc6b30eb1511e05680af06cd505637094469bc700ec01a8de28f5b0b44a0a43ad8aaa4c1a0f8c89905060eb41be86a283df07540f781f10f594f860de93e0a9b3089c11487aca9af03a433d84b2a9ab1d542f386bca9a71c2435c54d1906e2332051c8cd106e0e4a029c1d50146014c00754cf81e20462a66c5b52997170c35a54c98f662112a63c37d1a3d1cee26986770e7553162db85c30cad530e02883e89b6f02149748614835336dca3681a904d9497692e843ca9831a0497654bf83d24ea41e554bd8b8608daa5dc2bb03d11f7e42787dea973086c01b8845107a1ef43d3808706424b62a5bc5bd0cad52d62d985bd0ca552ce077829aa96349cc0a354af8bce1d5435a5471a8e22feaa40c043290207a2a56c6ed13591ade2e186b6a957004400e811ca9031f943d39480a7bf4f7c0f454a9873a0e7c1d081ff003a0a6c2df8200a94f0e741d0943f8c6e02bc11b4cc39986185a9e1d3c30c29363e6c7943f169552961cf839b111d528e312843c9b1f13bc2918d8ea943218c42653c58bb24f1441c47a590921e92a4fca2f063628ca059c7e30fd21e843e380b3022152762ff806b040d526e2f48846a93310941ef426d87420e6c13654978dca151aa4ac06107f534d61b783891a69370e37584df0d4136de6db8dc2a9271a0435a549181f61a3414d4dbf8c56193a1eec04707b936de6db8247047236fa6e2cd5f064233ca403c66104a6201c3b54dbf9b8a36fca47c39d07424ee2a46c683052932ae1b78caaa9171d5435c548997262e441b88ba086871b941a154878bd2120c1ec5485881a17c402883eaa90717ac1ef5481880217c496c547f89fa4bdaa3ec67b01d212c2a3dc0f1023951e62f5947788520f7aa3ac6790d4151ce3409306a8e351c418b831d15f951c6568831917fd51be1cf839b068151b61cf83a128d7017c0ff54598a525162a34c3950e3a2252343c68b0d0d519e38e87448aa7053c2a9546583960632a31c41525b151860b387310ad54ffe3c493fea8bf0324065802ca8bb054438e8354a8b71b3c09682eca77b0e4411193bca8b304a436384f8a8af09e434882dca8ab163462f54538bca0f3246fc37d11bd514640d8890a89f49240168287060d51360df81530af24dae9b585a899af06fc66b54418642049c36482ec8237182c08d5437a86e2d6c2958b449aef51046bb544ba5ba07742b780ab02c208d42e2802ca88314d4a2054498c861d1aa23c1370a2d51162bb8acca88707140a54d77a88635dc29b8b40a887148c2928b44a88314cc2908b60a3df1b1c37b51bb88c623248dd847923dd50fe29b8d8e81f303e407a81b4a3d747ac7a2846123a150f6a1e85890b1a2b02a1ecb530b162b32a1dc18d25be056411a54398a6a14bc6b954378a6614b459f54358b12162c2c18be69faf182c7eb52d38e3615ec969543383860e0c3c58325075150c61ce815b036950be0ad8366888b0574222856ca85b16142979310a8571e4c321871b0aee1d129fbc2330cc64fdaa14c66b01b21262a13cf790d3d50960ac937f81a64dfaa11c29d280a487aa10c04902394dbe0e4822306da1c7c0aa936f06ae2086410882ea82f505c6c94b9f973e0f2aa0fc62d046550760e4936ea8371c7c9cc53ad8b2a4eb2a0bc49f094635aa551d4171562127c551541982b64bd2a0bc4a10952364aa0ac6830d75504e0d6935506cd335e0a8871f0af20d5c66b817ca823179c35b540f809e07e2a06c71b0e89502e66b817aa81316342c48bdaa80f011404954018b0a0714a00540581de0a4aa01c1370a29500629793ff8b524c243a153f184464dea9c0c3c3078215a2672c43f19c94cae3ee814a99d305840da4ce58eda1dc4670c56d035a125a66bc7d9104d237e0a8871d11be05f23eec7cd0fb933360d6856c99871e9c4494cb98f8621125cfc61716131e9c41e49af819e072c95a818f2462063402281af02b226ba53ec52f269526be24c81b507e24caa4d6cce5095229f45cf81cb161226bc4d684a3198632a695a818f031a011404693dc96132c24666849f19c930369d38392961315c45cf859b19d233849f88ce5173e072c3c48cd70946330c0679381256a023c58481c50b52224441b8c0d19720e6c1bd8ca902b6061c9fed26d02394a7602292e5005933865cf859b19d2165c670871b19ae15c494e8ce4a7f7467c7d684e722f54d669728090a53b1e249c08b090c86071498d4cdda61216a25cfcb9f26b2337465c879725394fe602383daa7b71f344188392a53b335c5cf8cdd197206f49c085a9112220dc606d29d27b630329fbc637092d4e0e3929382a7eb0fc424a53f38caa02fc78b4cdda7e233940e78b9f0f264ad40378b0919ba33a4977830d19ae4f360df852f020e4f349924cdda7e2) (q (ReplayFast.packedGroup 6 0x6222b5c15d096a165c2b555298b2e12f2032c065036946ce25284a3093a2a82890d1211aea14bc5a351218a5614d45ae4e719ce23e3c1538f629ce30afc15490209cc744847318e71080a39aa731ce632243104c8d94e639ce2398a7c5cf8b055e0ab47e24f8b9f160b148905527aa4e44ac1628f90aa4f0abc1568fe4a367107c20391b29ce310441ff8e70aa4b0b340c555238d0e0a62a85c0cf03694ed60e18146925b076c1df85ff255124ae2bc85a8910324ac49685ce90c3148ca85459388ba152c9da859311022182a90c52f0b0e3f52a8fd51f2a4232c40828b32aa43042c0838afcaa3f2af45c9810917790b2613d82c8aa3b198c2e7551b8d061ad2a8cc0ad0aba1142a8bc7710eee1d5aa8ac7990e19544e0e592b4aa2307341d9550d82a65432a87c1bf02f554360df817caa171e3c8f7550989e251f293bc03f24ee07a2a83c86f118954163c7944caa0719c46cc550195be146c56e54ff808e52daa7ec21903d153ee41f88a50c9153e692687b4a7bf010c9ef44398992117421c489f8a4614dc58246138d42227c30954f791361842a7ac7a3251d53ce1928dad828e4ce41d44bef9b5a2fba96cc02300260462584cb0925b153c639c869ea8c71054a318b09079536b62bc8daca9df0a7404d54ed81d20a0aa75c04525fe0472a74c419110507de2f9804f042607daa5cc4192971539e2f38650a9cb18b411a54e38d060b44a6a54e183921e5c1c9929f26952f966d0857917c9535e2bc8bce8fbb1f740a254c3808a52de02f8096a88b03bc14c53b58a96535a9c6c68301de0b4414c538b8de6231c44b5365986a0c6460c52cd80b217d41f447a98f52215c059527d838a1e3c2d493270df5481e9b085a891c70cd447147ab8f5621028f8c5b3296d479e24190618bd24d927f1c68305313a3e23b83ce96d303bc08e486790ce15e42c68b689ceb1a0c35e47bfa59a04323dcc7bf0f71238636488e0913f226444f4e738c5a19420f8c0f10971039633c80e5079a20ec422884110121f240f84e3f858a07a26fbc7890e8d37565f3857717c1370e398816706cd36f61c4837d163d2b1e3c5871b27692356035938c9183161434a88d1264e1bda433d445158d202e58486148fcf03e497647c783464e2a3e2c05903ed1e8611d8e3e8e771cec15782b11be91cee6fb82c51c1518f62e182348b63152c259886110ae10ea2d1c7250acd10e62a58d8687cb18b432943d784b2507a1eac537169105b611985bd254d043e31b845080a7011c02485eb0bd20f5c1ea8053021e134c0b68f5109a63b0c1ddc2471e3105b608784d302da4224125904e82db043c2698249048a46aa087c16d021e09241258f5a850316740ae85a4833f16742d2816f82ba15ba09dc5470daa14fa039c7990a8d014e21c805300e604ec0b6cea51d22091c74b413b9fc6043e7b482451f6502ce050861f016501ce7018df504923752029c5b50ba216cc017801300223a3c02980731c3e375c39d8e0e80e719dc07383bb03a60b140398df1021e12c425984ef0a920fec2288de51bce17c430f854b0b6237b444c87c50d4649f439a816b0b45043e16281d310ce218c42f87eb116e20e435186a10c0618f42d84073858a19dc039886710be1f243f588b724fa20e4350860f017e3592039c2490cee039c25884b309de15241fd84511ce639d427880a11d061e841f2845b1ac9014e33b80e70ba223040398053058a08640f487e30fd21f9c42f87c7113212c425988d524fa1a8c35084ef0a9205ac0b987350dca150c2d18249240d014e2da85d10b663f8c33b80e7077636f481382b110160a0414191e7117e1a8c6e186a10f0a1c7437286e720c2219c3e4927d021e05c40b7816d02e604ec3a288d911ba20540d0819f00a61bb417651e78cee039c4278865096213bc1fd906520d317c420694c2901719dc073880b10121f1c43288b711aa1a84372906080e717442d9807323ce086c1098fe32076538c7fc473b85861cec0b888bf0f8e49f2830c67701ce12c425984ef0a920fec228854320f641a48308467081a3592039c0e70776074c162821900e5230633b80e723e2230410c81e90fc61fa43f3885f0f8e226425884b311aa49f435186a109de15240b587350b021b942d185431e8123068f88ec129c22302a71c2ef04092306460873b1d615386760867723e2039c3e488d51d763ac439d88b710be12c4277853ea9bf1c9c3ac54dd8be6503a8f8c2c505863ac2747ce8f23e237ca90ac5f1081a185a8f8cec30432479e20f8c429d1f039c2e8802f0776479c8448e8f043247c415f91aaa3e342240e98e8f00e701cc0f451e79fc609247104fe388e6107c6b240b388ce10f2039c7e90f8e043c0598073188502ce0598c4e887316dc2d9802f002a00447f194dd0872485484382491e9d10e621c920b119f41e41248f428873039c2da85d10b6600bc0098011087242147458f4d058a233c43387c90fd6043c93e81e9017e538a467c67701ce00bc0098011096212cc277854907f611448f391f100a202843d044398cee039c2da85d10b66233c75f8def058a53843d094e5096212cc277854907f611447948f330872537aa72c2c510ce217c3e487eb116e043c0f486a30c8e538e0408d64a9c3039c0288f2907f613bc25888670f921fac087807103d11e8616281d30cee) (ReplayFast.packedGroup 6 0x4a12498c9f50a6a24c2ad0c1c52b41596e1df96509a6334c45ee8371175d34c6adf836f1a6159662f4842eacaf3c448c5846122f5595627e842ea04f3da41589026aca71a0c14b56518782593e0678494ac9b15e46ae4f93855e3e4aae2cb1906362cda6e2d5c51b89343e36386c91a1d105e0e481bf038a2af220ac417082a108472a4417a2fe105c72e4d619ac20e3c5df564ba33645ec20c8e58ac9318c411b56478af2161c6b7564580460a62886c2a92219590e89f8f9705624412b20c10b16b533ee094812719f557d6b0095f487030dac1c08383176d58fe2ee9550ac7b18c4119563b8b16313ab1cc0ab036958de2918b54ac6b0a1497a963383560c1ab18c4191bd5576e19095daab2b041c2c787890a5e5652a00c71d06f6500297ed2fd12554b6e34b878f25b549e62bc815324f158be1e19461143d58b63188230a9631b1c09494b10df5576e3c295daac5704140848ba4abb706e429881070d2a576ab14cb732c4f041c602554f8852121299ac28d2a9d26e60839334923b247419089b8ac4b54b440c8813111a1f3c46288d1028e139437b56178f12585ab11cdc30b3d4a7e2c2929eabb7049c36495daac430c944d64133860e0c1409992a6a9e30d8ca788364ac3f058c119561d8f1204142c69594ac37049cafc561982a20dd49635617838a14bc0848585240d58560e288c0ac27189c328561182b60a141b2560f83b6077c1825595837216a444488870f9a1f54aca8146a5b74b6c2d4560d8eee1dc43ac560b8efe060c08a945f0369502ea2e837d02a2502ab04c6270ca55476333951cac0f0a341b24fbf9fa2130c7df56058efe580e93681189b5b0c940e18105070236b2b00c3c3077e143aaffc1df07861a342e755fd85120c1aafdc2c320f957e629781c5020e4d8499255f78e3e05542a855f58cb2145237ec6810d751be637e87630df157ce2ca856cabe31a6c34b8c5eabdf07b47b852db9112221c46388a70dee1d9496d41318a2a04c428755ed814e08caaf5d2ed0add333e6ca869b199d57a60848b7ea5134a24a2155e78d2a1a5c58147db8fb605eaaf2c69d1359578e34b86951809337666e9466a53f0e0c94f55e1826e4cf2aefc589038a574aaeec59b0eb905fe083817ea71f16649c755dba9621bda3a3c78f071a191c34b85890e8d57661429280abaf04dc18555d583721e142c685372ba733746fb412d825a13e2ae6d5d32b9a2e72ae9c105020e3352ae6c10917c5498e08392629837049c0948c1aaaeb0cf438755278f1e31b2833d52720ce57348434181830255d2ae8c8a71bed573e0308494ab9b0ac41629024ab970ffc82d55c98f1216142d455c7895e13e2ae2c33306323452ae1c1cb2a155706944814aab7f16341c4929e826304c425e55bd850a4bd29b4c0bf0b164da2addc28525ea56e60d5830aab6f049ca965369837e0de49b455b58ada159c0b092ecab671b1c27d55b1824e051a833d5271ecd3e2e7c59066a5a34b443515597ab2e1f2aad7c5251b3156b602183ceab5749b409c55a986b206d2ad3c6c906421beaad2c0f7036949ce939814aab47059c0af84bcab4314dc3c7814b24e61bdaacfc1370611567602181e8ab3700740495599806a00ec6f847c58bea1f12acbc81305d9536e43d882e8e7703e425e41818e7638141568e4282ff05fc0c98180829b1ddc3b894da829305340ca8148ab2b065c0bd5593895a13aaac8d5912b2628b418a8a2eab270c841968a6aab232a144d683131481563e19a8b36ab1b019c102558b95c630ec18c8c1ca0cf419c7af82b120355626948830aab0f2b640828b7aab0b2b8c2978c5aaa97552c82e846d1d81560e6c486431b1956062ca8756916b22d420e840f1c2122d670c841320ad1ff63fe88b4aae355c45b5852f1b4955fe59c852f1aad55f60b38368aaf701ac95355798e120d22aafc0672abd3156321864518a955de02795508fdb17cc0fb87ed0c2955d639d8e20aae71a6c08485311fb555c629b852d16b155be36488c0aadb01a428283faa87314d429b8d80a86f50e4a1b556b8f6a0212a82c5372a092a360848a8caad31e1434b86f6aacf08ccab2c0130036025aab1c7090bd9558602f805d0615557e17a8204aabb14a49c9555b80663842945d28b09f555660778296a53f4d2c94f953aa5fb1c7c97e55578e12151aaaac6c90df5554e1668186aaa300dc04292b3a566220aaa7c15b06c922b646388acaa9b210ca74554b88d611cc759554981e60a5aaa3c0370832013c0fb94f9a9f20212aa2c1cb030d550e628864718dd202e40583caaa8330fc1c88b78aa7f006c11954f1815608ca38bc3b50e2d518e2eb94628b2713242c945db8bb653c2460c785118152062eb9480a8931e1ca2454018f12500292cc52324b1239ea3688e6925706fc495550d8af25432a7ec5d929f93a3e01e8e8ea87314dca1c53298afa4ca2987c57d261d54e62f29538aa7b0e149ba54dd842653726f1c0431bc551761be945c888b165c2225391837a4e429c1c59527054eae2cb93aa91870ed4461553b8f2e0e9aa9cc043079554de202841120a153a62eb94e8aa6b15542284a7d8ae629f2654c1cb195154ce22180d3092954c6030842725cd500e3709402aa5f1a0c16786ba918314b4460552d8d920baa2b5c7290ad511d623a8e6f07fe399aa95c1ab034a)))) (q (q (ReplayFast.packedGroup 6 0x80299dd33b123956bead78b590a362d7aad7c52f2b5d33ce679831d166d5cfe6188c4b06662b62b9ec28526595cee91c973995ba14dc62e5737a82a1502b9ac52d268d5cce1228eeaae63176420680511421305e56d8c330632305a718ce3120765cc470f4e31ae665cc41048e30ae673944105909eae6308541078ff8a1b740ec783823b21b55cbe7408e2b041a3862b78cec1047e4042b58c7770ee25ac2b5cc24304964002b58c6312c5a5ac4b0f56b3ade25ae29cdd39b2d655bc612182491c11498e22c847308d63c6a87dd0fb1e8a08ec83d4d0f98da2e146158c5b18c2343c5718c6706f2498a745d6f1218242141058e8aade35bc470f820d1c615bc610c96f0ae5b392c20f9168ad175c5cb6f56858eee1dc4b45564b86f234aa20ac4152c954cee99d9684ae5730c41c28b7aae5331b461d833315c55c9e2b89310a9470294a515725898e13648fe572389be135c2628fccae43400c11f8eb2ae3f59bcaff8f709d8b091411c8ec4ae3b3c44823823b21c5404e11c8ddaa013404c80184cf20115c6e81f846120855bae3bb87710eb60b74b75859e9cfb13842648e7c9c5b38b470d820d1d0d5c6675f820b1da55c5e0e792eea9f3013ca7c57158eee1dc43ad57139d925c4611d908a9c47388cb87cdd72e1b08fc704570b89065c262f496089c475c2411d8e22ae1337641068deeae0f3afc1098ea8ae0b41fc1098ff4ae0741bc7b284d321055b567b8820b2da95c06335826f2dff073c95a56fd877e0ef421756fb839e09bab7cd2eb20fa235c97596f7898641d2717ce2f068d5bd62f09086ade72b6c629833318655bc67fc821321095bbe7cc8fa3099e3e6ab76c2df2d2a0b5ab75cdc32cc55ba616f8e2f85de0b72712d6e71c4a387470382111c1938967128217041238ba712ce251c9d5b9eb73821b041e08547fb56e7adce3fb41099038adcf0864105909c8bbb17742eb9084adcb17642ef85e523b55b8e2fc92a6adc31ddc3ac56df8cd609bab6ec5f904c24a9a712c20d1c495b362f9820d2789551e1099546a2cb5b3427384d122c95b368a784d322893816b668dfb1bfa133c70256cdad9a139c2688e7cad9b39b42698e64ad6f134483a563f84165adaaf5c46b2c7d38f6b6695eb0b3d388e71e820d1c455b6e44c96d98cee1a8ab6bd6d71cba383c1068e26adaf5b5c82582131fdd5b5e10582192151214e429843cadab3dc41099087267e3d9ab69d0551eba134c82f54d18c165342b68c02903be5b3e08c82dcad9b1d542cf856f01e203ec16e56cb8d5e151a0a6c14d04dd2e8e3c995f897172f1c5c595ef174527f624e84a313f95b2669d832f16795b1e01481df265a05a2b62d09922d2084c7254fd78a6614d4572411b83da046a4facc41093e31224f8c6af2a2927ae4b689f513e23f5c4f556c39aca14b46b556c1989614b462156bf8c1e18346c956bdad7a084c10c8fe8ad7b403c105908ead775aec72e84111ca95aee20f841322fd280e91c8a02ad73376c11e8dd6a20308ec88047a19be21e8470f56b7809e28429cdc23d27355ad62e985dd239d5ace75d824320154a367b1813d2069284601a928d03d1280e5088523140553b60ef94ecad630b3c3ac549f8d1a527ab57c03f1bf55ab602c87a5251d43be877823b1e51592672f91a7209a460401b94e9275253f20a6c7770ee21d640a696489a371acc2f64bad975a2ee41bc8d1aad571ddc3b8875cad531aaca8e4d4b9a96127c2518d3a9b0f15e46c34bad870a0db45d656a7a33a3c441249046ad4b45cc1249038ad4710442029140ad2336242c38bd8aaff55fc29b9690ad433c54124904aa1d33c5c874823b20995a7e5e9852f158153463c894d107255a761bc8d1cad371dfcb4cc0f909712ece1c2836d176527263bf873a86370c6c4e456979f9a133c7dd550f82a615e4a87491d8f2a0e4a18dc31b06662472b4ac0ef02315a4e1118252851b587c14681df2a390a36146961ead2314b4599568f85da2014129568d8b361f1ca325521820e54826a5cd4b093a35029f2c1b927c922b64568674ad171d6cb44c2d3031d5a1e4578674ad0b1e5433a56838d5e1c3a6cdcd9b0a4a2d6ab40c43f092959fe3ca867526764dcab3ec3ed0a8159ee29b852d2c6d587e996961f25e959e60d281b101c559de36384f4aceb59d4234845722ed59d68c6845522f91f6e3bf966324da0b72216c3bf077a10b23a2c7db0e89598eb31829aacd30a6c16e56498d56478a8ddc5192cd127264e4893290531dfc31882372c92029c0da476b872a1b2418a827b0ed6206c41488c9aa5a065c1aa447b8d2a14b42c293fe88c7118c8dd88c908f611dc8df54d1a9a21be20fcc05903f149ce094927323dd4a6e3c28537253559ce19685372c3959c61f68516acdf1aac16e566d86ea0ddc5e1566b8f92228a402c805102d59a6afa8d76accf3e5c88282ad205558ce453873ea9db598c016549f81f612f2548d49f29da2a441968a32a9db0c941938a40a93f26b4537833314591cde44a87370de52a16142963306c92a06542949f06660c845404a859522290418c8a8480db0fe4036468f85121a3a74fc67929d90c6e48e831b122d279e7b1803b1d3d27264f38319139133762c68cdcaaa7056caa98364accb1aac14482d6acc71dfcb30c0f32b49597e3ca83a8ac9302acb24565d8a8e) (q (ReplayFast.packedGroup 6 0xdf461154f5ad46452c1ff9154a4b315cc92c45dd8bca1772a76c6db2bf94f4619095b6a71f00d4a7e53358e564cd29a4c725271d4bf6370959ea4c717fcabd44458e5a1112403c399100d48e61d093d0a37f50dc9425101a2d240d41069098a1ef182c3078d7b0af22f32874c75505bd436e86d821704223fca86dd079041242ea851c32f06622d6a4f8d26313e1366eb7990a31b363532851c331066a2cc2804c83b21a253d48454ff59fea11ac2398ef89feb45342368f069ee71f6c86d4f6f8f1e16a2012c0252d153cd610882171fe938f684d916f041a40da6cdc32f16a1280e00a801d012d0a3691c8d9b029b14dcb1b41218fb643a2012ce3d02425c043578025051a053413596b1286e43ea0a6c6af059e1dec1a39561012e005c00c814c851b38f4b658121804a5aacb80808f02421094b278e3d0d660f82090c66b004a5ac4b2d86670cc6346c71e86ab0d5e173c090842b07da280a090c6670cd6596c33186ab0b9e1abc14680252d625c043e480cf2e0a109cb27826f039e1dec2a090a30a2e06acaa287db21d2048449b837912d1280e50190fa9c7b1dc401296e09a1f286450e84af141d306684291011e9927c64f8845b08da46fa4f8cf2508aa3cd23edc7db049609041238eaa8fb712c4758823d1db512c612496b882434654b7841118ce25a82012c111004a5c043bb87710242193425880cf2cb65b7c0e7833920121f6c4f8964f09021d6c355951d1717005c00f809693e319341ef877b13e250dc4f5866b0c4e0a34b1687c900c2123c04b8487002e1d54a8e82dd0d1a2e2c76e8411232a41e25c5c4a31dda316a4f5d19b082245ea3edc77b13e21934a1b970107be596c3bb87710fb6593c240875b13d65aa23edc29d08a619ac3e4864d07be1f0c313828d00c2123c04b8487002e1d54a8e82dd0d1a1f6c5c58f732c963dbcb7c92eb139308347f247db8fb6310a3e1d17b2ea252fc82344b18b365a12090c0250222189cb8087770ee21decb0485b70b7216ec359812104d6073c19c956501be507c25890af2aa611444e496632d5a144c16e81150cb112c6b8090092dd50486b0486b30ef6044401289f10eee1dc43ad8571061a50dcb0240258222189cb808735053a196c1fe808d011e5b7c13581cf067e0ce4b2d87c901be199c01287552e1610ac1f6812108a619342ca859b051a5b44804969b2c5a547425892392e761f0cb6d44b1853a3064ba88d0f232a3d8c75d84b11fe5343e16e971f2df24d24106920c9833343c3c987db183231645bf8c29072e4bf43648c5c8fb75be4a5f88d682435c04088808d011e5b7c13581cf0672596c06f80252e1610ac24783ed0eaa1ddcb0485b70b760484aa996630fb60b7409c960a824358242db87550c4e1ddc090961f29da058c71e4121acc61f6cb6740258cce189c3bf87770ee21dec3ad96850d661aac329828d0b9e0484012802921ee04e40da96c7087e56d287bc3ed258604c40d593829e833d0483b823b21ed5d6e1f69402aeb3235c97584dd09863f4ababd04b2ea73c5411d90e6aea3466c852820d208d5d0e5de85791aa55b6696e8486896305c425856ad8cce5254b275605a9c2352a088c66b0222151c19f826ea5e7011c44e5009808a5812675c3ff0822461a5d2c5e907bd213e0a5933907491f2602f96e282235c0428c8627053a036c1fe8429011a109cb6f826b039e0cfc19c965b2dc6037c42786b30d561d5416782d32c125a14b0f8453090e1504b1684ef2146402497981110f874654b9084b106f233ac0f68c7a89632e940f68b8c82235b041da8111200241147ad90411fde3ac40eb809f01ce0104b564111808654e441d884510be1f243e191170962464c0888f0ea22f3df411d8e968963039c258867b222e044477852f392e25472851c77f0a0227242b081b4a0134bc485191952626402411d90e509c63df2851d2f107fa52fc76e90099f4a45f426692f2909f5c04b6f80df011a09acb71833f0672073c213842907fa189c39a829d0eee1dc43ad97532aa6166c2cc85412c5a194c27785d10b6e2724804974321463b748ca9721109e00f411f83cd2ea24012427ceb927363ad4b6c928f109e22fa851d7412d825b6c851846d1d615d0e627849f18b54026ba18eed9dba3bb4804823f1d72133c7614eed848a08e477184cf1dd95d0ebab97412d82133cba15757853a5d5cbac975b208a133c827575b88da52fabaccf0f099e3c62babd03f2eab437c11d8f0aaea71ddc3b8875b2e02023cb2d8427011a189c24a84810ca616dcba9960505b95d4e3bb94ed288e598aba8d4f510753dbe76681711edd5b6eba096c10bc20f1c85188412db64112a5fc5e5008652faba7c4d31e395d3622a8eb6ae97351c1c28bd2ae433aa411f8fe8a32b091411c8ec5041a3ba276ecedd2e41428e02183cd10822264b6c9195041a428a7f2d20109a23f9276ec239048a3b72b8dd71b1d615d1626784e72e8a08347e757499ede083499f91dcae8f5d14b5bd6b71ed55d1626784e71ec15d0e8ca90a3041a4112ba0d1a9215a083482756c1a14240fc106917e822305cc088800d01813dbe7ae8f6f041a3ef29cdced71d8608347a74ecd9d9a3acc1068f228d4b178402084e726ae1a927ebcfd72d8143ee9cd90faae0b1ddc3b882d30eb138b671697050432082c85f45f98bf2) (ReplayFast.packedGroup 6 0x201c0f68adc833b095cbf18b5d0f0a056c0ce95110eda50bcb088b5904422c5436497f115e20bb42548b491472519456e859703da2d5c38d8806833b095c5ac8339162a067413595e7895228e212bd7e316ba2c0c1c695e70dca1ae456e81e1209d04361bb810c833b2d6418697e316ba1e1457886430cc22b740f6860b033a095c33a57b98f3a5eea176c49f16b1067636481ed033a0bb440b88af16b21984bdc57e3839a0e6cbf28b032fde28e41358b592fd22b740f08af10b364b8c91897e72fc55fd60ae859903195fce06c873b8d0a1ceabf2d7e52fe309ac51c97ef89522d62bf6c6910eb55f9657881cd25de5f94592822306722c5456e81ed2e162d6c364830d07362d643c6860b0cc25a3c1298123036622a433a97e70fb55fae2cd875eafd3127c5a457e7845e58e60539638afcb1c9caa957e3a79e2c941b982232001201640282e8afc30cfcbe5c6af0e255bbe19e86d70e2945968b296ee99d733acbe541338b7a170c14c8132abc7578c60757d1afa23d442358f26a47f48fc4d68335180548fe194832d18a5333e91f95e5199d5f7ea4f9414afbb10a49fc4925924a248c01657dbafb658845a857db864e0ccc58057d9895e5162bebc14927b7070c9ed57d588e211bc79257d388b611b482957d188da11cc8ef51db88da11cc8ed57cf8ef61f241844ed79d9e133c76b57cd8c561142be5d17f080a45d2ad5d5ab0369450e8a18ef908aa3bf28a1c46d08b6450a775cec104723baabe4c46d2f8f00f41e58cb999720302bc2d7ad05ad36362358d8cadeb092c75756bfac02144c0da80f128bd5a8ebb4911f055a3f02b35c5d72de9574eb5f8c530c1231428b0c4c309b63cfa7ced14722c213447ce55a588e611ac78f558f8662563aab4cb6b065e357aa96c6450c8e369a8fac4af23e947260ee96a2a24b500c93192fc9ba30e7c09795a51b9f1b5c1834287850e0c0a6e4d3dd030d36ee6e78dbb048e08e46e8948f1b913efe1ce839f059a0a4a6c6c46d08d23d22464d26d27d9214e4298fd923a213448fa48539f7e137426391c890472f4c2c68d8c901f006cbc2476b89e2521230ac45510a654e21a9c7551e250b263c495d2858f0b1c7ca84cf1f190b1e27384d1224904ae2f48dbe821b0c5413d871d0f0a1a5c464880f11a60b1c3a0810d104608f41a9410d8d2e1c743c2827b062a232446987410e861b2446286f50ba6203c1649569058e00fc40a82e927a254b410685f302561dac33684d90b1a14cc086966b0c292326409881f11915f162c681bf27fd29f62b98a7d27c64cc2be1c6d50a1d5f0643d8870af7f0e843348780a6d737746f982af1bad05960df936a82c305940b057bd8e525e3c2b657ab88465eaa327c5e70c9d5eee19e9510af73182c33a53b387da4eca922c67f0d024912bdac167274612ecbda57b782ce5ed63988364af6710fc24552c38daa14ec96157b1885e151abd7c1a5030d5eb62dd85cb0d695eae2f583d8af53199c1fb8498af4f060c08c578f8782179cbc7416182c200b29d9c5110a1e06c43bd849887534ecc1d457a5892612543bd81b10a2d5e8e392856e999b124c24a877719994e8e0b393a2af430cfc1d947298e521cb42e7579f8e4a1d6abcec0cf09315e6e0249252af330ff42a35797802e00a408c54a1a9424a3abcac25924c55e4e0238846af23041c3a2578f8c56173a432c865117d5e3627e853eaf17216c42a57898daa1c32bbdc0612ef55e1e00e8118a9ef1e8ca7b55fd808e1094afe54bb842e52eabc2c01301215e0e162938eaf030114a67577f84a209c2bbeca0302315dee2128096aef301242f494b988fe211aa07c5f3009e20eca5c924d281d2336b16943f092d1fde0f69555043e1fdc46657778d4e1ab4a8e5775873e1b5c3c0577383c2190c81d48e3838201ec471410f815e043abb8c6d50e1d5da6bb482c5055e3e22bb7ca5500fa2b42bb6caff00f629c2bb5c08100fe28b2bb4cf5d05624062bb3c6870529579634a95e48d0b1a243428780aecb132c82a5763899e41ba91fcd8d198e1a5c6c54a93a47e0d5a42ecb3d152601ec620483f90ba20fabb0c67f0cfa1e02bafc1bb072202dc0be575d8e3615ec39f523d870e48f2ba8c113022a0342b8fc6d30da2173ab85c79d067e5442b82c6c70a521beab80c6d507da4b0c0d88498adf304a43638791072620c43e68873118e4ed4a2c84d30ded56ce09485292b655bce06c866b278249a299cd33912395bc639287210eea14eca8a86ad02620fcc95440a38f1e0c9c0518860add71e643ab56e187da50a2b6dc33326155b460e580e29b9b36d42368dccad9f1a9ca8a45158a1601a41fd408b8daa1452044c08b00020222b63c115031d5ab62fd8780abe357c4b5656b98916121cb58c5e924a5480626484e124015ab64d68c5d0d3a31c2b54c60918155a8e0ed8268a7834b7413447ffa7820c2a12bc7ff04ad5a6e8ea84cd238d532e2f394cb0ca15a2e1e083bd0b8a16e43288484ad0b1a0425b5237a46e0dfc1b68ca6a46f48dc6584fe59fca4772662d685195a0e1c662568586fe0e346a256638b6616f4328564b812a016c0308498ac6f0784305960ba10a58168078241209557f60308094a9a30cc4a6855b780920f6aacfc6290ca1562609b940324f6498cac4557b86e22ddaab0c2812a8a1692a7ecb79187e))) (q (ReplayFast.packedGroup 6 0x52221c0d489070232aac22c33506622ceac21cbf1066a2b320b4c18f02d161061b8847ab07f0cecaec583d8bce194ac1dd83b05825cf2c1dd83b1ed60aac7ab583b85520b0c814455f8f02157cbf458398ea61d343c058378a6614dc57f58358902125a41fc83f095560ce3588712b0630a141a4582f8bf61b84a4a582d8ca6118a0b2c1510b160de405f816497c315d42c5858317c15da62fd86d5292916262c4858318bd5a8ebb496a2b0570c941898c12aba3574441758298c4e18a43c058278a6e049c1909442b04b0cb45ff5673871e59cac0fc69d0a5e607ac11c6810d79608615d82b3233d607e2c282c8b03b0becad457398a5a5ce2c0dd5cd1592042c583581997c63554adf8da6b02f1e6438a5815b00a2b8ac09c6b10bd91ade2da86b6b02353a407d927ab01f415c83684d11ec54a7e28d929eb01b1a0425e56e58ef61dc438a444d81a611322eed6e50bba41742e9905ab0171a9c35685ceb013128453d5807a0f21bb483e56ef8f3a5bbac02cc6d065a302a9fdd3fb300a3e9426d8fb4b00b137426f9182b0071b543708344b0031e6ca6f57ff9f82135c7dd57fda2c23cdc2678f46aff708cc11797f98c6a0d92bfbc46d007a0f2a8edd1db1e9a476c2358f22a6af4d5c35155d78daa144aae0cf6705524092141c67905054f7e2368eaea73340e4375903c96670534599444d889a125a6dfc4811b7d4e1e2f293de8c9f1d5432752b79e3e52fc75d52898a5204a4ae095b29347148c19a8129251256ca029c3db00a60f620a5cafd17fe32dc0a589ad0692182c19a89a122d214c465849a1884e50a20a5d2b703fa2bf465b83a11346268436b8cb5029532ce2cd848c8297127c65792692852052c2138cb32a294ade97d92430cd25e7265ac52f196132cebbb86ad2571052e0678cbb086e10fc65a871b0aee575c44488850f9a21e42a692b7270e4e645c98197032632940e59513286201bc65884af196604dc57e8c9702960c745ff55d7887e32d465d85770f1216a40e28afca57b4af433a54e98dc2575a584c419161253a2b51d6a320bd5fc61f6979cafdf02bc31b8232afd31a1425e455d8aba060c2cf44b390be12cabf2c5eb0d795f8e34097bb8aaa12f2bd0c2af05820b147c3573dae7a0ab415f911cae7b3ed41538f94abe30a74af8571986de4dd20bec15106fa05f2aeec79b2bb9233611780d3119959b62da85c30d794f6618c93d8a91352241c0966d175558de3cb97d69d1f138474756078d0e0a6a9f0c0bf27c1579e12f92a6aa7f50641b2872b0d79519e0e5818aa6a7033cb3c887e91b737145b548b3884a520a434c1ab06c913b62d484ed102f21a444348018f16054c2c093e08ff31fe440048058eca0d52401c20f04261bea174c2192e3105365ac814d2bcd08763959606833b1c9c95f414d84d608745ad814d044206745618af104462c946e18b5916ae1e34330880305d22d74bdd83910c86503456e88db0c165a1a174cb590cc208745ad878d029a08840e7879b2e7a1c9c99692ef162a09e4167830d15ba07b436487590c160ba431c9687102d200e5ac821d16b606745618b0307162b740f087fd8c16412a10ec1cf0f3a5e841358add160608745ae81e1033a2b0c1c5814d0442073c5788223164a4b8499692ef02be0cf414b8b150b7e07b41008fee843b2d6456e8b0303c2073c3fa830d067a2c543fe97e303da08723fec6430f0e2c0c0ce8ac3071e5eec0a6822128ce50345928dc316ad1fd63ce8253839e0eca10ec8d90fea200c10e414d84d62bc45ac8661100a2d743c397bb04a6073c0ce8ac30722190c9f88b2526a60ecc3ce8b5b15ba06fc30586750ffa22cc0f0888d16063dbcaec814ca6a70ce419e8b0316b62b740f0860b0ff920161358253039e201419e92ee826708bc11880230265201656e8b5b100a182c5ac480595ba20140128b0303c20674561838b2095249e1f6964e900b2d6c129879b15ba2d64305878d15e219840e7819d15860e6c977833916060e2c0f087fd0c72201439387810eb21b6c17986bb0b6a587a402c25315ba2bc4330878d0c16067456181cf25de0ce4581838b03c21ff431c8b03019e2334b1b480380de4ad23fec24d0ffa19d2129cb592a7e2d743cd8b15039e0e6c40197a116062b7418881e12fca201436087690d9e2d5449397e303da094c9a9821e924f249c494860d167e14ecb7887812eee1c32bf2c79b039e5e84581839b04f209ec592872725ea4cb497780ab04d658f4a0f87810e021d62402d53f16ba200c56e8b150f36073cbd08b0306222014bf1c26b15e1201633081ed100a094a401cb5b2a7e2d743c68b150d921e6c1358af115ba19840f6860b063e094c40181b3100e231c45487190dea19d434886390eb15eee0ce858d158554fe5ac8643033a2b0c1c88787162a073c56e826b15e207b43308253100206cc3fc88a9049a19d40f0860b16062d6c9bdc79d2f4126be2d985bf0d7906760ce8b5885db08040ff85bd2a7d06760ce8b5b05da0cf458a8add2e162c0cbf18b5d095228e41358af1071a190c0f081ed209a3fbcb31820085db06745ad82578f3a54420ced7f1033a2c9457882232fc62d741bd82570f0a249c49482ed162a0ce4a88877116b212a4321866114724dec2518571135e2cfa176c19d164a2bc411197e316ba1c743c286c916b2) (q (ReplayFast.packedGroup 6 0xefc1e189d7282a26da3a1d17d099e464a2bfc7750eb50d460a9857f070a4f820b7c16f143a114c2dc85c5077a0f04c35434f823242e20b7c351069e241c0b7894f0d2a25343c2871d141e0dec23d874303262a4a507c34f1cf2088c49e4351941e60b49c0890702de17242dc8a1d0d6a0d2c01580270b8a1a542c283511cf20a6c11b912921fe0d348d24a0f941e05bc48389f90d2a00ac0108027003250044924f0d86425852507c597141d285e38e81c930810d461a88990942b0dc49884991acb6613a1a8c16f120e1a541df83c3282a0b843c2871d06a2285c0aa837b0e86234c73c881f275e26421a8c16f120e0dec92c871d08f6071cb2d890282df0d4450e834f12b60f041e1816f0eee0efc2494351943a287c1a7895b06a2241c87e8a15072a1e3c2b989992eb222124ccc8d1038a24d21a8c3c107861c6438f816f143d0d3e2e485b9143a1ad41a5890708ea00ac01080270b8a0ef42e083c302a23c3450a85870f1e06fc2d48885110e1f54baf8e79046e2664916829b139a081c1a7817b01fe3dc40f68980869f0ef41e18351069e431c86584cf219148b67868a1d2a7623e448381bf08ea1e3c50a85870b522214baf871907820f0c38f8a1f0ade06b40d188870faa58644d98339245a0ecaa9dc907143a3c340df84750f1e28542c385a9112220dc1b7953b06622602bafc78f21fa0e54bacc8952eb239e44cc57598cc22892786c16b129a3c344f68151277a209c3ec975f2e43596c47f4f0d86fa241c0b585c90b72287435a802b077a00641e1869502324c5a762cf0b08ba3c3250eca0f2eb206b41df83c1092928667629720941f241cc2b8a0f143a0efc1e1925914320f04bd25857b0ae596c2548902825b12bc09658578952596c48383bf07820f0c47f92592f4a2402510cf211e72133c7a54907944212a4b2d8906a6131e241c3934b26125032a87c1052a1d5c7642f947cadf3616c47c48fb91f627ce25489f2ac671e3c495559d812610b24c5c3950732262a475d65b11d54d0e0dc81c111d943f61df83c30d8e43f26fecdfd2e394ace1c183272a7547ae04b8e62a37304a49da51978b9216e42e285c1077e0f0c36386c91102505448b518f86520cd44d6492f87820f0c497512386fa4d0a88fc3bf078604a4093986ca1fb1b24c364991877e0f0c4c39415132143761df83c30d8e1b24c2b500b86c20d8c0d1876d0765284eb6d88f8940f58cc44349f7898e4712499c4c11f6d20061c4880088eb284c503851921fa24cc80584750a6e27da805c3bd077e10ac49049338a6a146487e85331265281e50385c90b7217142e0900aa17711848c750a5a32e130c8c14a138a36284c494500b8a5e2202434c30d10d13f6e36b87109f8f40f486e823b1e113b968918ef508c2447a6fecdfd048a08e47724dfd9d7608fc80545a3877a0f0c2d18dfd099a138c8e14f2faffa3c7a73bc2d30239168e1de83c107863ee47e38fcb1faa152c26485a29cdf1794ace4cab8dae0c12606d24d03f127b673c898e91e3056c1b0486987660c6a2d1ca090b464e044a68a1488cf0b0415f8fda870332ac1c0445fa3d6117c8dc84671e3d1e463c4927888f3596c4784475877a0efc215445f88be11e4797442d877a0efc23a842c8b9b0a1418283030eea21a2279ced104964292216c42d09e617343c889ed12de27be85d820b20f127b64b789a58432084c7f94791885a5cbc4b744f3885a25bc4f684f31d02085c70c44f3877e39bc21683c3282a27bc73b84f3134a392c19c833b11f224844fb81c30f2230324f6c42d077e0f0ca0a89ef134a4accc3b8339067623e449089f703865be44f65877885a4acc4b796c51cf24d32959c96f042a086c83c49a5885a2694959896f1cf24d347f9821320f14ace70c89a5885a26940f0896ea3d30ef41e083c32372133c8f44087a566021a2fac1c3065e24720fcc5f503f161d61d18276b0e70ef41e192eb23a661c67ed84d123ed61be3ba8758b0db2734a0a8a1a872f0e5c1cc8986af4716542d1575987820f0cbd149e58a325d6247cc8f913c961ae32b89f0a7e30dec9f848f9acb612a447c53298b1a06fc3c4851b26524f8c2d458698a7e04ec28b52c787164b1ac33d7a12e79619617b8204ae0f194c4f8492f925e4e8c48d42e985d25c1ac31c1a30765618640a9440b0bf23ac47695f911fd61762c3857311da4e04481585b839a4bbac2cc981077a0f0c982893500f63a22c2bc945282a2542809cde12026375ac2ad08320460a9481b45a387820f0c2d1494d8b1a16144a7490d929e24344a656018a7643f636a96009cf319ac1df83c101b2126a734d1f909a23f726fdd1f3239a133c90447618ec2468c872823d20911d866fd8761210137f61de83c323e647342688fd49bf708e412390fc921b24341fe8021077a0064476809300fa37f46fd8e6909a237fa6fdc4cd099237ea6fec3bd078637f473c84e31cc94e060ae9380b05b0ef41e084870b7217141de83c1305a27e2a92c79b039a5492509c5370a4a615450986d5140d61361df83c3024e04a4c2658558a321494b008a06a4ab036492a5525aa4a5442c27d84f11fd614e1428dceb0a31464a70584f8952283ac26c9bf282a281ac25c2c12041612634484b6b08f07340c5548982521f3443993b5099a13daa28c1c5253651449e84cab8712) (ReplayFast.packedGroup 6 0x171473c82370042006404983bd077e17044b588ef12de257c03e82231c760ffc71c45c19cf24d34010801901260c3471245b9ad661e822d1c81d0fc906de0db8319065e259c0db8325065e258c0db832f038605bc18682850dae58d41e183c1274611d44bc89810e3615dc16b83870d224ffa1cbc1cb25bd06de186816f1cf223e43ce83b3039e168c1cb81b711de03144af439782de1e7418dc3b3034a4d341a741b78b460c3473c88f9063605bc3ce9511036e253c1cb89bf024e0f0c1e093a3130211d43c889788b470c3473c88f902de1e74a8881b70766069418e934d137e0d3e36b830885c71e242d441b7861a0c6c0b788f90f3a39e41e183c127461b940158021077a170400c83bf02320b8c14e83b30c4616840d281b7020e3eec7e18e6930a6081c7ba821129023d920dbc4750056006408c831b07860f049d188f90b42168c0b7879d0766073c0db8e7912b624f44a9890311da572429d8889110a254443981b3095e04a427c87690d9e22c44a281eb0b990b8e186831b1cf20f0c1e093a3077e0b8ca0a834f02120ca40158019023217242dc86bd004e17141198981077a0efc1e083c30d3a3f047e48fc51f065adc31280a507fe18521a7c9b3128226ac99489a885c71724186831b0b721af40158019023239e401083bd0b820f0c14b82071ee20d3c18982e312820b1c0838f88869f17240158297061a0c6c2dc86bd003204644e68945133a1a740838f9505423daa18dc16f11f21e7473c80270b8a1c9c1d981a304660d9a0b7c86907860f040b793a30d320c6c0e289070f1e11d401583bd00320efc1a78119129e437431188d111121f3440a88c70df61bdc9758541282a2514a209827042624e21a7c34f13ae22044fc859b305922060b7834f283209e439383c307824e8c18d81c5120e11d444089092c2223f44e288350ae62234468490988ea172401585b900320efc1e186bb023a0a5cb9b987291fb05bc0ad834f28321c9c18d89d7120e58444dd859b2a4a284a440c1c50f1e1b24093962482df1a6418d81c5120e1e3c1a789d702de11d41df83c313aa274c4a488812f46166c4ec857311a222243e688c711fa051c07f85a30a8213bca95894d0a2e1b243b787752fda1bda47ec31b069e241c18683332df11a66483878f06360d3c4eb816f08ea1a644ea89d3264a5e8c44489d910e62204afc83212fb22532440c31b02de049c094894c8d330f0c1e093a3120e1e3c18d84751cf221a44408699141261344c79279018a5c82440c9070f1e0c6c23a83bd077e4f3403797b1085921a673c831b02de241c1868321066a0cb44b3934d11f90c6eb2d816f12360d3c18d80270b8a4f3c73c823286370d3c48697a30636188c5048579129d188e2b9858712a50c6e1a7890d2f46241c18d862308ea1e3c4689325038e23b2311c90708ea2824b19894e863724a418d862302de12bc497431b90d2222446389070f1e0d3c23a85c9005616e401385c50b8200641df83c3063521a60b7891a8c4705bc48d8889118e0d3c48384750b9200ac2dc80270b8a170400c83bf0786188c3c7831b9102465c08c941512121bdc18d8e790f3621a40d1823325c124264948691122e00841de85c1078639e410289112bde2452311c16f125e222423a8873120e1b1c27c8197110a21e42a785510c462494277890907fa150423a83c320da18540508f36810f00dc043492588ea13bc1de83c30a82470a484d65b121124364eb802b0042009c00c8924921311d401080190a8e5672481c02b0032046448648fd92d617344b148f7895e13e40cb93228d330e644f6434f93220d3c47e88f6869f23f434c85c90b721ad401583bd00320f0c481890909920d3a484c02b00320f0c8fe84e302323f4a481c02b00320f0c27084cf09ce04647e648fd93ae240c49a8909270217242dc86b5077e0f041e1858523fa593cbd28d0f09525a2c47e4935877a0f0424389fe9213240c0b789070d2a27744f149038d32241c2b889030d2a133c273893521fa11d41df83c3038a447c46888890f9a21cc0a384f9064261b2481c5c90b721ad423a83bf07820f0c4818a1d23ed240e48189d702de0f041e18a928d33275c0b783c10786266434c8a93120e27ec34a965b121212a451249fb8b9216e435a83bd0786472c481c903095e0efc1e083c32cb65e944fd890092070efc1e083c32cb65e9448189fb8952343a34cc9990d3217242dc86b513ae0ef41e19381143627748ec91cb0a965a2c4fd49dd82b617242dc86b5120e1a54b179465121215ccc2c49998d3217242dc86b5120e0ef41df83c1078623dc4ee8a1b143e1a544ad962f0afa26648e24a1f877a0f0c8ec91cb0a96254c2c7962e943717242dc86b502de241c1de89e313b21a542bd91d893bb0efc1e08ccc91ef05bc1e083c30b424e8cb2d88f7095227724ccc4af2f4a286a34cc5c90b721ad40b78907077a0f041e18699236e470434a84cb09a6278c9d18a1f095e286c1df83c3282a273423a89351332071488f832126c12a4e2cb93a313a51a662e485b90d6a0f0434c847523da0efc1e083c3143b5e942a04a0f8d923c3234cc90708ea0efc1e083c30d2a1a6427091e9099e478450783ff2fee24d42a0883b09de50544cc87a3139a22249479860941f0f041e184cf1e59275e22985b90b8a0ef41e09706929b))))) (q (q (q (ReplayFast.packedGroup 6 0x42441238fe8812722c448385bb0b8e19440a481db03ba024c4bf81ed1212052445885bb0b8e1944483809312fe07b40ee81db1431024e0ef81dd06c61c64478809305c2052433081db0f0e190c17388fb112b3fe411c909085cf05241cc81df03b642ac88d81ed05ce25dc49b88950b02234ca0648b18292241c33085bb0b8e19440ef81db03ba22c404988f1121a270c4a18965139616041c887870c8642ac826820d120922c62dd85c70ca222c447e886891ff077c0ed88fe922b076c0ee8913a11a24460bd9000916316ec2e3865103be21a445888eb06725e12483c5bb0b8e19440a481dd12f6288c48381ed138e24344ed837b024124360ef81db03ba0d8c1b087752b71241e0ef81db03ba241c4ed88f112aa0e44484d08d1fde08f485549078292076c0ee822306f64232482d2bd2819240e0e693d692035dfc0a448ff867a32aa47ec9cb06f626d247dc14911e60e440f6894291f3251c05b88f491e7077c0ee839106f625a4478893691df436c88048ed841e3fca475d70b03be0cfcbcb82d491d323a41b9838b128d23a64cf8379127d22c6458899f06f626c2458c38d06e62782440c52d2b9120162dd85c70ca221a23ebc59727ad14c684f917304fb083481d414984fa05221bbc36d070a251a1a6c9e906f6273a13fc0170b76494a13ec0d90cd64722114d7c1266107be0ed81ef1d96089e1068f1483df076c0ee823b211a05ee10690e6829309bc4ae891303de26140a48881131223a418e817b044e052419f8805130505ee0ef81db03ba40ac88290cd02f6424a0f7c1ef067a089e0a487d683df077c0ed81e5860a0c0c3b785cc82f708a4113827f04fa07940f181ee829322044c4814906e6260a0a4c17b0672261419f89950d922574489830d029222044c481db03ba264c3c6860b0dea231440993d1069a4654807417b910226240ef817b13060b5c16a8377132e0df449d970b2f590ddec2d979682f722044c4837506ee24ecc2d89968293077c3488149243e0b5c4c14149861a05ec34888811312077c0ed81dd12ba22c44c182dd067e0ce407f8995122626144c6853113261e343059555119623143e7881302924f441a696bc916305ec4408373131120164ae81e1110226240ef833d116105ee402898302f624ec440898903be25743eb97b903c222c64c2827b202d20160bd893b2e161f5e4ae899503ba1f5a0bdc1dd02f626544ae87d78fae264c30597528faf25744ca87fd132505ee34888eb130605ec082891282f7263434888eb110226240a889130fae06e42c3817a8faf1f4c40f87d7102a260c440898902a205ac01480171226045c458830d067a2614093827b100a0baa475c1df067e0b5a458c1df03b632ac16d898513060c4c13d81051f0922060ef81dd11e224ec458836103460d8c3b683b31226076c0d58775061626144408997067e2654aed898c9163077c0ee88f11276172c2dd8983265a0d844cb81a3035a0e3c45888eb0d7a077cb9e904e91d70e6c00b926e91af42b4827820b1cc122c649d8983071e077c01480171226045c08297a11eb5024e0b380929103077c0ee932c90d30774090481d8cca09a23eec53725b51efe19c95108333088c33081990ce91ec60dc945d0b1a209ca05888d02820b8a3d0c7750ede618c1b24791820e04245cb469981aa0b7230bc0ff28ad0d5e0aa871f06ae093c3fd88248b9313f446a45c1ae0a541cad945698a4a46e223cc25904dd11d637f87050f01100e2d794fa8803138c2689162879b17cc2ec820d0c2d0ef602083bc878712a453a43c18ef61dc438643bf8da618021dec7bf07990c6e97588d713ca61c20b7c4db098a471204ac4d709aa13048e5409383be07743988368805715bc2b487250b49009e0138e55081a45fa013c40308023972010c7c7030d00662e483c30782024c0b786e500420ef400c83bf1cf24d34013802b012e391c7248e0d1c4a5204727402b88ea23e404a85c10f26024c0b7831b09521e84094802b2e16596cc2f402b878211e2013c47511f2009c0b7833f2cb600aa23ac095038a1704049847526161724254883106364a0c3d0462383864ce49da4095812a23aa2e2c5e10799009e23a80270b8a39e41198dfc8b93188c2e443c1acb6188c2e085c909520c6c47f86990b820efc1e084a911d61e843c8964f11fd1e86b2d89008f2317043c9809308ea07140948109240d1726b2d88fa83035b54702402b82de1724015833d0e120a5c98281808b830254b2d8904812b036c98296fd13e6006401080db012a170234cc57130b90f0e03796fc830300ac1de8019078604747028181134d04b6367812c8127024c311c3fd00420ef400c83bf23d518562c396188127596c0498921077a0efc982842e8b830ef41df8e62885b5dc429f871281270efcb28930501250c6eb00816e812711d4049842c836f1e64b414093812605bc29d81b7061a11d41e185c1063623e4197896b12ea25cc9a28a7d127225e49c092470ae228544c0431b82de1e7473c831a8b9b06941d945c1861a05bc2e68e7911f2095c2e045cd86320cbc4b345c1836e262c049816f0a7611d49a185c1063a26dc4e088f3137e261c4a2812900f603140a881070fb917069a1898b08ea25ac477897512e6257c49c8129018a05442c381070f621f2c3e9814501ba05e2049c027036e) (ReplayFast.packedGroup 6 0x276e4ed89dd93ba050c09f8f5893bb38340a08df493b74a3470c49d9866214b4a7049d78a362cd24ead5010a5e149462b49d3a4d24fda4e8c1db0e921d3c32592f90b9d10f62d7843c92eb19dc4ba49cf806a4f124e6c51b0a5e2d024e3cd3f0a4a2cba4e2cd6d0a4a2cfa4e1c51b160927062df86ba86870b841a149bf8ce218424dec023046926ee9a88204936f26dc1948323165d26de56c83251861045e0228116935326a45a349b5a9ae35f24d9c577170526c65298577149d26ae304860d170d26a629285351af1269e73785e5275256b24cfc5870b0a2faa4cec5e126ba56b24cdc013004604724b5c1c312d526665538585155d265ebed8d4d16620cb46574995a5622d2c2978d84932736442b98d88932326442c38d8693232f5c2b98bd2931f170c2db8652931b14b4992498b8cd60e84bf948f78ef61dc4333866312f61c42458ca19116123666de8abb06e22af23d0c8dd1056236443988f68b9b0ce43d08a85060e1db42e649898f3a17346e74987a04e0b147c94985804a1abc3cc87250eae1e044c1c64b0c9a25024c0c33f2e2d25ee35886a90b9d25e6b9c8c5d0a5e2b924bbc0ef05a204724bac5e50086133c9ab49739b860a6a12ac2550ece4eba4b8ceaf1e120abc777496f8e4a56024b5c12929e525a67ea92191f75259e2cb815d28cd0196034806492cb059c398946109760d920c4c9250311258e4a281888127584414289170125257e9888c368563413c158901692bb07343cd815d248e16649ea495b81ae00b24acc58b29c1255e0e3847a92ab49a493147df8fbe0fa24a9ce83082647424a8c7250eb1186e3bd87710e1d1866024947a8b57186c2d58618929f17dcb56494da4ce1f124a5c51d0d8e15cc257933711a108a6114812c80330064c05494980325ef2394c0190e51058600c8160928f00646e4494580324f724a1c0192de1250600c971e927f0064ba8493d80324e9249dc0192eed24e600c951c926f006465449358032517a497c019289d24a600c91e2924b006494e4921803249d248dc0192571064600c81909233006495449178032492232cc0190cb100b600c802c8b9f00642e7489f913e26b248ac43f11d1244e20897f692233aa47fc82431fd1213e0e1884e879300f41e4490d842e0824769823b211d242e11d908b041a4362484cec9041a3c12483c1af0f0124162a084328fef06fc3fb4615837e18520b7c4d702dd24060228e7687030e8c1c048ff819e60d247ec20f281d23ee2ec94ba91f314ecb8048f58676614a479c7252be523c62f08e8e91d71794b354287825e0a1a095c47f0255201636896ce889b198c22647fd81de3efa068c01904a2052406847f78f12337238bc7892bbd0dde021871685cf0e3cb0e42e58d021f9a0f9c2192e6107be26f9724823706e494d40938eea0c2a00bc2e71202036c0f783770292077c2dd81db03ba0b9400b8223211a431480081ed03e609ec4b088eb12fa243c87385d90c12284471b849f0a6e52fc871947721bd005e0f781490446046c049879b0ffa1efc1bb8029002e24544b0811d0fed1ff60f783770292076c0ee89650446244a172c1ef06ee05244bd8223122907be04981df03ba4cb41bb896905ce07bc172437783ba1f6c04981df265a05242dd85c7100a194c1bb87fc900b046c049859b03b6077450c814904a209bcc2d88f503da23c408d89010126166ca32815d031e077c0ee932d0292172c01489b504460dcc402899b004a0b4c47484bd11e626f247ac11b1202024c2cd946502ba063c0ef81dd265a05242e5802912d2088c1b9880512c2009416988e9097a25c4479c47f1dd923c6049879b0236063c01480170f7e0472402c1dd0fb62012474c0cf092d1ff64ed849f13a11fde0ef81dd218a23cc8004377844620120bdc5792545046e08d8149044605ec1bb81df03ba024c99681ef12d10dde0bd814904460524128826f05cb077c0ee8093265a276c0ed8fef029225a40f689b511fe1ff44ef417b83be0774049932d0292088c4a3838511d208e44e788eb1232277c3c7853702f623d425489da82f7077c0ee8093265a23ac4ef81492e2e25a4186833913b6182c3fb89b48237077c0ee8093265a0b9408d89cf06ee07740ef8093265a24544b4411b83be0774049932d03b6046c47c8edb1d5646544b4411b83be0774049932d0292073c4ed92ef0f2625a40bd88e911d60ce448c89df136a14dc08d417b8292076c0ee908d03da05ea172c14904a209bc47883791202024c0e792ef061a0b940bdc1dd2002076c846817b03ba40040ef90c50052005c4b2833912c2045c479c2ad1ef90b960ee837903be43140ed908d029207b4172897b0f26243cafc897091e324040ef81dd01264cb40a489550cc223c41b688e9129623acb8b83391216255c1868937128607b409386c92d1d23c648a8936900b0774b9990108127024c402434da09208ec789409391e6024c0ef81dd070e0e441a688f1129523ce04981df03ba27a4479836d070a2784478895891e705240ee897f11e607b44e5890d13c2088c48848f383b60774458cfef211a08ec765489590ae528a113c2271d6121a629794e085cf0524128826e812722c448385bb0b8e19440a481db03ba024c321886911e607b444a4093812622c42dd85c70ca205240ed81dd12fe27840f68223211a)) (q (ReplayFast.packedGroup 6 0x3dd69728f7497c3161c2c28b8893232f844c855dbabb62df42c18b7eabb7161cb1d54bb988252ec63f55cfa1b23c1411d9038ab970104748559da31e5674191832b16715676ace89aca1db43b411d8f22ab8b011cbbd527f881e49faadcc6dd0c0146d636e91b4ab6b4254816820d229556b610882171fe1567619a833115f95626be9974caafb11a42368f02921324247575575a19e3be411d902c87bb17a41ee5555873a06d2a83c0172a0d2f2e5e5964717a1391e723841f0826452a723ce470822393a1eac3d51b1555061849831061554ee0128348aa6f08f41248ee8aa4b0b841a0551d8e1e51e438a550780321d626dbc2131b6d3bae0908eeb047e0914808544f9d7632a47884227844e3b2a67ad4b719e9418e239944e880f101c831841f1c25101e20284071c394aee20985e4907f11ac41f92baaa030a74a5f45e58bca082cabb54fb866a0cbc5e054f3922e0d1a93ec53724f9535e19a832f1a85029631280a524ba4b32a5dc1ed19f152063198732a8bf2edc0904d27ad9231025e1c63504612ede6938bb717560dec5e1545da24a0a32a2bd4e1195d513e059978b0955315e8ce8c5720f53c1e1228f06a81f091c1248ef6a66f0e741ac9336a81b02ac016540b84360854b0553ff845e444cbf353e995b2149462253e186b643fa691c3491a454f761cf81370dc206d41af8780a7af2b4456b832715c94f5670c82491bd54f466078ae7065a31c29d4d079043638629d2d6d71d16091c12582e91bad39be2bb8e6e976f0db41c38bb6a70323645664d27870a0e441bc8d26a6c35d8434382dca6bb0dfc1c5838d17854d5e3158496a69b0124b584d7d9afa2b7a7f0d19906151cbe05582348df71e3437d472baec21aea1b4c3690e561cba5f7d1b71fc12fa65f7858d0aee2fa29a2c9410e194d0e31580b09e6311547985339b052194299bc1b501e635b2998c7312af94ca6c148732a64b04dc0da5319aa6e572c8315309901e507a982c50708551ade2f386b70ca14bae326864b23314b6e2e385bb0ca1444e00d9112a57b1a1497652b98886125a3eec1c50fb94ac6ae6981b16b14aa67a186ed1e8d27ee3ce89faa547019c0ff529dab6a12da94dd1990f014a362df92eca5071b5c19d81b6a4eb1e64bba52678632308292cd2f90409492e17b8780a493354c2ba8d46a45b138c50452079412139c85c51ed8c521cac2e746d98db21b742e751eb8aee4c228f4c5472ee214fa4ebc9d7166614946a851b587e618024ebc52f13ad46c60e2981ea35b106420691ad236a132c8d84957838e255c3b288c0933326642b985771559478e0e28a329f9b006430d472f8e5e173a701cfcd1c06050474151e189a2139c79f51c59d323a9c2678e9ca3833c043758f04a373139c27291cca36f137426f84d923b1466636f86db0b9d465e394856d82c215b28c9c6330f0145d638087070f0144a620c9056a23f18b42e75113804604e2884d0571ec6138c83b51018d0e1afa87fc7030e161e0287ec391167543c60129612a1c760a432880251fa5348e97e8544977f2efc1bc8d22a11f423c87191a90dde466a871c6ed0de2467a86fc411225d07d618c81f4a1bb48648cc84e31f59432e32b87210b9d4326b238bc6a18f44ec862c41f1c8942b64a0870e9e6f02fc05c8a48804f009c79b9174a1233d0cb188f1ea11f44fc89d86eb226d42362178505086941967e190278eea06da7f4c5fd30c93f660a193189fa73c343284fcd828604f47ec4fc983d606a434382fd3052173a7e2c13d10cd3f0e3578fc18f321d627dfc15f03693eee1028945122e06d20c5c1ad034e062a7dbc7750eda1c3a7cacf951c22107c82d4f958822104c70e4d459f2a35145dc4f95870e0e145e84f939f260e1c1c28be69f2735641c88bbc87870f0c66a4e2f9c5e0d227c1d541070a0e1c5c44f75827206d279bd1870832395a796d13f058a3e5a795d243085d3c364a0891a9db71d3cbb04d4587223512405c5d710153a3e82584191c1d36de02785f31b6d39e615e904e9cef25140da4e4981de00b227ac889110a21cc43c84f509ee1d947244e6f8e360b8c444888510e621e427b8e49832e154271fc51b11a24fa4b3b4e3b80b6573a71cc5eb304537de6fb8e39145a042c5134e39820e04245234df7947229d40828a4c8bbf177c76085d31d7d177e2ec85df1e993726c1b89ac9b8b1ca42b34dbd81e604e246dcdc52b8a236a6c8c5e3007e38fa6c3c6590a2135f6290852515b135e6162919e9adb1a1c14b4d4d8cee444a5ebcbd71a9a3cac11d90f09a9b08f41248ede8ac7158c4834d3f86be08d2687c7290ad933761af82369953091c62bc2451e89111e0b0844701612fae15682b922112f5e75a9065048640125e5c58d0aee2f2a5cbc1631697057c0164a93815a114253ec12f01f9294e49a80e2949f1984b494a259b86527a158d86705623d6a511d79d2c95173614285cc943f50349c29322943b1a542c78df681a303441344a1b84b25fba033c06700c606d250cc1ad245e198c24c4a15883208649c34a138baa492a508c0e1036928265048a111fa613847db4a118992132c7e04a09ad2e3f824ffc7270eb527ee36b957493f31c741be97c493e707349ad49ed836a251493749e98bce2796b36865093c71b5429d871493c31b8409b9589302200b449a81630369) (q (ReplayFast.packedGroup 6 0x3192c05cc5b09522972c02c4a31ac9157e38387090dae0e7c24791752ec2157c93d88d5292a0c2c2d98fe30e4e1af2bffc7c92f39588649c979c8973155425c531b8942127c5314f31894633524dbd31b136e3cc4656559da92a199c4744267af7e557c13353d7ab3a4f5cbff83332c415ffec128c3cafe749d41a057edafb239cabedd77524b15f6640289292df15f4e00b891a99770e441c28cbaaf8b1dec47449e193c2077ca744829892a124ca1481a7036220a2be0c6350c6245d2bdec31f15f15ec651b84a9169d5eb61cf86d730515e8e66584a914e55e8632a87992e5e1c32b9bd4292fdd3a660218e989abf183cb9b8d5eaf175cdc61d57858f3242b2bbfc7990eb54a6e1cf929aaefb0cbc18b8b1caef70094c1c57298caa0e7c7f4972f2dd1342e19a831d1a1546168c29266a97b0d64a5e829aab1f5dec58a5569ae52563cab449f9989a30944fc8b7aaef7275c4ea832f062e146c58b52078c6a481c11a4bd18b0e16145e855cb807a572a74cc03b007e3a62bbbc15b1a9d5d7e06a8fc2ab431dd43b6870ca6cb1b2409395a099df13248fb4b15a6ca2c54678831d16650dc66148c3506e2317a60bccef182d5d6654e84a91b115be63cc96f897cf2ec45f3837117792f7e5ef852515855d4e0db96629e371c1c78d57518b6e19424d5c9ab17da183c5c2574daf1e121aba1c93909315cfe62884a914b55cf66208d6b0c1635a2b9cd4d72e7d5cde306860918795cce5ec860b17b55cc614283650eea5502b97c5e70e9e60a432952cba59607aab92d19912794bfe00a92feae4302bc9344f91ae420afc1538f90ae4344641568fb0a0d7279c01c8ebaa0a7414c835905908ca3aca835c45d08c23af2829ceb720a611dc83549d18c9a27424e7c219139d1e862bd87a0928f005c4a3526b8bf649aab7ec76f2df92e461bf8b90a373137c8dc571f8d0625ca957c1bf255d5c1e3cd89fe931b1e3c4c64989867a2622a29c04328a5582e345960aa5f3155423e85b508a2008c8ddc5b7097907ae0f592f8923f247c8dd54898a3e5222a9fc15b2a7d5c168c79804ac1f0e7cc0e40a38392028a3f6c2130fd924beb07892eab4b0a2416a5341857e0b047d151b7ab4a47442368f4497df13545f74f9b9f3646dcbff4f9ba39a474c2728fb89f333e6c7cc84c722892fbe26d8bee9f37130c26e8f9a99df33bc9a056cf86460ca459d522d8a562732798c32f15fd11a623884691e15115e22b8f30a397133491691caacef0ccc5bc557b8b7a006c95354fd98ba30d41998adca86b5594b6753dfa7be40b298dc9b7180124f6b07893c926355f498d84711df1247e49885370a66247a86fd0df22751c4600c8710a6cb4d9456e534196620c5c5894b15865e0c5c58a4d31802e24d268ecb7b189a0e246184c2f9a6234721d4cc2f07514c6eabe9148a4cf4c6c59d5185a4ce2b9a617d4fd07120dbc61743a9971255ec5bc41bd837a1e2c1d44e719ce23eb482382ad222907ce8cd90471cb207cc8c2523b8ebe25442cf520786b60b7285cc6590a25321664281ed19fd353e05582369a3b34745dd837d1a9d2f7685c920726822822411d435104616142c38bdc9e6359dc91d8f30ae031b54c0b46d98db21e023fbc37d0fed5bf60ed87752332239ab7cc941268a1d243c056f180ce4a9ab6ac68105b906be0ae81aead9f280c49256c9a4c610bab5ec323066226b2994c7250f0139de0e580df011a023c73b49ef8226045401649a5ae5e26944f741af835e241c0ad9328a5170d74a914937802e24da3b1c129038a57e40838763251524162778904acb7596cb5bd6b72096085472e56b7842e086c707565ba27640ac10c8e449c4f389c72e820f2151389e10d82111c4d427e84f902b1fde0844825509facb6085c10490a89caf139c269917893c30e7c4f0446b88d611cc7854db99cba102472b4db38ac21564b5c4db1835636f4ad582dc84fb09f484f41a9835236cc10782091b6136ce0d48db3041636e2b59d03522d2086472556ad808a5df2715c215041238aab4bc97b0c355a4e0f5820125f306a497c568ba9d2498ca0a54d7a9ae2cbc1988b44ad0717546db5677a4763c82b35cc4d0b1a2deab2dd093041a44eab28c017031a063c0228944ac8f412472d8219234138de6f0823b1c6d58ee4cf9742a01b3af411f900c9dcf091411c8ee6933f15cc4cf4c6b98d65156a2a8b7e98d715cc2c28c6aac6b52fc8274cb9835602c448b43c9807a32e41e44ba1848a3d0c1068ed097274d745c98387174158c64a295aaac5f0de45c94baf86da0e145d75625850a0d82b0ec34f0a81388eb6b8e232d7a08fc1745615989a0e1c618561189760c6a78dc7011e35582e1ae80f7053558068988e45205607cc89d4b9186da0e145c850e59dee40ac11d90cc869b0d3487255f38bce1ad2ac4c28d1bf93c3e1cf8917005a06d407b830a9b973ffc11f902a92eb3c2c78c8f0f12ea3ac26e3cdb51b9608fc6e35319a22606d2799c20d2ea53b7e8a1828d28ad33aebe995891d65115622a8f3287ff4c64675823907fe09142028edeabdf0b749ad829aa8cf16345e342e796f62b6462682e718014c6e61f831d19ed45beb3c88f49c9b39348b78219206d43be3c4931aa1db1f1ca3343ffa1da0ffc877484f824e213a78dd82912f5115e238845708d23c6aaefc52f1ac9) (ReplayFast.packedGroup 6 0x9bc50195651716475c910c2dd008a00b40309428a3af052c04c90b30caa0cecb3192fb0c7209bc07080df1406559416695ef082e49a4335937d090209a4a4f8a09240e43fc7c989eb239335bc5e58d75158e34f2859c5c32ea134d66a1860b1a812f9e69a8be7298e35627b8c4a318751e0e3c18ca89e4314d45814f1da9c234f24f5c9eb081e4882779c70b251643fa6bfc5730b0a35fa775c245048e3d324f6c5e70c5a39cc8788d1a8f073dc43c189ec9cef0dec8774db1ae6e1f6a6c6cd8d1b6134d669a8be69b635f548eb84731e4135361468c5798ae5a9a654d7472da527b6ba48f70939301140c2818326b1240636a80250f32250c3c048bf8a76022a44cc49f2f751f6e3ed8eea908316f497d881c8f075d144e443c99d7a169c75d4381a85209ba1b8ce9708b63ea20a5c26f029650a2127d329123506f608581091581052e13b80e101be06f4030814b011e251c93689008297093c1a08ca9011e038406f81bd02965714030826f06e219ac8e487070e020bd42ff81b524d20584056862f30464d9a1b8cca900c209bc33580df2392093c0708341011e0dc2127c1bd002e32a419d92430d52052cae2981301be09bc33582692f820fbc2e741bd84ee06f41a0806101c2023c00b824f1cee04bc08e8946849f109c65495a1078206f41a09275002e052c137808f01c2037c030837105de11e41b1945e837b09dc654833b2486109c1e080df01c2023c1378269084e0f048e4806130fa49b4b3082dc829732a42138017049e0d0436b814b0e0e179cbd6826f2fb24ce20a5cca9049e0d0436b8277011e038406f80170c72109cae28061061a0f04ad0951504de0dc417a82ef08f227b473b83630562052c5c893fb03790dc6c33972104d106f66588ca719b22e641c0871d0b1a06f2127cca9049e1ac438087070d5e4ce2127cca9067609dc047842707fa0c3412743578792417a127c3c12486037c00b826f04d218b4bf6806101be038492183c104de09a43168db108a60884ad080db002e18e437295c50ba216dc326892105ba49b401680af045602acbe295ab2d7e1c34277850b0f06512c04e82dd053a4b640b5824f06ae0dc4420905f048a3c9a420d7c72ff90dc61b883c9048a3c7c350c4c51e390f2682b84c520a90dc6bfe84db099e0914836435786e20d5c1e490b323ba083482f43c9878e0f2441d8f3f2e3a3bd21abc6a11d9a091482a835720311a861e383c91082226435094750cee3bca127d2ad049e353445cc4db098a45e2127c24f11720f2445f91829a9b460cba09634917f1a84a3a8d4c917322fc45c88430f4e0f1c81f917f079a4282490d661124136c6ad086552f421e643ad86d52f8a54646d8950a856360ec158445588da1152956d6570f8536764eb83871b2f4ab46ce4d1f9f22412a432c5251b2d0d5ea3e886528e9093e12787fb10660e9c6a983571a3d0a262f682dd05124c327dfc2892cdd346e3a78749253532a61a395c500c209bc13b825101be038404781491952346ca0684892dbe09a405792dd122e3efaa06c26f04a2052413b8349068e513ca06926d005a110c934544f84a2052497580252ef656ecb6c8268a81b09bc128814906920d1ca0696df04d15036739940d0bce0b7268dcca904de09440a48277011e038406f8349068e57140308fe905ea0bbc2ff81b51cee0584b01944f0912123422085a11a3659bc2e7544f85de5ba42f3944f2cde2742a27c79f267132a61378251029209dc04780e101be0184c3b8ca924da00b4b6f8269015e23a2654d8772e5209bc13b808f01c2037c1a48347084e5714030944f128e09440a4829d07fa0094134940d29d26204b3781ab025e245c976828d015e00ac8db87c30b3e26446549076a89f251c137825102920d2414e834707fa0c341f696df04d2620448b822b015e513ac40c251029206d40b0987f821e49a2c3bd72904de571412c842707da61dab94c26f04a2052413b808f01c2037c1a4834700c21954012972904d20f94359940d05ba49b4c3ed721005950361789661281a06d2b94c34704de09dc06f80e1069209440a4808f00c20bd4b948e772c05513e4f8944eb0ef61dc14691b6b0f753941345879817e093ac39c3ef0882173abd7c1ab2f5d513e6c7987298af315c125944eb0ef363c6fe5873985e1f0ac38d4e50ffd61b624a979d0cc65462c35c1610add619e36b8f0eb0cb50bc14d578b935a5e2c4d68bfb06422b427dfcfbf0059618eb30802c977f142c280842a97672ecc5df5861ae5e19528e5d27b084e50528dad77b0ca92f768da891893db076c17a89ec8ee71df43b9871494132f7450484e52395617e36b870cb0bb48fc56d57bd95a60c3c56b578b866a5ef26afcd5f2f156166600832d15b160ae194982ab0af179cc1487490ca1614e62f852f15cd5eee583852519b54ca60fe83be995f4ca46575535aa6a170cbdd45638ac61ceab9ec32f160532be580832f195d5556b29868301e703dc079955505295aa64d696a91802182c66056a98c1e5aa2ae9d5d32e79613e4f189d4b09b18bc228584186222c6ac1bd18f0626307ac1ac7992fb560c6194832306222c3ac16c7990e1d609659f8cbf020a2f1ac11c0190b414ca619483231661464e3cd93288c5f18bc8c9581f94aa12a4605581d9886128c62d4c6593ea128c628496b92d6)))) (q (q (ReplayFast.packedGroup 6 0x1fa287c37f262112fe17388d480ff01fc4db96ef1f722d2c1888329162101fe94284bf193e01fa25fc07f24320784790407f9b661c4c03f85712dca4b54712850f16421a444ed84bf16861e743cc8b2f198a2d1c0e4965f27625122287ce250352026cb2d818304ae06140339835198901fe03f87cf0a1e50dc9fd8819a516128cb8247cf80fe143c293d1c9231e2d141958afe8a1f01fc8df42e7a4f6490c28785110bfa563203fcb170a4e1b9403f8b411c9640d4b59916915b231240e287bb0f9e1e743cc82772a260b9a3e7d09918021dcc96a96e50e2a5dd436a8c15188a33eca2d97db103200743e7965317d6051a3ddc035079a013c45087bb095202125a0cb171b662c5c7b88b2183c244f225fcaff0ee64b54b7287152ec25dd4bed81eb0daa2c441009243003a2d0412c902f2ca613c480a903304f612fc9988b209ee3149c2d39036962f149cb968527083a106c727479f87361e7a293cf7127f63dc429389b72dde2c5c7dc45279ee24d9ca0682770f3a5bbc38a86d50a4d503613b8b178f3a5bbc38a86d5162d4d9e9fd9367136e4ca671292d526514fee9d48215042e3a029b3d3671e4314ac790536786220ca41918e252dca4b549949325961e49d499253298f3a5bbc1359692a64b5b3c1c6965a9ee33dc44db8c0115b20c4cb778c149ee33dc42518c0a9ee33dc4945c4a315c53dc618983251ee25bbc2518c1ca44350dcb5952199c1a108481c5205816e54328ebd18f03c20cac5a28b6b0c1a41e28e4d859189546063ce8276a27b2bfc2978cbe9b672b642978c42993f14d42958adc96972b641898c148a4f149c2908b048a4f149c18e8c9e962f0ca41888b110a422c5a476c8ed1c311cf606695ec80ff01fc3898b4b00fe1c4c6d9407f8e261cf403f8dc9135a423cc0382451e86085c3768c01083e3a1203fd0dd1fae463c0f0832b14822d1403f8e21056e383a89bc0f706cd3ee664c8aff063a300239ec7130e7a3ee46d9d4371f7d1cf69eb826b039e36cc97790dd135a5aa48479807241a3a04902873d042a4f4286ed821208e0adc83e4f2d9e5a40aa7dfd035226e0b048b64fb99b925aa48b44f4dacc20a62798cef72056092489e4c5598aa550a6d9cd771fae37248928befa31e0cacc204b4b9b925cb4b598c0093ef383472282451bbd27b649c849292d312a4532496586c60d941158b4a926711e4add48e788da4602049c0930f3f0e84137424f8dae093a31bd2190c6e13644994637a43227dc4b445639f723f2c2648fd48a8743748bd428997de3e6a0b4d2dd24d1052e1228f4c8127052c04c80e1140655945c580932b8a011c1ed96b1005a52dc9728169068e150ca0182888a87150ca7494151b66527a0b4c14b01320384ab28b8b1406024c023802d25ca01741ef85b7296e5ac40b486d706760c2c14c83590fb505a60a5809901c255945c58a030126011c01692e507be17ac2da94b704de037c1a0816907825684134823506b2554cb5682dc82d3052c04c80e12aca2e2c5018093008e00b4972805d07be16dc1ed95c50e0605a428b8db3097905a60a5853e8127052c0b483470692024c2a38099286e2e2c62b89ed1bf9144e2b084bc851335dc62b409382d20d241a3814b013209bc07080df14060a242a380930c6e158c37081370a2606d493485611f7e12f22b1c563285118de04c80e1140655945c589252d5a060c3af4563804a60bcace88d52b764f02049c14b01320d24012834704de037cab280932dd20b74134828529c9024e1a48347013209bc06f95651716024a144c16906920d1c0a5809901c2037c1c0982f2dbe0a2431b81370a2606d43cf85628c6f018404b80452dbe026413780df2b3a235413492dd050a0b72144c14b0702018404b80452dbe05a41a38349013209bc06f85430a0a18dc93497a92dd20a24134463780c2025c02296df305e026413780df2aca5ba4aa0987a8abf5a848d34093808a0b34a6196ad29e6024cc3841698296026413780df140655940b487070c6e0d04a1496df22ea5d842af85b30b7a07f435e82690e4e08d22afc06107f604dc2af9268849f24a41274637829602640b4826f01c2037c501956517160cec35886a9125245d4a14924304d25f044bd823506be5ea47ba41698296280c31b8341013209bc06f9565171605a4473942900c25b7c93a87210e461c9439384bd053208d496282691e1a0fec17a95632bad239e0b4814b140618dc9f68341013209bc07080df0fb6239cab0926925ba043c4b281672649239e246848925ba4df42d0815b2a8905a631b83410dae052c50193ed013209bc07080df2aca239c79896df24ea60e413487250e4e0bd40b481b49e63539412e8ef38e4e49d2473c14b013242cc32a96630c72280c31b93ed068209bc07080df070201841fd81370cd64df447f81b5097a063caeb8a09082e3bcc7c991c905623cc231bc14b04de280cab28b8b2442239c19d814b013209bc06f8a032aca0b34baf91d72ac236343ed825d240e43fc93485ed18ae18dc08792dd132a5184bd495fea3af052c04c95651406037c070826f0676239c166975f26064d6caf785bf0b864bec11a866b04d1239e0a5826f23ae0cec04c80e101be280cab28b8b004a239c16e892529865ab4134815b29c9239e3cc80d52c0e239c3c082690daa0d647ba51d78296) (q (ReplayFast.packedGroup 6 0x1eee3b98b211c4a01fc168889f0f762c6c447828d0bd6012417394cf30b6524a3ddc07f16421dcc7129243113e0bb4b2d82d125aa1abc1b187bb086244841c3839106f62d6c0eb96630c092d6e91689d72e162ec23ddd8331c4a012492987bb0c092c8603f8b2105bd2d16101919296431dcc7128b45002e1c4c44f877300fe596c16b8285164233ec146940305ce449403597950406527c12f8dc9022a3f645ad4dc9ad2a05840e6923896b72d6cb874cfba62a0cbcabf4b218dde1bc45904b458ee6389403f8b4505bd339697781a325c12d169218713168a10c4a1b4b45913e0bb403f82d70e26223c024828d2dda0b9ca8894910eda50ba176c25905d92c46588831f168933163c0894f0dc532d60089786968f053428d8b46993f09c43fa826e992f09bc13b80cd04d13116a14827096b708548098b4b848a38da5a3ca3b160b12a45af4ad39df244bc125914c93ef2c147988f072075276e5a18643168d227e3b9889f0ee638944fb85e713b611e412c8e732e2e09c24fbc7731c4a01fc16b89db0c5a0f5c12c88bd00360a140ff49dbacb6573c4fb82191d5e08fc7ff48a1acc20a6a44fc8a115a6596a0a1c1430282227c4ed4b21a10e08547464b1ba86e0a34218928124852c167988ad3a81e5bd2450d1731ca2086481d489f842e38023ddc7130d5e60cc328862b12aa10ca3b9c97900fe1dccac287130d221abc4ea98530daa190c38a879d0f762b7456b858507560e1cae847bb8d5e614c297814302822c5461a983f25020e1c9c68df88ee701fc38986910d5e2754ac286d50e2a1e74c2988a1188a2b5a188d1c11e11020e1f6828c80ff020c18889ad0ee61eec583860b00fe2b4cbc5975b113e41e410a8e8095a7020c18889ad0ee61eec583860b22d214b458147bb81060c444d68773231e14dcb5943118ee6020c18887bb231e0cac5b547bb86221dcc0f080832ae240d2188c7730f7607849d480830ee61eec8c7832b06222c6c9eb8ad304d65172569d18f065612a452049ddb0b609da3ddc77303c21eec30590388f771dcc0f090350f76020c4ee8ad31eb22c1413b826f019a5904b688aca960b616c56581e12c823d62569cad313bb07845b797730d6e40f434e8b5a8f771dcc0f087bb13b92bf62f3898f0d751eee3dd8ad38136616c5694af9a88a487a3ddc5370f752b4e13b89cf84de222e0e580cd01c51f3e23c8f728f7714bc3b981e1010636a41c6902a8ee7020c3b987bb302a1f3c44593d70f3660541d981cf09522952445cad1302a4f444d6876716e612a4a898a548ecf190c0e2878f0b1a046c1c895d521de222c37687672d0d1f3e04187bb27ae1dcc3e78ae515a6616c55a838b139e0ae48234ad3a7a20e343218697233e1adc8ce47cf81061eec9eb8773065a1f3cc2d8b87071604144e7c09b1f591f3e19693d1071a190c8d88c5c8f774a143b9c08312f11c5e38b8ae5062a2b4a38bc32d306d020e3e787130d224b54b72808300fe2bf45688c0b038a1eec3b98bff28e249d4bba8c0f0c860e1c8f582c90e2e30242b88ce518051dce56887732dca1c4c3ce9761139e303cc2d8c0516e6026ca90810713b653547d682471c05273e32189cf0722095c5b949cf838a1a44164858518091eee37283fd22d2392c81a89cf0f7617c484c915115f2490a57ec7cf25aa5b940418afd160a49d4597985b01362c8456e8ab50716042c7d64b21a4ea2cbcc2d809b0626276cb1582b31f592c1657e87cf0e26020c03f8b4b16422b8c56b8ae70c86143c8f585710b1a2b84582924515692c861928c3b187e190c1c68b2096971c4c3b996e500fe1e74bb08b05afca10d257ed2850f9f020c3e78b04903308b413747cf80fe020c3898afd0d221f3c5a58c9715c62b5c573837f075620bc4538818992f0c94622c52f18692bf63cc984e8f9f1c4c3488083188a2bf462280832b0a14bc0418c970f9e190c62f47cf9ca204fc13b87cf1f41325e4f48712988b020c03f8b4b8f3a613a5a0c26904e12cbec1597bc964346c461a4b1784ba58f2582cad10a5e301257ecae315ae2284573408380fe020c71293ef15f35bbc13782591bf923b6c1888ed15fa0c5c57c48ed865e0c7464b476b9c5623b20d4c93911d1020e041807f2dde06a2302d40b0b71020e04196e525aa1dac3028afd062e2be493a8b0b070e596a3b5c08325aa5b94191831106524c92302c32f1969020e302879d010601fc582852f0a4a18143ce80830ed601fa302c7130d22020c03f8605160e2bf44508b0b0f322c16581851b13c62c12450d30b105e229c1c388198b4e51223b5c9e319a11816712827708f21f3c4ed8f7b0472596a0ebd2432b1a022a0d4d3ef1c49020e0f0807f10321c4c0d48e0d002e020c13882770f3a5b9496a8e2520725bbc4f187152ec20964bed92431ffe00749a8902f03ae530414b85eb076e17c4819901512821dac278867b0c3a21245af86051125020e0f087131c1a06a440c807f07fa036cb7292d51c4a40e43e78f59006622844f197752fb6490c026801d205e020ca6087b520661e8c3b548a1a652389423c879913d23ffc81d82418482596a40cc1e103522774b7292d51c4a1f3c13b879d29565f6a3e7d513013501fe03f87cf1fae228440c972c91433f5c29392848f9f01fc3e788a11b924fea450d43723ad1f3e910807f962e) (ReplayFast.packedGroup 6 0x48a28ebc33d0a8d4726a7491c924f522b63c688ad0df5475637596cca37b490c101929a9e4746f422d8f22a30724643ad510fa07e443c15791828d7f501435f868b8d1650ba6a4c5830ae635228e9c1b506ba3d328e1c725309144f647585e30bb247725eec77717b944ae96592a69cfb44f473e4e43854e0b047218219225544f68e1913ca38f086467751a59d1239f410c8e64a2ef037475850838d0a4bda0b7d2012105025604a816ea27b5d9482f5083a38e132c8ee4e7da1065d8c82c4e65a422475426791f88e871d0c8d24cef9cfa39942658e6c99a733642bb8cd288ef334c2ba8cc688cb119423b9176812b025467784e1227933be04a8cef23a5338e2b9858519c533262c18573199137ee2bb8d6e8d1349ec14643639b86527c1b1416f9bf605bc8ec84c323f90d8e1b183610d12568a627c49f189d4716a5491c4a3a31c9cbb351c9a392527a8e7c18f25be51128e4cdc32521471610092a32c1607aa7fdce21210e084c7fd51c389c2132483a51c19c420aac70551bf9ece0b0c84351afa086528c800519f867e024a893d19f224e0aacc255127a24e0a9c83e519fa33e445415790468efb1dd43bd877d0db12a4e3158a9281e703cc14b5185a852490c5d8516b8672024a8a6cbb12486495289ec4cb238528965129490a253253c2e750a3a1465e8a890d0491eb605cc75850fda93e5b5425e50f9878235b415850dd8952146c2978a3aa147127cc045091a48610aa82bcdd704363afa819c33115953f9610a821b20fd34fe7f2933f1f9e133c7de49bd815634fa394c63506b626f4b03456f8e5215ba7f9d5f12bc626b23dccff3238902263dc80889fe74784ba78f26975f2ebcb4e8bba9fb3043ca3092dc8ad71bbc3788f4e888b11142b585ce8de71e3c3794fbf9f7e0af41528f869f7f3ed4151911c9f735244398949e9f4324643ac4f85a74230da7bdc58729c13cde79b91ae959b3dec5668abc9ef70e1487e4f71802a4af27a3c50319893d16784846d229d3d0e1f783f70a7d3cc61c3942c9e435fbc2434a078f12281c1714acd870e2b325a2c35b16893c7ebdb859c99cb33945be80b714b501b609a806c9e0f071c171406d81ae01b24a6c94d25993b4605484509973151c03f4303860a0c0c8cc81b10c5632e2741c1b11971392e05481b49c6f4394715c2391db133ee1c58b7c981f33ec6074e03a47e6174580832b16a1380644792fd0a8136f66de95a89b930aac1618f8488070f2c201880a9b3b071c0df8a269afb23143794d0b876609ba5bbc39106f62dda67fc3791a712fbe1c8837b17691c5e38b8bef2f1533ee1c88b72967740bc7ff8fed014a40c24d9c58d1365271e4e385350a422cd21eac3d50a5e14b45a84b2f99562362596d4fd21462ccc19a8d56939b467c8bd84cf2321271616b94b305bd1c5e38b978a8ed700441fd43278ed630c46008327189523b64e689c491b323b459794708b4714b44d6433791b24e0459d836f165907a619b85a303d1327e933977d23092a7654e80bf0172293254ecbd3016e2a725a2c6350e652c260f596f0950b5a947824883acc20a5a421d0dd1f7d07ee0fd826e8ed75af46a1832b195913ce6ef8f0504323aba20ad5b307c610ca0a1c66b24aa03649e0407f882a050c03f84f3150a17a438986af0ed513ce03f814309e6105438986af30661dae7398dfc89e7050c03f8883082a1b940a1807f0e261abc3b58c9f09e60944421476b8ed6392c8b4916b2132451c2f98c5508a62c2220ac14300fe2d140a18415150a17a400b8dfd250a18b41f28e7308fe4db4b8b9679111e29668cc8308882b01fc20a87bb028637f247ecf43233608fc87c441582862d6c20a47eda83e37f220ac41500fe050c54288fd0ed637f43f6862d04d608c421a85cd16351056138825104ee01fc0a18a8511fa0a7420a495387ca5824134441592a629648488415048a44a470c4a5992a637f43b58a5908a619541f2985b0bce339475d8ed11e8e378c37696cc99cb02fc05c8a4492a7254c8cd4a598f86254c95b82451c32415c3f78ff292a741e41228f4291fb1dac72591691e0242648a3804f0bae10643f7825104e209bc06d97172aa2114c32a47ef83ee551c3f780b92a99233e52c84a918911fb621a973889e75ad487d87ed09e6233c9ea8ce504a2106447e97ef08bd220e3dd90fa9087254c42147ed8fda233c9ea841919c9210e9058e8323a23d1485e85d711fa02e4aa347edad6a233c27993d50fda07dc3f7884319ca19144414ce59e3e092c8bd48fd91fa220a3b5c76b2d892ec63358b2096b72d6c74084111ccd2d6e20f8413239d2c6e58d8ad8968f0c7419a8cfe968b1eec6fe4b2181b209a258dcc150642312a542c14318ad227e685814c8f770964176826f0b9a08c4abd822e8c0b18147b94773a7d214d46be4143950a0a34a1b87bb1642227c3b9879f00fe38940a182e716364a0437094032bb2527cb2d8b47029a2d142968b6f06f62caa5a3d57f06624c5258dc88f05da490c21885eb29263394a4882d4950b2c8403f86af25aa1dcc58d96ef0dae09dc13780cd2cb62a14b688bb696371dcc44f87bb02863894590807f0d520bb49218b1b0daa0b9c045813101ea5c7c16a4b1bab1e4ca45a347bb9642227c3b9807f05a2596c3dd9281051a1abcb7789d71b3a0cbc1c3851b16c5))) (q (ReplayFast.packedGroup 6 0x25223b1c5250ec51f863cc95068f87104caf546e38632213a34ccd492491197e4cf8dd48cbb197432f87e082af0e7c138815708fe49a2218cdfd0b4e0d320abd1c104ee10c498483af226e4b140ab93010869055e8e08277261210c4138825d02ae0ce41d8879f05ba4d8439491270eb6598cb7086e2886309c45d8930904ee055c19c83b10f3e44dc9219351137610c492c966325fe4c7434c415784ee4c241d783b1226e09c43cf83451cb618b49aa825904ba1f0c14681568f8760449ee952329d1055e1388e5b04ba09640ab809b04ee470489b839f08a60ff400b87c32e0e53940098023240d1f0e23387c319b2303c5d091089cb7055c04d9309226e0d1472d91c92b11396e1a282ef0562168c6fe415784ee47049009309068a09dc1cf82710f3e470400b8bb1075e0ec412f82f705ea09840da81571cb642cc0d754058af231a2962d3c7031a0564a724e5b8c9a396c3ad92c512314c2689b807f04ee470498482df263e0114048805d2602616ca8893c721661dbca255309a26e09c498485a31bfa096494290db303d4c2603f94eb1cf14b2658b912691b7236c94252878cd6481e80692b8a403063c9e3899b29c92da673c8b69243d456e73c9559243d435e8ad915321ae029484d500d87e24ea2581c4870846124a1a6cb03201a0d327a5d08d02ee05d474a4f399d423d2c2698f38a39f5c3470751c7a51e2a0694397f691b72a0425488daa3830e7c8d0c48126d944de2a090a7adc209c272dc39b2e2a5c1c3cd952299b32e641c88cd8975725140c64b9187162e441b98baa8fdf3c4c72d917d214e1fbc8d0411f8026047a14ac297226e0a528d2c3ed085d42367cb913902e63bda075c0eb0a2d14369408540873f1434a2a82770a1a41841cf8541211a4c048cad67d085d423632a879b0736263c00b81cd022a42bc1389307127e42342bf9231031a145c1fa8944a11b27248469228a31b3a0c1834f339cfa46948e3816e88bb091476e823908ba3b82773c4db2ded2c86316961f277125ce8ca8f328a1b2c84773839f131e195416e8973291e0f942f48277086a10ac3cd8339101e4c241d7825d04b6481ca729127198a0d6428681b496430e7c16e8ee7296a263c32a8973291e09dc3cd833904e20ebc12e825b224e480437185072b5125ce1cf82dd1dce09dc19c839b296a263c13883af229a0364b3089731641449e39487809e3361fc5d84ee785be0e7a725c013283d1ffe3ff91132f990e7e725839f0135381669f8ca904323812772d49f096e12f4a74825f01f1392e32a898f21460ac473c834506920bc4179879b073609c41d7866b01b247026cec62d277257b4441961e999307146ce40f7852e0a5407b92e0994b2e44b178ca4948f02e4523426584ca57b23ffca931c965f3223bccc908ed0e7e32a82770f360734bfa879f073e263c772857f239e06343ad98291526194c2f490a30ffe0f5489392c90a813b9632a827730b60d143cd879f04e2263c8f3874d23b23b94a748541289d3b96a22940505e2504c9144b039dce0d323ffcf191dca414a1cfc39f068a51222d1c5a3231a2c0a1cfd7af23ba063c4c78655073e51241a481cd13e6061c7a6827102b253943ff82f704c260e2a24c9dd0ca94d063768a1296435f343358b2100360812796d6e10a8139e679682b7a8920adc73c8f5a856f0adc15a8f6a9e5b3cb49a0903d05863d623bec76f0ef9516eb648e24a8ab4184a27c42b086a018498e544b861227128f6d1ed06cd512615c82b305763ed2744ccef1d113efe7df96429af3598414944679af2119cafd8f62915b182c4564e439c865b5aa1fc015009259a2512ca2505b9509e9348274a81f0fbc3338492a81b45ac1a3540b82b202c2a02c39f05e660a27d6d42f2c4535e67d68d79208d4e0634680fb2809443e9c08a7194e233025e4d10f1792149455f5227a4d2498c913540581a6484649c8496a36746cc90853ef9faa482426991f284c7098c0ff53e98782124a9eac297056144f600a959a91d744f4475905f0baa416a9e0d17d134e41229d8c1cd2ca14ea60698498a703128c2528a7aa6cf0e74149533f82c215ba299c5330a6a2d42772c2c1054e3b9296cd2d9299e42e295cc02d01a64ae2998c3bf2fa53a3646481869cdb39b420884131d194ca6a1f8828934701ec4d15325948e12a45ce4be197c2515298ac1cd128d486e638858d170d463629b89ac88c345f4230918ca423484424f921aa14b0454b184bdd97ba1b62579c5230a6e2bca37bc78f0ded22e645c90a4a5970b34bdb52b7a86208da948c037008237d2945d77b0ea61df2933cdfb1ae949164cd82b0a47f48a465a5227892a124c06b96e2a3bb06b40d381869cd7266c08e891701de0c2a5adce6b16b5474e17882f32383474c48381b4a2233a3410590c2a17708641068e329c8742ec72182ab23823fac10990249cdb39b420f91dc9ac3358465b510f8a6a14845624f19ae36489c88784611e320abc8885221894a128c531521da6365cfa4adc78f0f121e4c6d740d381a6256a90cc063093148468d9920ba43a35a2900d6612c0d15fe3b7857e8a8718dc2a151fd87ee56e285dd6d71c863fea538c4a914e141b683684cf20f93c6685d8f18a3f317142f09426938714bc4e151e1a04a3fac1098e0a9cd71074207841b1cd547661cf825f05ea) (q (ReplayFast.packedGroup 6 0x22242d482e30f2631ba8b3c3292885458e43c941a8e231e644c1864b0e212da614e8b68a29348d48a491630986459aa24c09900fd4f8607c97e2a433141403451cf8b36063a103d49d2432081a8d6c061280d03f60d680fca2c30d1c9f0829a9e4f0bdc10046a1a2c21a847935013867e151a5a5d0131696473a744ce89235a39927c2cf85182549aea708c3a97f72fec9359126a88b02149749214a847072c0c68113022a34c2a09c0172a2a56844c18fc0a3a31e64b0691d11f815026329862b03512e7624f8b9ca80b127c5a1512989462f62665c49d0946332a669ccd306992f064758bc1225252fc7f7804f1c1d4fd62a083f50a8d44a6b5d8bc12aa252fc7074bc1978240fa850c385178d358eb318e7322512f06850963f1ca91cb639c8d748043072c01043698e5a358c1c88bc08273598c2f492db1ce60da2034c06902714f76a9695829b6f19c46db428b80460a2ca7253a5af5e5f9cbd794308c7b0bc431e5367a9d204dc31ec63d03694d7647996631a1d41b62a096550a8d3c7e28087e6968b1a1c5a28780805760e42cf84ff00553b9ea0c8f1e9a6334c491443579dce41b41ab4f9d8b42111c2d24f999f323e729a0c72f04d14ce6af697f92fcd41ee83c867120f51a86bfe86a09f431c4cc0b86bc9f233e446004ee79dce0d5a66ec94f07f5319600b85ed1f4127d6a028b86920f27d46324565815a15944834bcf8156241c31a8cdc935726ac5bd8bcf0c162f32962cf77216a1344858524b9ee6244660c8211042e24420b4c169230944b6bef92809fcf1d243a78cc4930f261c8969089055a3f9a653c379194d47b640d82b123d948f689a913f099e44ba8f6d32d1949478e6e198010b41461e2f5979aa253005c8f650bfa29210047cf4e878496383a726ce871c9915962b28450938316cc4e0507f84c2492a31ec0ab06b218f47a645178efa145a7ddcbcd093e2f1240dd35d10353e461c58b7a97730dfc1c58bb89e8f0af4a564d1f841242c264dcf912b82347a63acc0318ea326c702c1ed1161303e9628c0e9b7323545d847ab8bc21eaa5f8c7750eda615a5c8cb9119492fbe5f78e3c8e5b0e1c1c28bf08acf518496e82350e5a159a4fac49d13e935b66b680e29a6b357c69a4d6d819a09ba67fc24b1d7d306e3ed82ed2749306660c8c1b2c0932ee2f483e48c8f191cc3c4c1baa6e30623bcc7790eb12fee0da96611f752fbe83f8209217d2e4e6dc84210816461a4f2cc470af22dea4aed64d17811ca60e4872881fb06c407e80d291cf5fbc3ed4883a52e0bccbdb487797de33fc5f8446b88d6239c78b481b99762e4a3b1c3ed13d91ca60e391e28d9f4d9c6b642298f3e4ce2032cf47002e01942f387090e0e1c041148749100a10ac3cf831bb05244a2114cf4700ca1c242f38435233e2792032cf4700ca1e6491e8f470452024c19e934129d64bfc032879928de1b3c1e090f9257a0c6c1e146cfa6a208a611482768d7f48dcb6b42299e8e01943cc934128de10d43819829067a08a404d899b04e21b3c96486be8d9f506411a918484533d1c19e842f07c610d4381853b0a3201949a0946f061a38143948229056212ec5048883307108a65688c0717f61d8c60d86cf2742257443b8c09103615cc11482eb17fa09e4a0c476395a2301c3b18b729c0b3d1c21a853b085e01949a0946f0e5238148e190ff110719ac1384729867a490c3cc946f04e20f0c3358bb105621ca487f40659e8e0194049879d110648f629d9788910701949a094eb25fe220cc0590b30caa09c497693c31411220e7a380652682024c19e94eb25fe42ccb3192ed052e4bec158878307851c2ea708a6e80cb09dc7a384350e164d04a3787030a7610bc19e88830136073403290b304e2063433581ae80cb026c0e6818300ca56ac8d0c0d904e1220e7a3833d086a14ec9a0946f23420ebc859827101b21f9c441923ca343468432a53c3890249a29a0cf47067e09da91eca0905620f0a7a3c2710f3e055c9a087490e9e005c7a38345247a19acbb0523da47a5e3c9345351934209c27a3d34102ae1d543cf85e70e921d3c3558f470856253c66c84309e8f09c44d0815726821d3c3a484350bce005c217879f04ee09c47a383452a5e1aec2a085c3237a53a27a3c7490e9e253c2f386ab0672173c4948f46a683532c0ab53198f3e1b624b9c97311614c2611d8f7ca58b0e2c1c68b88a4e73b7481f4e778e3a39da7a3c6291e8e60a2924c38b224148f636f97bea28b13348a2515ba812456c6ca520180322504bdf51fd884612528e4c6d7231947062618f608e7f1e1439f4d4f846e353c0539318a327108c28b515ba812162c5f840eb823a51ec0754e6582de39927f2c21722413c8e0fe8caa88ab450c675821708aa3c8a743cfe51d0e085c70d51098ade16821ced10922b6487c1ce8686a26f0fbcba14be7a22e3d6a41cc8390bb24f0a19bc3370a5e2f9a671ce83069d334e6718cd2a23f0124b764af995f239e23eec32d0fb94426a118e789f9308449a042898a320a22076c0ed2f4d18de28c86369f7702aca5e4e5b81ae4fd2131c06304c5392633391fc9bab0e6c8c9478b8f1648f2132c63104c9118e2b884629a93077c7244cd983ba447a39bc7850e6d2e860ed8fba8c27175430947df876e1f7a4ddc1df1f9126162ca8984929314a4939484f8bce) (ReplayFast.packedGroup 6 0x113623c826f03fa113c58a808f002e023407080df061a3744016844d10f52c56186847904de07f4227887b011e023407080df1ba22c5243dc08f002e023407080df061a3744016879f0fb6195485984471e9a4724bc7848116d2334a227c08f002e023407080df061a3744016826f08f25b746094381802e09bc3cf830d01c2037c046808f10f65b745ba844f07023744016438190f609bc046879f2dba2dd41c04c1382c648e41b04b75802e0c343cc824f2fb6409c46c4381802e21ec23c826f061a113c0fe8381084e1c4c5ba844d889a25ea5bac9e90fb52c563cf844890f7005c137879f011e023418680e101be21ec6e88cab30ce4bf4127942904de0ff421395c52dbe1c4c64b8f2f015e3f8c9c6829d13aa38f41d492ac849f1b5cc1698170d4e1ab4213824e90f7005c137879f061a038406f808d011e236422781b705b21dd43688920889f2c541378c9f0b0a113c56b838726225b844ea444f91b22c5464f85852b16005c32180e100de0714297844f1826049c91a8e7701fe041c611935b16f10b663cf80e101be023404780250d5e240464b9003005a49b416c444f8a5e1e7c07080df011a0c649a38b751e6221ec48090a51c79112616b82df2dda0bec69896508607005c168830d011e112482887db0bce40a41814449861a03843fa92ef29961f6a08cc017005a0b44358928323921aa479181190b9e5944224844f0b39414613780df111e210435886af0ca21f6a814c08f03b60234070946d01be49b401685e70f760464b28940b1b7f1d546df500784de4e5c9779662a007444cb1c4f278eea1dbc0f58f268d9f1dbc17986ce9fb71e7419e8fda89eb146c257857309ea4d2a7dfc79924751f4609481b90afa21c408387d08c4f1d5432794c523e2189ca578f358bce3cd423a420791aa50a41034f719ee2211a79ac62921953cbe011801304560342770d00721c2091477046b78bce567cb0991750d6d3ca631695ed2df6038a78fc5e908fe194a77ac5e928ed3b9e23680dd25753b5e36b982c9b6f03746db47c3809e1f0a766c29d11920ac2763d0291dea091488e4a1181be284266ec6d919b93a7e3c0847527d606426e4cfbf1b9244347d14e3d8396023c04689468ef31d7c914922b0ef136763b7986e9b0f0d24ade83469a2f4f5c689d4372cb91dae1ec83db0b661daa688cdb924a92a365378a8d1465343606882709a0b3c7c0da4631846a08bc2de86310742246a67bcfb70ead1dfe3bd877f2e2a5cbcb554ca3875e06d2350c6a11e5d30864d391cc97df38f479a8bee978708ec86c46efa7321bc4377908697534bb404a4a539b3a18f631e8b2093970e6ca2e926e926b0d24c2f834091d704540254897835a056c9a04893a3a603ca26ec89309ba4702449d055098e3d72088c1110ce23b9c67f4439a26644d489c8439225d21ee0e58b1d1a1a14bc0e28d170f26272c037808f011a1e7c06f8945184206d409188971126127c43d8d04912f308458e8cf7193e4e9c4064893963a14bc0e28d170f26127c68288930f9a22242d485710ae6121c21f8d129127510c8b3833519465c2c68c487b819e2c74686852f038a272c1e8887b0b522224439889308fa4ddcb27940f1a220f8c212812909ee5b443e384ad2211224e1e880cf163a3434297893717524d1c67b81cf184209ac071852f00de51dca3590db279921ee0678d0d0b0e15cc5d48d132a265264b40487182a64cba42fcbad25c23512424d37104992036197839283371b1c38d84af28b221c4439887b112e066c991461d8f8e0d9a280d163110903a6a708d40813b18acc1e4059a8ba073c1cd945f27f9003e1d8801728ba0e6c5e18a5328de0cfc0078183128a05640ae893700c2151cafa8d870ef65fa2007c26b14a651bc19c946b05a60b3414e945d002e2f0c49a84ef02d6067c0e7839b01b624940da809d2aca0ff499a8501085254c4475800f01d23b3430e8eb51d723ab402c8ea88c3b514c41d87a310be1874767947d1d8d1876106928f1e5103a606d97c92d82091480c905120aa3fc402cd4a128f9003e4758ed72f925b04122901920a2417c82a905b1fe2076433c80e9076e17c402c928f10a22124406800f11263a7c92b861d069608c48014ed7a7363b3476b84cf1e76083475c533594a60e6c5e18017039e2494ab2818d04d651bc1f6945d039e10ac44e946125964cd4aa987750261518699487da9dcf091c0884a53a8ba005c5e181cf14a52f0e0e7839b24da037cb7f419f9786067c773945fa446026a773d45f178751840cf833f178624dc2a34bc3839e06340ac826b12f21fb20cfd45d039e51bc19f82cd04d6005ca30811312f2067c3f68c571bfa006c9dc95531dce1ddc95c419fa8c20e6ca2e946f022634c419f8017126a150428385010cb20ce490c854703060b340cf80252fe1067e135839b033e54cc8da419f833e5b442148489015e1f6a0cfcee70b3a112c0588bc3033d51c63c99526a8c351740e7839b28c20462a37c1cf0736517408e9461819e49b2a2fd45d039e0e6c9fe435fafce0d7c5e7863129e1517602296fe8fdb1fb462b5455867a024a657c8f709310f561ea9284980732bc6198adb064a300a597cb2f27ad3a4e7498ea5047a3a42a25ce992b953eae1d1826e980f2dcc6028ad1180e302408384af1f5548d60e281450f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48e07c839b01c2037c046808f00de24dc4a3857101fe48a4091923486070e6c4bf8b89128a06d45d58947024615c407f9234850f057c0a8853706f226e40af830d01f25c5c135833518be1c740a883350ece2fdc08d9293275d057e0af8287060626b48c7947118ba14bc9a7861486070a1c0af80f9061a5c5c1818c6d18e20de432187870e823172181c30d01f25c5c0af8287069609ac1cd80e101be02340478017063a0c0c1988d19025e127c1278d948663023c04680df01c20c3407c839b04d6057c1439717002e0c74181878706fa005c0dc830d0c861d0444f836106960e6c097833086c3190c3c3816b22b6093446f80bf19110cc61a5824e86070d2c64a8daf1a2a0de49de8223025e20943fd8647049e364a143c0f9050e5c14636831d06c10a1e0af80f907360c3407080df011a023c14389ad0e2e463c4be8c2d172e06d4091813706064bbc9e84303820a06e4037973b028a1f3444492ae850f03e41cd830d01c2037c046808f050e0c744be8c2d172e0ecc3b68771093e0d946299661240d0a1e18680f92e2e057c135808d06620a1c0ff8c1f0722427a143c0f9061a5c5c198815f02d6023404785cd10ee190c14393f31a5d0a1e06f80e1061a0e6c13597170b9a04bc4ef824f919a093a097c023050e04bc674892f0ede44aa127c02d2572110c74197ce82bf03e418680e101be01bc0af824f231e0c7418183619a6e173468a430381f2057c03780df01c20c34127831d002e0e6c046808f06c22e9ca8889470eda1dc4936830286c303e40af806f01be0384186824f231e005c046808f0b9a2ed4a88814f0eda1dc41438302866334e42e68d18860700b424f88e92572511c697424f985a2e1cc2d93c713e650c42b880ff024625e491a415f81f209ac186808d02be31b45fc8b8730b631c43c3824d0ae24ec20afc0f9231e057c1869717049e0dec84f424f861a0c7468c8da925fa14bc2a090da849b198432193f082cb066410b8211049a1fe4527415f861a03e4b8b826b272e1eecb31814f17da610c60c8643042e40441118b8e829f0c3404780f904d651ac04693970bfa24bc01187bb0736038498a8303089103e60af8331066a053c047808d01be0384127887b01f25b7400b9569294a1264bf892272f2a17fc6ad8165128a2e849bf838082cb10dc19a956929f606e43c9852502ca366c920895d1aba14042d44331829e057c047808d01be0384127887b01f25b74ab48b390c160cc455e826f06f25b8424c8b35084e148c8cd4351a67a527a198c0e1049e4f5c43d8017011a023c4a2888f01be52940da87bb06a1053e0af808f011a037c070824f10f6005c9eb888f294a0cc4197814f159625140da89170f7602c4127888f002e023c07080df294a02340af8331065e053c5658945036a245c057824f111e005c04780e101be5294046815f06620cbc0a78acb128a06d41a8c9172ad250941c0414f82be0cc4127832f011e023406f80e1061a5294447956927ae005c43d80f92e3220d4415814f005a245c4978ce90dbe2d9c9cb871f24d210dc0bd414f849e55a4047808d01be038443d80f92e3220d4415882d06de057c198832f061a529444793d7002e053c5b0834b06a22d9c1b09795015e20a21b0c161089602c21a8c81f111e4e7411083511d0610dc9878b2c86a352940da80ad244d053e3709281026e24bc13c81b5267a053c4a28b6706c22b2a0afc08f011a037c070824f10f603e400b93d72ad2223ca52830d02be2b5c1a88adf0dc24a0409b892f04f206d499e814f128a2b8455a83618e3e0dbcb8c882106a90d46127956902be2b9456b808f011a037c070887b01f2005c44794a509de09bc0fe8351005a245c5d08ce9156a2b84b8c8835111a5cecb19435195ae0db41a88ab52e765c9c5d5435180462b943c68ad724d2112c9438ae106a2366a0b1d5e12259057e43d8479049e023c00b888f02be245c74181630886366a0b1c24f093e55a20afc24f002e023404780e101be52940da816127ae223c18694ed04de057c77291ca82bf023c04680df01c2093c43d80f902be005ca5281b502c230e438f894516f201bc61b973b0fa22cb20afc08f011a037c070824f10f603e400b9569111e0c34199815f029e06ac0b0894518d22e1c38f836f2e3220c44168873103e0d5413c9281060e318c36086df02524e5ca1483e32e7613ea0afc24f011e023443d888f01c2037ca5281b5026e0bec1808017122e0ccc07c830d06da11e48c6815f2e764c420afc0e10ae2594422589f481f303e40af8c2d18460ccc56a415f802e4f5c4478285172e0d8207cc01727ae223ca5288d3050a058c016926d01f2057c53e4163a7ae223c142816306c311e41b048d391a60cbc19a8d2491a72cac1988b1e90f7093cab48381049e09bc047830d111e4f5c1438017250d1d0638e81b902a2163cbc8444faad20e0624f8d9a85b31c743c694691152234c33a86ed0e81093e18680e101be023400b879f04de0e043cc824f13c623640db80250da22dd416c8c972cc236f414d444d8b6616fc89b4381811e023406f80e1002e0e04226887b0f3e0c34227802d24da598416a444f84de5c84227487b802e0c3446c86d71cd6251c40d909e889f11341c0801704de0c3406f8c97103a19a430d897b13d2492a226c08d08f2113410296630fb5) (ReplayFast.packedGroup 6 0xabc37584db1339015608c80f902723fb484e85d91b823b241f180db07fa0bf4b9b909708b60284180842b212a1464a9c97c9107620f43d1926110b621f421d84ab00aa015c3399278860302b407c8119085217a484c83e50906169c84d42fdae263fb20ccd7111fd904e61f180ad014a046407c83fd0332242475782fd2e6e4b3442887a30f6620ec3e28251283e4ee405592f50272450ca9c8ef885fb03e40cc82fb9c6e3aba170cdb5053a0ab49fe8e9483330f8c0cc973707c6593a127d6e52df108c63158f1e833303e40cc8fff048a43320ccc0f905f502c63389038815b03e44fb40a581f227dc05281df0232038406f808d011e1e7cb30802d015a2e5c058822b04de4bbc1d986550ee24ae2056c1df01be0384b3080ad04fa09ac97790b30caa093c14d40ad8c5a49a411840a583be03e407080df011a023c0cc8dc72cc200b4056937f014909f6b6f8c96814b03e413e80a5084e027438983d484fb0294ae281df023203e407080df011a023c2298dcd2286066495085b70caa4bbc64b8287004a3d320ccc1df294e02bcc3140a5814a023c0ef808d01be03843cf9661005a02bcb2741659d923fb41229092814b046407c808d011e0ff40b28199014a0b8448440a587fa023c04680f9023205940cc827d0852038417e848308fe435c180897922a2435484c80a522b10c060ef871325aa5b9467192330ada0efc4b1871118d50bf60b283fd011e023407c81190332526c13e42e184fa17a417094b916750b86b8885e9041a43648aa80a52972457213ec0df01c2371cb3081df005a09f4170890b1b950bee11f90e485c3077cb30802d05fa0bec170830109de3dd45cb80ad1af2540459d430185fa0c0481c902f1fda175c8e34301aa7208ec80442fda05a08ec86742fb85f640e48178fed0bae07e4a6497f685f754e411d883b21163034868427d92123abc77d8ed91d923be405295391dfa20ec05682fa83330ff407c811902ca077c07080df011a023c229827d12123c147578efb1b6a3b242f89661005a066449891431df218ac056864f1e120ddc17dc7a3249a4a3c0fc84ef05c23dd213ec45301f204640b280e101be11b4aba86550bd2254c977826e8333023ca4d41338ce209f208cd46d01c2023408c847904b21eec0b6963905da0ecc9cb82fb06021db42de94f10265046607c8f730332046407c808d011e0bf421495c5280610a4ac442fd81c2401c0fe826b2dba51b40ed80df05fa1954872830317562e84240940a8607206c5db8b972c490bf60ed82fd2ca224c48728287175e192c3268d1b0b9e59945b48ca485fb076c2b8875530721b84975830105fa06d416b921f02c22a4c76f4287972e4b820ccc08d230a07fa0b2c0f91ee5058eb318f728247038409b835123950466a3680e101be023404781190b7e08146e881630d52112208cc163011a038407c96dd011e1fd41378479024651b40ed80df02325bb4b0182d52cc200b47ce81650dae0a1491c8161015a527c0cc84751bfa0cdc87241998eda4b54c2b951d0a32553c7fa8c2f08710596b30892105361db41ae89e31ee904660b187f508f209bca3681db01c2037c046808f1756251c93681191f6e0b5c2249864823351b493681db128a249405886b102320f84852853b2121058e04680f92dba1fd423c812328da03e407080df011e4ff471e881b21c9048ea3687992fb61dd47db98571ee503e618680f90fea048a0a7d54b042e476a097c12f2bd22dca097c1052c4d048e07c830d01c24bbc09180f904d60c34070808d011e066400b812f16d62bdc5b7814f16562e5c1d9876d0ee20c0a0a7c7870c860dec38e822302c904be0cc8017024603e4135839b061a038406f808d011e0cac18f814f16da2c7458585cd025e00b40b18b630c160ecc3b88523119a126421388fc829f03e4070830d07661dc43b68199063e005c091826b011a023c0a78aeb1632057c1968b0c829f066400b80f907360c3407080df011a023c198839106f6053c940816330c5053e07c80e10656005c091839b01be0234047814f172e17340da8ab9122e266c4f9414f81f20c34091826b01c20234047828716522aec593860b128e053c29181e5029a15044bb869524190cc60cc8017024603e4135830d01c2037c046808f06c20a1c198814f213d0d861d9876d172e0d9c1b2960f213d058e07c826b07360c340709125084e058a198c31f002e03e4135839b061a038406f808d011e0cc457a8ac916522c6411193bd025e20943fd824f0c8e2d3a198c785063e03e413586430c160cc45768abb0cc219d445588a7143a2c92198c64301f209ac186815f15d62adc3fb8519224a2bca143c32b15d22c1c0af8afa8333048c07c826b01c202340478ae515ce2b8c567890f061a0ecc3b6877102be0cb456a415f8c861e34330837b0e3a0662091c0f9061a0384046808f02be0cd4190812325de0a1c135839b061a038406f801707661db43b8833118563044097849f049e309a198c017065b2e5c181c36705b35fbc474428781c203e40af8335065a048c1cd80df011a023c4b08bfd172e3a340af9705066a038418680f9065a4bbc9e885370ece2dca091c0f902be14dc1869717050e057c19a80f901c2037c046808f00de0c0c1bd87850e3a0cd407c826b02462e145b886430cc206660cc86e905b1)) (q (ReplayFast.packedGroup 6 0x44026801b1c76018402f93f704de10fc24083ff01c20c7c1a6816512e6067c0c789e482cb0ffc93981650db208fc82086c120951b66802900f0d8321f42eb8a8082cb3afc75a85d710fa1e8c41d83cb0792512c0b2853e8cf33afc807823f2ead191e32689190db1185647384888b7b01542a345a3978640e2055c79f26aa09641eb82ed04de02ac17a8ca28adb28d42548b428a2f1e3c3cb8d428a033e942088fb089bb347c82d44b98cce23a4a07809888934884467444783de4fba1b0c0a1006203741b0956a887b3dac75382451f690fce1508ec687d301443d2948487ab0fdcbe143bf8be620e21c0d1031e9e08ec843436f86de15121bbc71b0aee43ba1b7d28113764bf21b0d2610f46014421e83e886bb196428b4351acee2e1a19bd3c92d56246a198c76f0eea1dec74f432d808a0cb440792ff263e09b419b8277278e0cc411a433784ee54443b88d0c8663170c2da985b04ae1ad2196c045063f015404b806114461dc412996de84db005c0c1818504da0154501956506371e7c492426d84da2722180c21324be537217cc72f030d0a1e26e980e84cb082410b92c48247137415c82a11f12130c7c64119892210aa07cc49304ca125206ad5ad2b69023e2f48434811b0bdc793826b068d015ea9d8c9680ab0c0408c8055002e024c1d8826b0736038406f808d011e03548b5833d27fa38f402b90b32cc619549cb80f9055a53a409197ef063d048e070805501260e6c18080572166037c06a826b2cc64e5c8b5808f011a005c08c93fd1c7a195447480f987361dec3bb8f0f2a66110c1f684870fce61ac2d0405780aa024c06a833d22d60c0400b826b0736038406f808d011e18f4143831b05f21decb6e8f0f00ae3d34091898f2a66109cac4405781aa037c02a8017011e023408c830100ae0c6c17c877b01c25b7478780230cb6024c8b5826b073618f49fe8e3d067a18e407c8ecd061653a44d68e830972123c215844b0a320cb46688c0519aa1b1c456432d8f063bb460342f981c2024c06f839b002e60e417c92eb036a058454988e88637038402a809301be0354180916b04d60e6c31e8057067a0ec43ad97150e4a0ab439d8ecd2396168c09cc5411bf9015e02a809301aa0cf48b58301002e0ec4135839b01c2037c046808f00ae179c35b948b15fa4fac35d8d1b065a0cc4247953281ab0154049826b0736038406f808d011e035409c831b067e0c7e2a0958886370c0402a809304d602340ff808f01be03841cd80d5027222c408c801707620ff49fe83451c7a1b9418d831f21660cdc3f38ecd06a2301463b81ed19390d463c187b9195234fc5b980bb2d990c7e02a809307360ec400b811906020d1418d808f011a037c07093fd1c7a09ac06a813903fe0ff439a82871af23b3418f84270e060d4432693312e2a1204b274351931e31d43f38b9d017e1ee46538974863f504c6fe889918e90c6e2f386b70e921c243538701063610aa06ac3010232015400b809307620e6c06a8345300614ecc14842b0e1a0fcc00c86b681ab015404780df01c2024c0b28e3d04d602340ff8119002e0e6c1ae831f06c20b74b30802d088e03542d08443090d035602a8093067e04641d8826b0736038406f808d011e0d4401280d486c30154049833f0602005c1d8839b0bce532c878864b17b90d7602a8093067e023c06f80e102ca38f41808119002e0ec4135839b011a52d44c78655004a035416e8b210bce52bc04e834d232e264206ac0172cc20a6c06a8b9725c21e040da8bfb260905961cd816486a300949b04337802e598414c82ad172e4efa198c67d0d4e3c3c1a2432d8602046400b8487131e06a218fc30100aa024c13593b92fde0464070839b283e58e45df93a30c5a005c24385a10c9a4a2a180c055012609ac3ed97ef0602109cb2742a7854e0834056430182320154049826b01c20234047842b24c60c048b5833d13c23532181d0a52c050c0602a809304d60464215839b01c2037c046808f0fb60fb409c42fd81260b861cd80e101be2322156c68711250a9e775855e815b02b412482471d95059600796028273005c9ff9003172e36f4bfd4119ab8a593c02a809304d608c447340ada156091476a40a5ab8a08c4b2740579fd24e5cc2b81ea80ab03e404780ad00aa015c21495c522a222742d3915280af03e402b8f052072091489d40578272015405680a5023203e407080df011e0ff402b8eef1df624247578ef9084e010c78082ad1e12059417094be82cb179cabe8dbf2285015e09c8055015a029407c83fd00ae114c9ef846d228624c401d910705fa18ac32782ad1e89015e02a80ad014a03e4046808f07fa015c817902d084e00f481a8dcb03ba05942f38e7307ca2c843aa8749090e259496e4165a05a405481e86ef0cf2136c90f92d680af029407c803b0476015c122910480af04e41068055015a029407c80e101be023404783fd00ae0bf4a9c94bf107a0a9c15787a70f3e0f34372816522ae109c8b642fda28e109c8a040578272083405680a501f20ff428c80571b76433c0ee862d055a453c2f38e731642093c3a4874f2e76097436c42ad855e475202bc139041a17cc05680a501f2038406f808d011e0ff402b94bf28c60a7415382ad0dca1e7c0b293fd1f45059614e948b2ca249bcb334139823203e40b240578cf2) (q (ReplayFast.packedGroup 6 0x6b4c3643038bce346a166c71b0aee1532115c0192dd508863aa8fae8417071429782e283bb58e411941d59e72075421e84cd1e7d075626584e51d39045eb8181171ed6133483a4117899613947b040af84ee01ce05780550c5a088403980af0e22045c04980550e26345a08bc0af00aa18b439e948f0e22045c0e5943b01260b7c08a922900ba025a08bc0af0e220154a4780932aca280c07082df022e5392057c62d0e7a075422980730e22036c105829d015e17a4326843516b65b441158d4508f25b5c5e040af841618b439e81d500e61c440ee8e7321e20b34a0980af0e9a1d4c94d822b068d02be73987110afe0c0c057820b21e223a2181c0730e2239cc0ea9413059a082ca0f94e504d624cc1a342cd80e601fa105cf2904d6082c039834100fd082e105948f0c5a4d541669717039e09ac31e42cd83aa0774105864d25d659e4137948f0c5a077412e825914b20c2c1a4879924ea1c9ca7280232a45082e0ea80730c5a39cc04785e916b64d54b68822b1a8a082c240828ba4d209ba115c1cf01c5082e31693552da22d6c24397ef04a20964b6b966b0fdd07560ea820b012618b402a822184d6559a105c6552e2e0754110820b02ce09bc23c8f1884430154ab294e4841701cc38881d50e26523c02a81dd01c25594501892505be345a0eac07300fe18b49aa80e3039e1f1c03983e50bd22d6c047948f0e2209bc12e81d3061a19543938d870f325e8449a86d525ea5dfc16696110ae223b478e407380e6151c397807304ba05bebf8854080e705bc388862d03ba0754039864d2f0901ce0ea816f0f3201cc397826b04ba0c0c28c87112ee23edc76b979d07c6105c105977f0ae249ac3c985a929c222244398f848417305c0fac49f2b1507560b7872f04ba0e8487f872703a501ce397807304ba074e96e88e880e71cbc1d0825d04b205bc039872703a643fc71241d38e5e09ac0b780730f8e361c12c8e2480e70154397956529ca280c070826b012605bc12c825d019a0e841818711022e0b7c0e992f503aa01cc99b41d59dae348a0e9c71100aa1cbcab294e502de1c9c12c825d02ce01544748f1909025dfc2a3411783ba074c08b416f8e5e096413583a106061c440ee816f00aa024cab280e1140653940ea909f1036074c16f41d58e5e05bc02a8a0301c25594859865504d609741d083030a321c4431c81d517c207d20ead4e50126077440d820b03a70b5c1ac892482df1d04181872f04d6105c859865504b209741d085190e2218e40b781d31c5a0754105c81b0e760ea20fac41703ab4c4461f837726fa30e20e9c30317c20c0c3978e730bd21d0432a96d902de42cc12c826b04ba0e843888e252dae0a2c40d416f8f061d04181872f1ce617a4859865504b25b640b78be101364c1c9658e2482df1d0432a8e730bd21cbcb6c822b0f060c0c135841708a6174412c82510a321c4406d86390ace2fa4433816f0ce6074c0ea821317c1075607f8cef03aa38441068f831ca907562f98411078e20ec926963b2fae08440fa41d381fe074c6ec8e291c0e38cc478803d108a1fac47d97d72c75074e31c841f17965b840e98ff104322f820e9c0ff044258ec4cf81d31f262124a0e41d3933e58ec10c8a1513663e0c4b5416f82de3b4c8618ff7216242d4478867703a60ed441d865d048a59fcb1d416f82de38746f782451cb905be0b781d520b6082c7c1917e83ab013c0ea83b5006e104c1e785e52aa220ec7fd9071041e19dc32e933b2c751e0e3a08e730bd21cbc12c826b04a20c0c7168f830fdd1d0632a872f04ba23fa39dc2df05170b74145828522c11cbe794862d00aa559a283cf4b211a3c0c0b88f9e860718b40ee81cb0e5e523c39d977704664ee4af69545036a004c00d92e328324b7c4cd91b5050a141c181473b8e76072c316943a8e771c44397826b0ea6222c02a809323d11cbe39781cb0c5a19549e1943a8e5f072c397862d26aa038a397c0551c9618b429f872f0396006c0658135256d1cbe02a80968e23179c31681dd26aa523c73987490e9e1c3466c894f2e851c36a478edb0d0609745904703ac522b42374d71704dd1b7e6018d9b2506305a36cc74924010e6e3cc92012f09080690581cf073619544c794b52e2e09ac1008cbd0db2507c0648a528db31b641c58373178a4f3c69442019ad209ac63f86612e2e0c3459e8981067235acae98cf92976080436481271fee42a411c968e8db31b6404c885d16951b66a5a86552e2e09acbab95d3063e0cf410088b08d8317a411881a887ff0ffc93984110cf10c7ea5d833d2ba50596137816508a6033c02a80db2aca025c9fb802f008a0c7c93986790bae10441e5883b24c21b048008eb1235e027c24091212f911b0606780552aca4fdc0b2831f24e619e420880db012e175c02286d91d563d540b897c901421b0477046d988a649cc33c841100aa025c01785d7079620ec9308045047e528c7488eb70d8310fc240834d2762138c864431f863e0ffe1ff8edd047209142088ee887ff5d5c2089754849b1e1c126431f863e498c4b98055012e01140e7806f18922fcc56c879307fe23fc3b883b3061a1b643608b7a8db315c44f9859b184a093462646c1a79a310a1ffc487069a4ec421f89e4863f033c02a8499092a5a041ff87c9090225cc1a693b113c9059622980cf00aa) (ReplayFast.packedGroup 6 0x1d063cf874091431e7c45043318f3e0cc2568c79f2b852b3e3cf9602849f1e7c12743378f3e0cda565c79f1ee10d7e3cf835e95771e7cb1c4ab98f3e3a7a55bc79f19b928463cf8a108c4f1e7c3134aab8f3e3cd23dcc79f0f712a4e3cf9422950b1e7c8e842ad8f3e0ab2540c79f26cd29f63cf93e094b71e7c99c4a598f3e34c2015c79f0055294e3cf8fe6949f1e7c5a24a1d8f3e41fa50bc79f2de128563cf92c88fff1e7c3ff49f98f3e449a4fac79f1a9d278e3cf908293c31e7c91f49df8f3e4a2a4e8c79f245117963cf85e4882f1e7c20b49c98f3e2c224ddc79f198926e63cf92bc93671e7c7a6499f8f3e61324cec79f2cc124063cf8900930b1e7c5f8497f8f3e5f024bec79f2f4118be3cf862e92f31e7cbbd49758f3e5f6a4b6c79f30c125ae3cf8f1a92cb1e7c9b049618f3e49624aec79f22e9256e3cf90fe92a71e7c951494f8f3e3b6a49ac79f1e1924ce3cf8fd280cf1e7c03349318f3e438a492c79f13a124863cf898492371e7c4a744758f3e11d2489c79f3051243e3cf983892171e7cad548fd8f3e4ff247dc79f2d3123c63cf95228d0b1e7c34248e78f3e5d8246fc79f2a151a1e3cf868690031e7c97247c98f3e246a3c0c79f24d917863cf8780836b1e7c0da42e184c21f22076c09301da0b84a7540ed81260cfc2a3879f01260cfc0229531085201542f08065035a03b42a09301091a28649bb454d925a1532373c79f1a090ea61d48f99027a39fa32fcd9f1b4e35544008be28c2f197c2bc85870b1a368a0c4c4490312312c6248c4d12b63f5c56c88df13564abcb398889110a30043e688c704d62fcc33086e70b9a305458d94510d92493c30b81b891cb03fc16e46e7989a30944fc86e728d1237e46f8c25189a1c7456c81c518960dec23d8c4291bf1e7c0c481cf12da056c06796d1286a55120c4cc4b189a30c42248fd72e7256fc4d588df02b61e7c0e5896d29c2544c2b88a032aca062246fcc31189a309450b981c841b138c106437586ea07e2467c3b30e121d7a466c1c327b10aae15482ab0879232669a8d5f186106e60dc95b091871e7c0d6825b267122b61d78348820b026c1c5810503f11ade04d81f88c9f1aac35985ce837b05ac3278b49037a2c02327c105020e331a299c1290f2e14946d645018a665b0a172c79f09fa0b921e5c79f0d6d0dc655584a91b490886c39921081f350a4bf780f8841b138421e41f983f23ecc74b82491eb507e61108df90a023e94456879f1f623d6c2ec8e9700760adc1b883fd041a193c7d288c3079652fc7cb883b047639e4150924d1efa179c5f88f871ce61a0c3a78cd913a207e2327c2211bf214061b8841980aa1094622420d844237e41b880551eb63ec410b820d1f2e3db4461805f008e02421b8c3711d2e3d6c039930886e3088404c8df883f317bc7b6894f107e3e9c18a81f8856f10647cb83711f6208846fc8f5b08323e5c10b82b7031e3a5c02a8ce48833088420c8df8856f08846fc82b71f2e106620c88c30bd25e4a20cc2211bf23a5c7ad8fb107ba14046208201041a09bc11d8f6d04b23df215bc371044237e41fe82b725e63e9215bcfb11eb6085c74b94bf04760adc7be862d0c9d0dc67d882211bf23d6c10b83dd0a023102110ce971eb62f9c20c822108a632ea110c637044203747d884190bd208641b883e51ce6120cb8a849686e301cc23f8a5a84433ec420f84190bd208641108be711923e9c1b082311f5108862388371044204aa464c79f17e239cc386874f129e336220ccfb1043217647d2841901ba3b9c23695511eda2f9c02897951f4d1ba6374827091873d6c0328073222d22b62368e96915701542128064913f3a5c75882b91ded22665dc8cad070a2e521ddc3bb1132413c12491aa91330914125908887773b0c1dd8f5083bb1e7c0ee429f85660a7c15a8f5688c30e8c40d445da0a60d3422e84611d89224e024848c911702dc5c2487b80aa59e2377c6ef300e40d2180c5f3060121de55a887182162b42433d79b0b6e51fa3d4d3db27690ee61dc80a10f511cf623e873c90bb1b2437b483f8bae2e7a0ccc5d7122504ceada890910ba04cc0398199041a3ffc11f909e8267104401e80db0a6204cc41f485d921221462d180731509212627e94c0908b498cbff483980be530c02a931c90531bb410d9214904b14ec21940d381a61252410c6832fc9178604983af26b1039627385e101c92036b6f88e88ffb084c50947fb8a463dba3fcc04109ce1712223ce57262d061e0e6818683df111c0f784e5099a47da3d5cf9b23720a24271920888cb0154048446188ca11822e2c7ab0b891fbe206805128891fae1d792b48fcf043cbdb92dc8d471a8c7bc88c28fa305a413847c585ea4a8a3dcd1dd27491ece1c895948f4b06cc40988e48f0f375c7438e1e8f0731cc7028c988ecf33f42e68d2c82cb05943ed436180a20d823a0c5cf123260a43ae473da5f2211c00980152a691cee2cc949e8db71ff4880468f838620322bec57d10e10f1e36d868e803f007c1e3472f80aa10d2395c0552b391c4602a93528417161410546cf8ef61b3a339c0632bcd19761e2944a8c7b0154b6846378c5a4d522f2c29d21f1159e47a97308807174c2014563af2e4b622a6c1db2379105e2f5872a879f14dc3b343c7802240321dac1df27010ea631b85628743)))) (q (q (ReplayFast.packedGroup 6 0x4d6cc0986c32dba0b7c87e95a50d8a520423a46c580aa0b9c46a97428d875ebc1a743178a1e015418b863f894633b2295c52b1ad915a62fe97528a6719544c786af138914ae13587c712a5148654981868a1f072c4e780e301960324186985b04d63894339816d2cc61812040c081136d12d60e5853f225a505425a815d0dcd02062958081138d13de29a852116a90eaea1889b2862f33cc197831716310db62f389e90e9e2ae2133cfe904cd048e7cc828702460a845f58f8e86470944038431984f22622183c07104e1041603093a881030c8cb9e4071820a01c45fa8c5b0102317c183838506da2dfc61492e3189d0c1e62d8c4f18b62b740e19373106a22342518c430f2a033431e8b7f2dc24df44ea892b18b1020656e81c318b61e5439a83870f16127c25184f7188501c61838105010201c40e4879507460eac18c8385093e09bc27bc82f114e5b8427b8d97132a50ac9be886516ad0c661838071010204141d1826f075607243ca83a32dc20c6427b43ab8f2a1a3c1d58b5c89ef015441a888d0b5213dca89882289ef033431e937d0c2d0c6631d8bde860f0c642b484f7020a05240408071093e0c1c299863f285249a433583ef0882006449a864d07a21d7c39785710a32143cb9e94e08c7f4a0ca149269230a05a41f7844100e61c9c3f04533893e0e8c5e9974b132a2d246c29375285214cc41883e3198e21cc9d092831a010c1e1838c86863313dc0a48105010201541d1853b0daa545435f83188c77072c02a8d6c8ad3072c082808100aa0e8c6b644f7820a020402a83a3139e04141d18b2d010201c49858833115e20c4463873500aa15a431d84f70a3201fcbad834689ef0414040805500e21cd41d18b2d03924c2c41888c7106622bc2b4863b0c1613dc3ca94d10df61a443b486750c72545cbf8463b8c160e8c59681c90f2a59ec2a094d10df601fc3b486c70d861b141a486751402281414e863f0c764b422b4c10507462cb4040807100aa324424f8d8b2dc21504146807f29c20d245f28025122913de08283a3165a020402a85711ada59e40d394e10a32105643f828c80e3323c066810516b20cbc04083a3029201c420a95af0c7a606220ac0812dc2323a03cd5cd0d6d01c60668b59065e01541d180711a1201e431e84150a3255c403f8901068110565ac8127065e4c2c41888c7102a1f343cb88cd0f5257344808da528821b244014079a61620c443995af1b322b849d0407196b20cbc985883110e6015403886d70dc236946cc8541082901c602a83a300e21464ab886bf2a2901c65ac832f261620b440f883110e61f345ac832f0386283450583a30cd65b84a148d9907c60fbc09485692b664e4c27d84f71b4a01c403c86cb0d9a039c3e492750ba21c9c39292831a66367c91b94d92739020608289d716b2323c6b8832f0f2e14d404094e12fae127407f8d890cd624546cf85770af2369c8e78be293af04140e489d7065e2b924ebc9d715cb128c59f49d7820a128c640891d105e229c41a866b13ae35d4572849f1ac92b96335882b0f2a24544748d6f15d24b7457292e321412ba633588e9086e24546b783a3192e461457490c92a2620e48e74ae9a9c2506ca1b8ef31a552b963ec888d00e64b7439392e3178e543c4958cbf1f8650da4ebc387093e50ac6b289151add1afe35386ad12521abc03f870112ba0d043e4872703fa1afa3d8c63508e914e67e689348633323c29c830786320c1c64043198946323a183caf1020a01544eb830d064a0c6463b8c790dae4a0cb3c8307192623d413c8c7b0f62544c5c649d780aa0414647879515e2070c0a48393106220d43e6888d13ae322c09485250ad2538407f857121da2e34adf892b1b5a324c646892118ed275e29d8710820b275c647810500aa128c6404105aa26041229cc49f190d041629c89d718ee2ccc0828b8c93af09ac29c8c7d1962275c5de809b2a3e2b7e1c581f893af033431e8aed1aa914e60a4853915be2b9463e89d71aaa2ba45758d5515da19acbce83e31242354c6aa879313ae0334b70863d1aa22ef44958889250621cc9d08cf095d319ac0668d5515d218f4576c4a31a792bae24f8d4695d335546ac8643166607147c9849f06ee351c48a8d5293af2ccc4eb85352dc234f2572c33f0fe914e629c826b191e073c2518c810b83033c02a80e28a731b945998c7d1aaa170469e86090a7234f45998b2d186a02042a39169281a3a022e0c6e52dc235445968c35166635543c6860b0b822b861f1942895bf355c1358c90921302b47544741a79218043a04361a2be0d848ab41ef921207bcb91843c84873a4c12182491ea924260f793ef087a132c7e5479f8f060f14099879f00e6427c12288b1042219e226ec79f12110356ada80d509b92b5656a8209042e43023cfc79f0412085c7694ad5a10a08447fc479f9d7e0844754414f829e3fd23c1c0ed013210a40328427063f03e43ed40ed812603b402a901281db03b4049879f04d60154ab280cf27ee01543ed8ba502c903b6049879f04d60154ab283b1019e4fdc4228a0301da0c7cbee853f2ac2475caab8e4918ca0ffc4c793d50f050c7e049879f04d60154ab283b1019e4fdc422831f07ba1f6a18fcad5116225cc1ff831f0cf12b566c68457013a5f34bcf86548f3f4d4404c46478f3e191a3e2c79f0f89) (q (ReplayFast.packedGroup 6 0x196c5ea86c70dca2df4b9986fb119621d43c68ac128b2071493e94b1099a2f4a28ec51d17a51d5e40686228cb7196c8948bc48d1f0cd43649827024e07b4acb465b97b2196c2548a4a8cb7196c3b897f08cb72df4bf887770cb6188c5608537038a2f643c680550dca5ccc19a868f1ede15c43c88bbb10325344348933b0c721d5a3c8c0552dfd1a3e5608623112220dcb6d96ff1775188eb4f8ac116fa1a3c3c8830d10662eec5ec84a3178a53844178a4b17b6188c5ea975b11f20d0401288228c4720cc5dd882f14962f643118bd28d1f20bc5258bd910662eec2518bc50d1e2f6a419c82f14962f640e784a30b822f12417c4a917b11e463c88bdb17b212a43fa8a4a8f235a7c4178bbb17b62b045ec84a922523eec525868f8a762f4c5ea8b7d0c4704a43c9868f065e20c4a7086232912208c3c883e3004a5e72417cbd9095244a47dd8a4b105b015403f481983860ccc48e8835111a14dc41185a8901b2b0419a8b7c90075384a8f46698c9a192c29c46658cca19a412881490c363f342f396128fc31b9c3bec79d23d1012e04d804a8dbb041c0858afe8da7041c0848b948d33016c02e89e08d1330c46d993108cfb5f0c34081308c7b04bc55a887115b918c6a4187128bf737c46eb82471bc1126e02d849a8b27005c95c44c3806a5aba22fc9b10b1a15e455742cf8996133421e41df830a23c4011822f1339077635686a7125249d20a1c14304e103de22f83af059e1e6c34181df0986117c1d7826b01ee0bc42da81dd0fb5077e0ef8939019e0ab2261c45f075e09ac07b82f30f361a0c0ef85e70e9224e42f040f7859e1a0caa480f7068a25fc0ee445f859e0d2416786830d5a1c043cc81df08be0bbc13786bf019a5dd413487272c8a18c222fc29701ee008c50a4451942201fa196c1eb254d08be12d822e861f1a0c18785b50d660cb414c8023046a1f6a21cc5190d11105e229845108bd0db628c975b286d0cb64ee832d24664f3c18786b30b6a053c45682f126aa50c2196c15b029e27744f98d86861f053ca9789dc852b0a540a787490e9e04e42f0830f0eaa063c2f390f100b20d241968cb8861f1d54911863d052b09c43a4874f027219ac2f0413982721d54911877b013a125a09cc1390eaa488c0c7867d0ef6005c97589252466506414a92dd16810a560a78755031e179c00b864b0efa15049758139052a1dec3a7830f082e0b4cc2d88da861f1d5424341398cfa1dec00b87490272143cbce41398eaa072c0c78073087251cc91882950ef6005c2f38749029e0274329830f0272130c1b689372d95130e2888061256911de64b828904dd10e633e80170eaa4d24923978f0dba4f4c0c74295829e005c14a85e70c961df414642958cfa005c2f38755029e0f9414a85fb2f1e173c0c79363061e0fe422e8d8e861f488ca05818f002e27bc9f542958eaa130c28c814f085650da0a7c14f002e1d243aa86a70d5a1abc3cc873502d61ee44ae85e115725dd4c2d97010da6260c66c978f279e0a549a496850986164c18784770871130e830818e88ef26541e29675246e130c879823920dd10e68be9059047243aa187c4770d32348421c830f0fc2135426091788fc334042ba8d068b273d0423b8d21232245ec8c5859322291ee600b893a8d7f09440a48928830b0974b16414f8d4e1ab43578799002e053c39393cf030a2ae44948b1704e2266c0e587b8830b053ca0c86af279e1c9c0c2923313362c5c93a4185829e1a9c0ad8727002e1ab40c39545030a25744948272830b053c0ad8187279e005c3569817103225020a7c14f0d7e27720a7c6bf0d5e1a9cc2d81852f5e47740e589b3029e27da0c2c185002e1ab4357899b0c621f6a0c2d38d0d5e1b549e486d703060614a55890b0362230c3ed47ab868207f464b46bf8d7e1c2462b46bf8f324a9400b86ad0d5e1eacb4287e10e962464401880d01260d040fe89d50e12005c35f8e8b1c5a5b5c260824b048e3ae2406c723039a50ec3ed48038fc21c8c3d5826f039a5ee44fa87da8fc3005c3cf47ab802e24ec38486a70f324a9438081310d5a005c1fb87c884cf099c4e447a9808e49423cfc93b12b91e5e07786ce8ed3019c10246e782ae151a157d171206e0abc8854289943a0d1a106c2891f361eac1068fd48d9b146438994368d872f44a338d748d0b0ab4158455788464eda287c5e70e9e192c48d85ce89ff261422ad61308ea532a1eec75508ea57ca18dc42310cd0c5e34289e3260e13fc2ab85e0829f23646e793d681030204135850f108a143c040826b00aa559406f93f71222143c040830d30b609ac02a80172166598c32a93970d8203543cf90db0b4e2fbc47f96e5286d020628780552aca280c00b81cb061a02040a783dd062e1154315922f0636551218bc6df0ca9053e04083170a1e015418686c30dae33d4023814f1a4e352c251832f169d0206287805501021b0ea6b84b5894655a2040c0810a1e0c3402a83170dae33d402284b50d86063a365ca0900e11b0e18680550dae33d400896dd11fd12d602a86d719ea01141a7952b09022032040c50f061a015418b86d719ea01144b38047002e122436184b525fa14fc04090da896b0c3402a86d719ea011450180df03965ebc9ad8dcf1fc61c4c25a86c5af2a1f6a361c0550dae33d402380450022280c06f81cb2506) (ReplayFast.packedGroup 6 0x10442e383530dca1a6422984690c4e3c4a34cceb100863c5477b8217297e20fc44f85f310723b2a2e3cf0b08223ac40218f1708d619c440585c70fb50d4ea3c8f0b1e2a104477b8eb1042e1a642f38f0b1d6207e444f938709c64c4c1a994928d33179ca3c8f0b008a1eb477882a1297e11a4789869908c9171e2f785f31d9609649cb45c583f2599c15c82a3202d157e2af814b8b32052c8424599848e33fa24dc061093515562108a128a6701244bb446588ca025a259d2ef034e1e6c00b82710cd612cc0ab85e70e92253c29983032632294ca1445338c5a18ac913881c896709c43cd84b30c5a18acbd6914c896709c43cd80170966179c36c44b384e21e6c00b90ad13f61c4c32688d904e250a42138e252439113e33285468743171c2dd8652873f239c492439d8e9220ca1b1c09901db45ac8cf8055012609acab2946b01be4fdc0b288b1120e1fa40768c850a6e1fb218bd64727810bfe82590012082410c40c8e0e85f7008c797829882e32ecc2518bac81cb12a46c040bd807a1d5405e80e50fc25122072c64d0c9600f400b87530eaa42b40ab40bd84ee00f63a98755005647a43aa8713007a18ac2e185b5002e06a201ec02b007a5c5c3aa80bd0b6619340728979064e12744cb40e5911e1b846bb884302e2039416b417199960c9a072c6e105fe01fc2289495074102f601e9717002e0394b8b803d0eaa02f2072d199111d00ae4169717007a005c3aa802b0c961934bc2854113be113a015c055007a07d400b87530b3e52d407285e904625c243e3856f00562b2a072c98f00e61d347d6803d03ea146402a97170eaa15c421780e50a823b5c4e2809b17224c44a8f81f881cb00f4b8b87550a0602f64bc844e815f026c41180418dba609201ec0170ea61d5401e864b0c9a42b4020815700821d543a9803d0c96005c32690ad090601548ca872e80831d543a9803d0c96005c32690ad1a2500f60208755007a1b3494240418eaa00f4389882d073d00f60208073007a0bea020c9dd007a3bdc02085e907ca38ac75740418eaa00f47848f050baa02f446a87351df2010477f80af0cee133c41180e5073e1b9434f91f90b3e22dc0028549096503962ea80550136377c14e86a2808300f477c80bd11aa1d4c3aa804102e20e7a020cef71e12186cbb883170976208c7778dc9008203920b8c59f0aaa00f477b80732e2e0d8c8a18bae815f3c2477b8ef91dfe0b0c33b87f8807b1d4c3aa803d2ee2151c3aa88d50ea600f4bb880af123a005c4c780b980aa50241f69658815f1d543a9803d2ee202bc0e585c123d102be3aa86e6807b00f4c2d85410a3202bc3aa861b1dae02e49e7853281731664c2d87530eaa15c41ce945701721c2c0e587ff11d100f63aa85411dae186c28c88d50ea615c439a803d073a026c41186e50b8a05c440187f5122117163528cbb21c902f63a9875523d100f62a087550c3623543a98735053a43a48f38317017a44fc89a923d225e19dc01e85c4817b1d4c3aa85410c3643a418b829d017a2a7447c851d0172127c52848f9816e02fc54f8aa1146e04a45d140bda3ce23543aa873500e65c5c05e80bf1f8e08fcba590cf099e434a05ec51d017a3f1c11f90cf21a619dc47c46a5a27e1a94897491d873e3cda488ca470a3923e626785c491ab0ff446a948711b74a1493f841b2295235646a979891b309648c248d587fa1d54c16948729ea5da472348cd99f2127c67e47e9a80a2cf23f1c30d07e661523e0c0310ba6107c6db4401a17e10048a2468b80864a42342c041007e556a121c2431d263da411d8f8089fb5dacbb7444f889e4f5a1ecc2930d160a5a167c2cf240613947e843bf853a1a1473c400d89fa0efc0068423290e014c8398f3d07b208ec87a43d988465eac1df84fd001a5f741ed801300a6521c1ec85b52b6e3f4490191ff1cf641ccbc187e3249a08cc128825903ee42da3b5c2bf058210f2006c423272a108cadb84fd077e5eac3b588cd240647fc00693f91cf50036839821920e6178c79e803b1fa213940b982c51b2249dc3f4800d0f82030606e84710181233621180528ed713f41df842300a647ea27ec42309fa1daa239c1cb12c50efe21197ab07b20f6c02995b72fba485c2d9801107f613f4466847311aa0efa239ceb920e211cc3388d68877f236c33882491e7e3a7416283bf1d9e08f4bca8ee291ab236c10c88d4919b108c02997dd07b600441ec85b307f613f446688d911b7092479d48d9883e23561248de8919b385c20f9070918726143a788e70a1d22bebf9834887e70aec1f948ad935a1bac2d183108e0707e4b6b8702912b01543f5487fa8524ca2438c35b0469219e92e906890cb261432888338e9e1782417c073101e0f5a411cf591d2a09147cb4819a0d22254425480d8d3a10f23abc15730011bee14e809b056100de01e80370086375a36ec6d30dba2afa36fd84515ce0ccc61f444f9dae23620fdc1292b8d07d60fd830d029e3b5c227985b0dbe09dc04081f4889f113c326864b03f6053c1868623802e5e12227c59b03f6053c3cc830d19ed07ee186985b0c46113c9eb859b30b6005cb63813903f62514a32827682734f2409c857e889f0c34c2d844e8cb71d2c3a885e083f7004400d81fb1279188e186985b111d09560a8822304a9147632d8bd50c4614745ec87570c46))) (q (ReplayFast.packedGroup 6 0x34c01a80311d7e19c401c80370f4641a475a842307da56bc75d40d3806a00c401c8037005200bc37295b72d62114c75f8ec1083e19c403b92610fe23adc23e843f1d7a35ec2b98d7080ef107c42c889b095601dc2d54005807200dc014800501a600ec6f691e70bf5078e338927110aa1e9c0f185aa81a700e401b8029000a386c8f38786800b00e401b80290dca15c4002803b1c4211c406981e71c3e1ce470e86710ebe369a0f3c6e51c42034c2b8802f20c25ac423f8e150456385c08ec11d06360fb41e095a119c207c208ec825199a07c2069c02f09ae132c70c8e17063603c470e8e13080e17542f8925b0f46226c3088671002e387cbbc80d2800b00e401b80290dca375c6f985e3000a135c2658deb1bd20c6c6f78de50be2101492d87a311360f343088dd90ce2489cbbc8df0800b00e46eb8037005200148308def2b3219c42378d88800b00e46f98dd70ae200dc0148005000600bc3728453023a379cb5c83d103ce37a4115c6770209079e6f38dd71be6178c1da8ddd26d651d445b880924c20a0ca51843b0696376c2a4887f07da07c208ec453005e1b94bbc8443087e566408e8de9260e07c42db85cb0cb24b0c929411d8cee37bc2ed88bb114a1ce42f186710c92079c0f185af0c25041600280030b6100de01b8de31c2200c475940918f32260c2f04039805200e402a8091233e53aa048c0390122109c02a8017005200bc97f811d2752198c3339696812300e402a8017005200bc97f809129d6007c8cf88f681af026c0a7966c807300a4082803901ae44f49f640d7a33e08ac06b94068457005c8d68cae80730414014802f019e08ac8cf97cb00725b94030849706c603845674363802e27bc0e5844b08861674b284105805200bc04c80cf020a08ae04d81cb11f9041604c80292a6200e606780390d521ac401fc0172e8500e6bce81350c3500a601792170cba0d8c01483ab0d3e51e4214803907b611f430d88e92bfa124a01cc3d90cba0d8c90b83ab0d3e51e4014802f28ee5f742d985b50b76186c7db822b0072122c21f94770b765f742148617007e0074082403fa57211cc89e4039807200fc01d8ea080733af401c8f6487b319741b1921707563bd434f43ab8a3200a490b865d06c618c4389802f07565b94212925108fe124a1d5c65d06c6485c31885d107b210941d585f107fa000437286990ba619c4308889b0f460fac27795ae8ba31744318c0290a3219741b18631242d1746014803f104600ec32e8363242e1b941fe84251d363a8c20cc5f1042e17643d740298cba0d8c90b80010dca00a42e884190cfa0ff4212869f0d4619e401d8e9d1d463a6c75285df09e21b3233cc00107b219e434c83ab09e2174c366c6710be253dc1f546a38ba21a7c01492170cba0d8c33e84252f86106401f83d90cf21a641d584f1098e540a34fc9e7007e41aa33ec5d1005219741b19217005e520c1ef83db078216cc2dd964b11d25e7422197692172525220cd217005e19f404b865d06c6485c11885e90ba200bc212801708324fa233ec65d06c6485c1188e3a8ba319741b185d1242d00a632e8363242e00a42e8c4290467026409ac011012500a690b865d06c6571490b802f0052022c09a8464805319741b19217233e1a7c33e95a1005217843ce8093242d00a634f979d242e19741b1869f0d461dbc4dc80290da251548cf867d252a1b9489e83fd04661954851865d06c600bc42385d11f16419c4c385f10ce2184444d87a324b508ce1e8823326891a9621294948d47485c32e8363233e1a7c33e95150daa20143cc89b9096e00a435193f900aa4bfa351c799130625ba33ec95d0e0238e445987250cfa470a34fc65d06c60f042f58681002e24e234ccec100723da233ccf6100723ae21eccf6700723afa1d5ceb500723d7a1b1ce991d6600e47ae42558026006c4cd8946836706cc40f8254855f1f8c15743238dfe1c1411442fd864609ba17ad519133e3b4488981b48403431c02d90de82cb4d7c17140f38c6a21c2076c5bf0b6e4a9c7f04011802209acbf780cf13a655943f54011839e09ac00b80cf00220d7c3f587db116202941ff80ed12e605941b18201296a263c46682fd19d603cc0f6978f056231ca076c7eb0fb602941ff8011002e0bd44c280ed068a1e7c1e542f58fd61f6c05283ff0022067c501836318020bd41ec82b086bf498c2fc849880231fac19e8339019e09acab28a0306be0044b548239aeae19e411c82451dd1004600897570cf208e415f8f7e80231f6c42280cf039e1a64008804707fe1a7c9d8948b02ca0ac44c797af07551a663ed8a032aca005c48b802d11be018471d823107fe1a6434fc9ab05ea0e2c3134699831e120450c435f8672005c0e7945d1396016448b8a5885eb30047c8958703f10bb6176825904de20e4b2d82f505ee0bbc1d883af15760d7cbfd462780b6427c234869f2d82089c23686270d311a7e455842a8d3311a402d89eb213e080404946278132024c039826b02c9171e2d39048883327b424a86810d0603f21cbc05f08c9016e20c805a846711044f6405b8132016c02392530b6a5ac4a4187db01c2025ca5b9565100208d4119835904d60b740498b2f13ed016eb5680472d62571404b805d00b6274404c839710fe1f6a234c783213d0d4ea3c8f0b1e2a3bdc7588217002e) (q (ReplayFast.packedGroup 6 0x9a20f5c05503d9079e22f8bcb094e2fa20bac2e1043e079c3a78749073e05d423a81ea845742cc32a96632e9907c60f88fdd1f7a13247e741f1ad36138c73441e7843e0b842f3947903e2121c0f3421f85c21d54859898507b905d602a880f07ae20e4a3c806507fa063c10f823d0a3a141c11582391fca0d3411c817502ee085c748422b831e51e4672835304563b7211ec2e128f2179c243862b2dfa2192115c18f19ca147467d834d297e05d4748421fa8f2114c04e845683e318ac32841ed896609da0f5c74900be1d3c4b0832d03d61d542f3809904d61dfc144836e83cf005c2f391f10cae2aaca6641df91420b720e8c1d12366077c0ae8ad10ae248c20f1c50b251a14520efc1df0b1612747dd41df8a3a5a442c3980483a3074424e84a3132507460e88d670ae635920e8c49f0aea35ea002c97107e600147614179816e29ca069c17901a6074463689690946073c2e08c4a81a705e45c381df18da25a4a388c6d02f22e1c0df81e31122034c2d441e3906e54f408e8c3c82f305e44b48c6c832f097411a87230bc105e663684a3016a312a0a3c889110e1f343ea8147032e05e20efc58718b907466368c71187a2e1c1c4921b0952299498880d38a323f5c388973a816713f4bb68c0080b32d3c02c8b5301a62cc4059851d287a12a41c48a372622128c28c8b3d00aa10cc1f6899481675ec40e580b2837b200423240d3af62073c059cb4f0946170459e405980b22cf42518b4e80b32d3c0e880b316a22d3c02c8b31016a1474a9e8835111a26345a4408d8a3a026c046405995b62d3c02c860b0c1a2d440598b3c80b3078c1d780d316a24dec02c40d380b22d3c3c681e3061a1e6c19c8b130d925ec41358aef0cc21e940f687f31152231410f86750dea08f431c8691100e1c643ac40b583961702059c0b3016a1abc02c40b5af6202d44c08058816b2cc4bd880550a3a248c7df898f2812023c28c9347169102ce0a781f50f32248c5a480592e162cc48578b4d0ae653844ca89012f6101665808adb03c202cc05a81bd01a614741c58eb1016e016451b40d3831e0164bd840b5816a02cc3cd8b0103c60ebc069838b06e61474591872728324d6c3cb85e081a702cc58081e3075e034c05a879b15b607840f381f10e4e1d343ed812103be49120f8c79b03ce2b6c5a787592096183459e889500c9079e56d8b4f0eaa1d2c4ae8b510c16052c82541e3969e5c5c0e8c4a9146d034e01a80b501661e6c56d8b0112461f6c06998010eb2048459187230026006c1b988bd08ca5b5a069c03503c24d8c06981bd831e492428e41218f3660049f3875881a71e6c473874b0bd61ea435d8ab92dde306a05ac0b5006a583492887db00262c5a05ac0b316022b6c0f080d31d6202d428e80b7146e0476b8b8105839e170400840b581a61dfc3bb80b30f362c0456d81e1039a616c05a82552956060c58b82670fb6189cb6b40d38eee02cc580838b06e6147459181cd285e095458b40b58ef607345a48b0104aa27cc58b8b230fb60dcc15b903f0242139c4b6904e81672c0456d81e1166209dc1378c0306fe40ac04980b3139e1472059cb0116620dfc5a7879518060e9c41a882b0cd649a445784370e321c940bd8b4c816302c481d408d837a208a045d79d236500e64c8834c806b005c4c786c1005100be046896c805308c49b640098bf61e1c12482451cbd001e15c82b303f100161528eac80071ab49004001805200bc3728039006e00142f5918724a2114c00180310076001c70c800107da38749e98e17001238541f085a71c35002601d8031005e4944229918707fa002470f889d0a66386c0828e0a801319c43f8885510b602d42554001800600ec01880390dca00a40028037230e00bc9288453000e38641fe80011c26022c70b84f107ce2134425886310ae00248f3847d1c3e1fc470a400992ee386c0e88e0a800f00ec01883fd006e108c70e8e130be2496c42587a310ae226c00397791c3e174c4df40079c2a47f405994a31c3e18dc7044003800a00a401c8037005e4944229918700061b9401a8dd7000e1c242118eaf1d7e3ad410d90690f46226c90a85ad0bbe219c23f8eb6800f00e401b8029000a00bc01a85eb000e0f841e44007805200e401b8005006a461c06983ed27a63ae475f83f107de375c01783fd0bd6002400386e524d23adc08e82d30e0e1c0495389771d520ba475685f30cf6078c24b8663002e0064a7385df1d82187c66141e38922005c47387c90d79047601c8037005200148c3803501a63afc1f68ebb1bae3abc10d89d481a700a401c8037000a10cc8c3408ba7a6022ca394035a30e00bc928803501a604746f493d328e60fb4045c08b03625a0208ec035023a37ba0e8c4c12a11047601a80d31bd6461c017925108a60ff42f586e5023a379c0f18df1113a14cc6f68ddd020b130433d8104823b37ac1f085a71bd9034e01a918707fa1b9438484231bbe37bc20c8de480ef135c3964005800a034c01a80311d8600e401b802900ee3b0483091e708fe114c75e8eb7023a3ae4265822a80ef001401a80311d863afc2ea80d307fa00e401b80290dca19c40f3889b00ee1ff42d5861108a611bc22c8ea9043617bc2f88ebd1d6e19cc7578eb50e7a157493192432abe108c75c81b504a23f6c8ec8ebb098a01c40e841e7800a) (ReplayFast.packedGroup 6 0x1014c1394412b4e0c8437b810300de4314b41419f823a31bc0108b8507222b8c186959518b5008608e8c6f061230ec57180210fea094c069826b038a14dc0cf82d918561c741bd847b18b50b663b6876f278e4894a17859700e6315c2a08547293e185443d9192833f0c2461d802115c61fd40698537038a09ac12987710eda04746378c5118aa0f9c73b8c2b05b250ba010c3091876004402a819f00410476184811d18750c2662d8ae30a5e0c249a38b8486132b8c18481f51e6231ba184c31707ce16142c38c5118de0c245c2431790d22b8a184cae303ea072c2cd9223023a038c0c78c3b00de03fcac29636852316d42e1862b13d9099e1fe82650132398a132ce6307fa04d47318225af3a1dc4a1480e11a1508862e18291046d019600c806483fb18d44de41d9894a128c51f416f91722732097d30100fd039e4298f99050e099462a40578f3a5dc201cd7ef2c7a126a019cbb72c4a206a015c743062d006602a802b0bd210bc00c807f00ae59f2015c055003201fc02b802b25b6598c328862b006600e402a87c720da15ba01cc055007200cc217802b0ca218ac00c807f00ae532cb318073090e21ec3e385410b420fd4281863b04d64a9c29083090e2e516c7f98fc6806700ac328862b00aa006403f805729964b6cb31803909060f4c211826700aa1f1c03f8541225a00cc7268e250c2e072c3b4403380aa01fc2a0912d0f8e21ec22983fd00663fcc38b836080af00ac00c805500fe015c2f3832280af00ac96d90b30d82015401c842f00323edc30d807f0a7600ac85980730fea18ec02b803900e612044aa8c9680af1f1c1b3826f176e09449be8071096e185c3a14033843e5bb2015c02b002e00cc3cc80390c96193400c89832f0a14e44c297bf04dd00ce00c87f4805700cc02a96ff005500ce1e580388057006402a807f003200ac2a080332e2a5fc2019c0190056150401c864b0c9a005c277805500e626143a7841901361aec3408683259e2e4494081f9194244e489d8e45226a44148668033099a039c0ec8071044a0fb418d91308073015c00c805500e61954a5a898f074200ac14a87c7109e00e205cc53b0e2502460e7826b142d015e00c805500fe006432a802b0742015c3cc857f0e1d015e4c780b90a8100660828429025e0154039816f0c9a192c00c8753090610bc3e3854d04de4b8464b8251004a01c45c8809b0e0607e4b6b810910ed0066097816f0c9a005c02a8d6d034e00643908220803304bc00c971500aa01cc64b826f02de192c326801708520244457834700ae07f42e783c7299e0f4c836872e82df263c00b805502de023ca04416f825e01cc00c84290876113c22b8025250605ba22bc30d06921e64c2f977f0a32026c2b88fad1722200c0fc444f825e1d34392842900e600e221dd4b5002e04bc0398341068e009421d89190bd201542179243192d10ee0978025131e006402a80732efe256c7d6808f086a50fc423442980aa04144e740579c5e015a1e5c0552d1904be02a95130caa04bc2408105051504be09780730699099e2f4823109061f1c9ae412f8c2e195402a807317c204146e18bb704ce5b5a017c12f10ed00661e587490eaa1d3c02a802f086610d448d823100321dfc4744019802e192c00c864f013b04141a4402f8796005c07b87490e9e179c384809d005e192c49284190d020d241a2854104d65a2a04ec3cb002e179c02a8429131e02740d444298e12005c07b87490e9e179c3258419068a59e47f04419804a4c642a043cb8bce005c1e59663216625ac35a4407802e460a10ad057042e08546f743038bce0c0c328422184425d0a202c32103710a2622986551b1908f66e4823d05760a221f8d1111ff50fae51f8a4314620934515438984de09440128c9707125ba451286ca87cf15c422983e70b120fac3cd81cd0272240c1f893c7031a05644cf840508ba53942314405a6c641843af43f18ae2063c1f343eb8b060fa617e827687cf114caed43e1a722536c9c443dd887e249a1edcd1d0d1105f62c680b702f90f6635c8ec682bf17340af8c248793097c93143619e120d8472943b78a4647bc99387fa876b065c13443ab812a4d340f740038f32000a1d3c5992d41035e06b93ea873f0c849b243898e9e0e7a0fdc51f03f50dfe2ea8828845f06ac3e240ab8c5a02aa0f1c62f0ac903d607a81e2814f029c117436f852a0c3a021c04309850d8e2f586fc803f007400f400f85a6026ca6982950e121504c019579001e0c3c1a2813706161e6c95294730d8a50521a9d85f0bc90d2e2e68566865b192c323431b876e0fa2174c5972f65066e2bd819a857b296c0da42b995aa14c210fca932a8905d602f8055043e09da02fc21f04ee01cc1378bb10572087c13b94b7008e017cb6e8839043e09bc128809302ea5e742e482b700e10ae610f827700e609bc128817504fa017ca5b88392dba011cbce89070b9223fc365421f8572087c21481ea85730ae404c87f50a8e0ae60ba842700aa0ae48c0861b0766069c24c42b982ea01540ab42b7a2ca34fc10b8ca885130a9415e8f56850701549a84267887e489a108c61717dd08264118209042e08447a942099ece08247bb423d887a3b1c1518dc882eb179c27f947902ea087e04981eb00aa01920f5c011013105d60ba86e903d6026403980df089e))))) (q (q (q (ReplayFast.packedGroup 6 0x616c00e8b592fd6053c6d28271004a2aa4b709429004236641f189a28343067c6aa417d96b236940128aa92ae205f408d8d33111217343e68d0928a20c840dc827911c9067e012987482cb165c0cf4145804a2aa40e396e11b324df40948d9f028a15dc0b24125804a09c2080c1c1015700942508aa8804b009405a8100804b00940558d54804b04941868be30202006401281c12e2e369c9ee8591072216948d14125824a35543c88100824b2f8c01281c1024a56bc4ac412597c600940e0858b30a21c44080cd71004a12740e040bb81364ac4411407999aa026c9588ade804b009405d80110fea0094008807916b236942a39285018f0cd401040bb8f22009203ccb590a6a35c2012c02503961f5c05d402581762d646aa81c317c600946d3878b106a223406392ae804b35545f1838501762d6448a802500f1031e5ac95af0a6a0f746b840bb9aaa2d6400b8d9f03662f8c1c280bb0af2507498888352b5e55c429a87d91ae2543c4808cd48177367c5f181531aaa0e140388b5903860e645058da70cbe1e2c1f08581017620d456387d9266604041dc8125018e06820d9cd9f1aaa072c0d981d725be34ca0ebd36f00e106ce6aa8b590ae2166c6d38387262214d431d8d70835f1c9495f419f87da10fc66640c5818a09440388277018a2d6412880711552616c2e692ef17c634cc0d180b706f2067c40f81af1b3e541494c83191b4906be128807115524e0c25081c0833f0de4128807115521f4c9b4920503824df46cf40c5860e3eac6aa985b0b9a4bbcb8b8be31a66068c5548223018a0de405b81b319ae1f4c6cf936927060702055c3a305f90286197802080cb007403f4037973215cc5cd40338dd61552013c0a10c4a219a00ec027003a09c2013c02700ca08c49344027803a4db400e8449006611fc315843f09020a4404c80370b6616dc32680ab04e20ec41d780d9285255b40da819f03ce009c1a6419f8cd64f1c44b81af05ee05a2055c01d04ed00de23f84810c560074328819f04ee00743cd97072db21d6c711892d188900ce00e91b2804f02ac716401d803a009c039801900220c2464b826f0f5617f44bc9662803b009c184801d121e23fc32a401d80e600640088309192e557c013826f019a024c3b787751fd20bdc23b895d003a0d0436887c706ce0a6c4f082dc804f00640088093061201cc64b8027068e0bbc47482310065009e013829d062e01cc00c80110612325c04980db0676490c19680372efe256cb3181d703e618745db41f383e62e4c3b98bc913521634b23403786120cb403980190022325c013833b24860c5c04986e504de094400b801900e20d242df85ef2cc652d44908727006e50fcb58403784de0944038829d00e60e2498380371d12399479993c51cf90d263b68775002e08144988cb50bd20b747dc8a08865b26144ae402780e600640088309192e0d0417b8027073a27a2013c019002209bc1848251065a009c0a4823111d1009e1968019002201cc1848c9706820bbc18b91ed03f20ac413787ab0692094400b809312b618a449985e90d9617240138aff0da601c2196c31701350c6e5c8872710350c5e00c8313802209bc06680932da10c2600c80112dbd05261068070806709bc03995132dbe4614019932d02e250a4b5d8bb10bfe36e41a6823903a209440a4937d065a279487b8799136900ce03995130caa4df43e380332d762f2c1a6429180ca005c224827104ee49a406c942926fa19ac1d883af090218ac221830904662d6c1488bcb069a5e5471643098c9a230c2a6857f2e0e0ed2148d43b086107563fa84b31f6e3f02001c79904e2000c31689130c561b546884003802e09dc13880030fc21c4a001c7490005045e08b824903a907fe0a7879904ee616c19e91b30b3627fc3e841c19b126014bac879107d1018e0ff806306bd067e00b8c45091e230a072c0e5153105fe55e90331569051e148865282730ebc1564103a5fa14fa010c10315c6316c0108c1d024e051c60583132c2d00865718103028e302c62d820b112220dca198c3b110e1f542c2802114c60e343ee813901a65ee45c2414782062b8c62d814702fe034c34a8f31280230ec2e68c2a82ff051c0818ae318b60084531820b1e62221c61d87d52e1617345c28b770271051e0818ae318b60084531814701a605fcac5970b170a082c1c892ab027105fe0a380d3004209dc0818ae318b65c2c3d98b84828f30740818ae3141e316a09cc58f016e05fa081c10315c6316c6378139170a041c0108a63038256142c381470346067c18480d311a2222444387cd0faa101460e95bd1856054444593e48613008419f906505b30cfc35784b30efa5f820cfcc6f02722e140cf8ae2828f31bc09c8b850f362b8c1d9814701a64dec0cfcc0b071601e20a3c30d18de04e45c28c5b0b0e561457181070042298c0e088d11116051a09ccc5b0042067c0e6879b2fea319c2b9958514c62b8c0e08017243a11242cd813904e250a4b70898b0cd60f8c1f78c610bc212bc48c8e3f23e6193446780d2833f56140fa8c5b0042298c93584a10ae631449d68c6682fb06ec95792ab02f904762bb8f06820709dc010c021170a0474637830918762b8c06d83910f12067c3fa80d304d659cc29b811b17ee302c44488850f9a2054463881f277a30ac2e68c1d0d92) (ReplayFast.packedGroup 6 0x15b2095c0fd290e05cc09585e92c26567c7398ce103ce0d320b9c655090617a4b0980fd02564d340c5849681fb195424196630bd21944b09812b002e0074581815109261a9403f402781fa06e42d182191ffe40c4013902e81fb377c71a823b1c19022601a80fd003a05cc16d81790bd2192c04486231359022600e823f02e60b6c0bc86e52d5211fc10d81730bd20224039801d04fd022600e80891e0909fe04485a28437086c11fc019002e03f400e81730bd200d4325978502ad03f609585e925b642cc0d480fd043700740b982db043503f632a84830bd242ccacf92db025600641e990a7253a03f211ec01904e105ce0cc801902f2007416a90a307a605cc6224199803a0b540cc821b82f2443a0ccc5e9003a09fc16a8199066227a41ce893b0a8d06662f483df2cf21f1c00e845082f30074060829d05c227a414a809a82e7155c14d40c18b8a0a7c41182bf05524052026c04d2049022600e964f24d223a4931877b21e2186c148404d9d5a0074044804d0c9a192c80a8017202e03043a4823f1ffa1c34590850f2851030600b8ec705ae487cbc294ac809b05e40b9801d202a03047638089269a4064208821b09023ab40cc883b107a1e8c3d38fc91fd6255480d837f10fa382c02692e6843705cc0608179269a40642088ec7003a40543768089204613846b98fb71aea1b0c9d58dfa82f305cc06080891d8e3d5c0bc84e709ca4064241902282f3007416d90151d8e3d5c7a38713047a32fc20f84111c163bd480c4173acc642cc96d80c11d8e022400e801902f240642f484832c26408c0b98f5705b608f427283c282e70224241902308fe17a4763817309ae2c0c8104173a03a408c00c801d202a3b1c3768173203e37142a580ab1b4105e60608179204642cc00e90151d8e1bb410d82e105ae26b2170c01d243d086e044821b09023b1c00c801d01724bdc80f84cf00f2509a10dc0191d8e00747ab82db047a139c1e1417981823b1c270801d202a1bb400c80ab06e105de00c801d0e260dc20b9c019214e4bda060cead0bce39cc7fe823f202d0226044801d0182006432a8ead02e614740bb921f05ae05e20bbc755204605dc80b4173803a07d480a40c1803a19548d9803d03a2408a044cead08da116c80c8231203900c610d841f01ba00c40b9813d01120302031d42900c50b1e17082ab058e5a8a170c44703f106f602381bc846f17ac04d80d7133654fc11b420193e2016410082e11a750bde34a92d285c3577c0e89310840327c417b826700b227f46a580cf092e198c2fb82e10c3625ec665832504010b8602c8501282e0ccc72382dd00de0b8437192fd0946340a17bc0932d750bbe178955485bb35dc2a2928485b314bc07442c5949e0b72144c1f918ae04fc00441598c121834069409788f23892007d531012e072c6b68097019e003a04bc2772342003e0e687812a62038c00b800f0f3a1e6c1d882c5036a50c44e88159012e4fd44f74097a8421ae414482d9012e055c8598af914e10b662468e0313ed003ea9881cd01c61e0400782d9067a4864a1887d085b3095c007d511039a005c00e800f058a1de40da89d102b2151c2a0842307ea363424689ef199e0eea162c5050a81025e1fe934d0a8e0ff403f8045012e018413341ed803200740f642c193360f5a14dc42500fd0a46182871684f708cc02a94ea84470bbc1d783b1238908560238396841b00640ab41f389462dea0efd56909465ce207ec0fd2421075e4fb86f10abd07568dd9252837726142f384548373085427941b3821220320d0c25d13f1067e0cf81a1087a0b046fa41a1857e0b0c710419f83f2235c1628e0e8037006c0098464830f24ec3e4417d9cfe37fa0a8c5c308821d8a0a2c401104504763428f5c823703f4ba1410197520254078820c818b490c101977481870ce40ef40ab84ee01e605580c3018a2ab40808df700f21ada080c33f018629340628aad07462ccc66480250722190c24f84a303822a543ce83b3034a4b0c55285250fee0ddc5438aa7087e5ed2062c0c50e4e040416c8fc28203030c526809b1bee2b7c53a40c58186293454380c5004a1abc19f81d509462a52062c09b1bee0dd453a40c38156297405580252e1629d40f0879d04ae5ee400e80c5155a0e3432180c2818b2a0c53a814f29be5fac5428a8703820dcc13d86452235030e00e904c815712a40124079949a0e3c53a402582022f8c03c8b59004a0084c3a8d55155201ec06180c51b4e02ac6d2810117c605f4348839e818703146d380ab1b4a00840808be3004a2aa45058d0916b261d46aa83390b9a34cc1be81510e3a030c6cc928104f20d54413888d0235030e0a88395066a01ec3c281bb0d8e04a4294955d11c64a244a4932b0f96183c30186070d26030c40f94690fbe18849dd40c581563694010802515522d64c3a807b1aaa031468484a5073e1a3c6b88691060e1d5c0b440c586720312055c0251552067c6aa833f0156369c35781d5023902ae0808be30722009455484a51ae21e2405581c102022f8c13880b72dc24df4ad7944d1b3d049629f92848203009408098751aa904060128aa9020204762528d70820306846d3802515520494010810116b201ecb70926926fa56bc21b8d9f023a05142bb871b110a03fc43c8553030d06860128aa9094212940d081c11ae2)) (q (ReplayFast.packedGroup 6 0x244052861b2f39029614e973910be580204fc06f0072027c3588cb8813f17b4046c5e900b901be00c805d8f761f6a02ac63f0041011e88f82de807b036c3e1403980aa04d401c822500c21194022805d00de027c01e82df13ee1fd4601403d813e017401c8055044a5da4070803d029e06dc04692ef180500f602e809f038201bc112806108ca011401e8055008e02941408a1101ea12fc07340a58072015411297690e2a1e74137809f00de017401e8a03014a53043958fd91b71029602a97690e2a1e740e08a03014a03d409b8c172291029602a8a112bae60340ae856126f22ebc100404780ba027c0e0822500c21194022803d01c2037c02a82e50a7e1414508828103e2051402392f0813f01bc01c8055044a5da401e80e101be1224246848f013e029423a865b0a7e156c33f86330a0a1684a188732814b00e402a82252ed21c3c3ce826f04a260b4037803d091a027cbc680a50ae20184232804500e20adcb0a8688814b01bc01e8489014a286c1ff40a5813e01bc05284dd0572092c234409f80de00f42468489044a00e402a80e101be1c4c53e843f097e027c46d80a501aa103c86d409f80aa089425f80392ed21c543ce981700de01842328045007a027c07882b90266436c104814113b503c60108c4d188e30c43b98146813f015493d8ced1f3204cc621406f807201541129769007a2e2c0ba87132dca605c4be88ff04550176112803900aa5da401e845300ba05d44be405d88a601547fa91db2a96011e10b8906807b00e402a8a032b8a03840de803d0356011cb58948307be4fe438985b70916144cc34403d8356011ca41871330d215640ea403980aa047c02e851704de037c07d82dd013e00e403780f111925ea4b6f942903920e4c030883108ca1f34022803d25fa04cc0698ad9304e305201ec26f04a211e497d8f730dc205d401e839d0291017607d805c823f5c5c04f40fb813e015407d80a5023d03ee04f803900aa047c13380fb24c609641ff411fae2e5ce207dc05501aa103c2a388ee813f00e4067801b013e09ac42293f701f6047c05280d5121a492c208840f02ea41e208fc0fb00bb00e402e40fb80aa027c07d826b108a4bf401c811f02660624078411f96362d1c58840fb813e015416e8d770a8a03ec08f8c491b020cd45a1411f80aa149c135884521b6034c5f98c4d02be2c6a07dc26b108a436c052c4a30041027e02a809f03be0b7204fc039013e16f425a88da813f00e406797a9013e0154b9c965d007201547eb87cf0265027e137942900c21194022926904a25b7c02a8b8b02ea195485988ff2f1e052202ec0f108222b4c0399574807301542a380392b8a50a201cc04708ca571400d805d014a00e40dc405d813e011c02a801b29fe5714232805d2f3a1dec0c5891f0a8e23bc58d40f190a23c1204fd5c52852011c232801b014a00e47b94089829e026a03bd4f929b9014e7888249233900c66bf9266801b29242548bcc8017016c005800d00ca4132006c00b208e016c707841d00ee4114018805f001a014c338805b1c1e11f47589177011101de018800b208e016c707809f01f607e402495b72f3603c48c385b725da017c284842100ee54a42b14077a09e18e403b904881f7002c823803101f6413c26f805b1c1e04fc20e8b3e81f7002c823805b1c1e04fc00b85eb0d0203ec824873d22ee10740d48a3481f703fc005904700b6383c2b8811e80ef1d7c03b409fa082017c006800b208e016c707840b0e7a410c75891770ce2418a018c00b00b610cc02f8eb100b6383c3e08fef2f2a12c2006c00b0b8e411a005ceb100b6383c0068031209a120c2f4802900160064bcd403180be016c7078671083e45dc006803108fa022683190428063003431c848b00be016c70787c11fde286c3ed400d801a016c01a8030810f006401440319c1e45dc02f9041081a413433890631b62410a005d121031e07e4824801d205604f456181f909c6136426684e5207e411c822904f011217a400580fb1092040c039812a801707e42298eb100de40043ed800b09c61334272903f208a413c044847f01f6212417f400b83f20074815809f08a6002c81f8031047d002e0fc902b027a01bc02f965b1d1e175c1de800b010d047e890818f03f2412426c813f1585017e08f805b22fe3c54236904b0436157c00e913b000e017ca5f8239105e189a02fc11f00b60ff402f421b8436157a08fc22f074e469c01496bb22fe0074b2d913b20963c5411d846d21ce52fc08f8006845f08bc2af405f80be27aa11fc029045f01cc11c421b803a08e410d811f2095086e176909e823f01cc014917f1e2a11b410d882f023e52fc1fe91ad04cd047e0228073005218b489d8017053a0a8415d91192352538c91985e704565c940fa811e843701cc014917f08da3974b5d8ee7297e42a414e82c083cf00742af41d9a45a13dc47641b9983243ec2048bd682ff05fca7d8350833308bc5e781b4831719acbe741478c8647aa081c01d028e062c0f681b92d62461c0cc80150d06249408196cb052d06e60f6818b028e192c00b8749052a1d3c00e8267037209c41cd85468373094cb6580418136010444c81f88317051c0f6801d0316099ca41807e8317005c00e864b0e9e093c622979d04a650dc87883272509051e00b814682f3003c04d417383b2) (q (ReplayFast.packedGroup 6 0x1ee013802100c607cc1c8972b2e2e3132039cc33268e0702031c0392a2500d69129510804f00e403f80270396018c01a80e325fa06c4b0e4035804e02040e58039006a06b406680cb0192285c0b68d6d30b6058a01ac035004d018e01381cb007214ac0434035839600e40714027804e00e4b5b808703b600d43fa80630dae01cc40d831b305a0774374407380724a0c8b78bb680c7490c0314035804e021c0398035039e0ecc3b8826b24c65e72039c03900fe5c5c9eb888f02fe0de4286828511a500d61b4956902fe2b341e786de804f00e4712808500e600e403d80350462114c4aa802680f7021400c80391c8e02bc01c807b010a076c00c807f0ad21fd4137808d0cca5b2c33487991f6e0314045408d810a00e472380191a8a596a042c08d010a02c410c807b0122436404280b1043245cc01c8240812300e43fa8096811b00e404380bb0f761812043c0391c49021601c808c80f701ec00c89f680f700e465c407783b2049203ac2050dc224ba02dc0390131014e085837480a3179ca0889390739001e0038e0e809f1a341d640079696001c00480730051001e5a580171caa5aec0288e5f003a013c316965b1c8a52fc15d82a1000e398472092330bce538c341830307ca1afc79040518c720022027c46d1bc100ee12c803b1e4e09d44d683af0f3a0cf44a985f9179d00ee12c8f2704ea0ce41d783b104c617e40cc40338492021c3ed8033084603e2019c05b010e014c2198e5f009e1edc3f2938f053a1ef445187b5249a00ec06e821907fa28a43ed805b1cbe08641449795015a0f340fb80330dca09448d585eb0f5a08da01dc04f25d2016c0438e5f01ba086401d85d9009e1ed43d18051084646243f794850dca2412028c7db007a1f1cb3c8e5f01ba08641fe803b086611440829795015a0f341a18076809f021c3ed805b1cbe037410c83fd007602140278051015a5e548c4405d80f601d402e8025168614bc942813b0122027c05d80a1036e360a050c05d00f62d0c048809f01762f3401287892b2a57e41be81270ecd027e03a879d00ba5442048c07b00ba00945a1852f250a01d46a082d91ef616145e68d830f32053c8f4407b968601ec5a1807500ba1e740488d83013e3304357842c81232d0c0128091179a041c2c381c50416221c3ea91231a5a028466085cd19fa0c7401040a19686027e1948020812301d402e8257168601ee0508d4080eb36045a180c700ba2d0ca1c965c80bb01d46c18b4300ba0074186802500f60cfc35780a480f72d0c012852f00ea360c186807b1a820b647bd8573179a07449d68d7a80f7151c6c08025168614bc02e801103d60ce454b802119fa01ec4d2868f248650a464140759686017418680250a5e0714ae48585111203a43e68011067e0ce454b8d81004233f403d982680bb01745a1955700ea350404f8cc080eb02445e68025003a017400880751b063304a69869d077501d60ff854680bb33045a1807500ba350404fc0cf013e360a067c01d061a0094052c75f0ae20b6204fc025070650b202ec075004a33045a18091179a0074008809f2956501c0528d830d3a0174bdc95a107821e744ba80210db6390a02ec011152e50e402e8e84814b5fac0ff8d692b6e50e48db409f804a06ccab98d8303fe360203ac091179a2d0c04f8d4100ea0044660801d014a0c3ca0c83731a590296660838d1b0501d65a1809f1a82004404c8091179a07340128cc1021200740fc805f230e52ac4cd80d700ea1ae44d797b9040a5b5c0104075952e1cd40ff97f5287239648ce917b082e01ec03a8402813f33040488bcd013e00741b583831a5a360ca0c80f7061d027e0e18691004a3304084801d061a0e944188811059614bc029409199820e2c0128cc1021605ac35b406fa8320dbc3af405d80f60082015c01d1c4a00f414e827704e20174316863704ba125c1188449263648740f694e702ae02e424090b305be095c97b8be100f200ac51082451cf901765d88270807b017401e807304fa015601c96fe807b000402e8039053a01bc3ed800913ee00f404882d505be17acb7380552e2e1fd4a8d4091853a0174000806f007a27dc01c80090fb659e43e3821f00925b9c02a81cf04d65a5415e403d93ee00e400485dd0122104c04f803d20b9027e12382451e49024601c800901b60244b1f80ac812327dc01c800901b6552c01e8e3101223fe201ec0390012092c4848eb3041e00f2048d57720b9023672886711c9d01be000805d00721f6c4fb8e272dfe015601c807f1c0200e4010807f2cf21f1c10f834f00aa419424f80f9182e108c9814001800200743ed806f00721f1c00b80cf256a113407c81cf07da0d1c137816924d208749869813183627542118c568003007401c806f00ba59e43e3821f053a00441a386e5000200242af8c1b083e0084b95811121565b34826406f803a017401c96790f8e0d2c3ed818503a5017602e806f003a1b12037c06f0f7600e403f854700321f6a037c0392cf2017492187c70bfe024410f829d11ea1eec03f820311d201bc00c906508462edc981965b08d63154b24406f8bfe005c0b8806f12f6011c941965b2d7659ac1ed406f8c561f6a02ec06300ba01bc01c9679002e53b4b10406f80de017600e805c80df023403785b3007259e43e3821f01b6027c03985e704ca) (ReplayFast.packedGroup 6 0x73c01580290c9619340dc83f701be0fe40e4879b03660612014c1c9005100ae0e78199005600a485981b9006204f40e59269034e035400e83b30ede1e7401d820c806300ac0cc85e7020100ae0cc90b30332019c01581bb027500ae00e80310332019c0dd85411f6e036cb85861b196a0a0c06d879d12ea00aa033c0670062007403ec7130419019e0cc80312cc605dc06d81cf003a179c35a80fb2e161684033829b090d019e07e842a806305dc25b801d02ea00c403f8199037500c629f8199025606dc6bb81750332007416e93fb053a05dc0e78453012a0b5c16f80ef00620d5c0b782450d4100c606d801d2a221dc40e7817511d6073414e819902ee114c0a6803102f2060c01580670b2500c60188163116a01f44d38e66812b168430b8094836f036c0cc81772e1601e42d083aa812b02540bc41b38cd6035a0ccc1ed033215040ee4199839e1934325801d036e188a081c64d0d5606cc0814179984241da0bbc1cf26fa035a09dc01d05bd0406014800503720fb42a08005005219540dc842302020fb485980d726fa49a425b8481141202aa080c00502f206e2014c005020205d406d801d2cc600a43ce89fb0c365dc41038e25028d00a6014805d009a05d40b4801d01ca1a5c06b8147285238943059795070100a6014816902ea27a400e8e471cda0aec7ca41018bce0c8c35c404d8952022a001c01d000500160ee823d03ba076c0ef800504b2073cb70937d24d2120496e8029003a036c01a970721660404108813a800b073c934823103b6077c00e8481000a066415783f3009a1bbc152905f20fa13540bb419983b6007438989ad0dde0744122908e800b076c0ef801d0e264a147e388ad003a55d47e384db000a168c375819883b700740ed81ed13d1077e0ef81f3052e594c149801d039e42cc06d80bd2e0d07ce00e813300fd077e0ee80db01ae07cc33581de83e707b40f996ef282107ce7ed820c83bf42cc3cd868683bb00740edc07f02eb00740ba817e83ab210406b41d38f3a08a20e8c3110ad64aa20e7c16103da19520e5c6512c264d5a020c4a5008106de3538749036606e208ec585010d046eb5581b680871a2c021811c80a3053c9f54017802e046a01dc01700a10006000803a80df0004037400d80020032014c001005105ce00081728257000409540e5800203920c3c017030d054600b8150816700040594079800201e20e4c001214d02ae00080aa8007000400141c3800207fa0e0c00107d504be000812e81db005c07641b9800231120a1c001028506de00b87408367005c28741a980021b9a0ccc00106e1065e00b87628323005c1ae418b802e0cda0c4c0011519061600b8ab682ff0004a24417b80021ca20b8c001289d05b6000932482d300048874163800226620b0c0012365057e00b93a882bb005c99f41578002428a0a4c00121b9051e000844882830004664413f802e111209ec01730e504ee000980a826b0004c0f413380024bfa094c0012439049e00b8d0e824b005c856411f800237da088c00124c9041e00b897a820b005c0b040fb802e5e3a07bc017128503d600b893e81e3000454840e980025642073c0011545038e00b87c881c3005c0c840df802e246206ec0170cb1036e000827681af000413840d5800209ca067c001147103360008a3e8197000453a40c9800229b2063c00114fd03160008a6e8177000453540b5800229da058c001145900b600b802c815f000452f40ad80022952052c001148902860008a88813f000452b409d800228c204cc00114d1025e0008a428123000454a408d80022a2a045c0011535021e0008a5c810b00045474081800229ea03dc001145101ce0008a3a80e3000451740638002290202ac00114cd01060008a50807b0004513403980022ac2019c001156500660008a328023000453c400b80022982003ca3d0003001c0208000800f02d4000c019000201ec00e803d020a01c4008881b00be002c0198f170ce2018a000c00100f600e400c803d29a5000600c8001000d00e601c8080800f006404e8019003a021402a86c500be00e400380730016026c10c863d03f1021603d80390f8e015440d8019039e09ac19e895280ab00e400c807b003a0154607881b067a306a02ac6e50072006400e800700aa017c0318671010a0414a924085a35642ac2ea830080e301542518070810310d45ad801080f700f403d8081003200743ed4081807259e400c80a7030a038c0e7826f08f20d0445787750eda1c8418582fb032d01ee01c87c700320074393807b30023f046c3407b80721f1c00c80f725e901ce01c8267085e0042038c4611ac1018e95886b680ab00e4003841f00bd01061898018804f10dc16640118032000401c95130032004402040198072018c013802100fe14642518019120e01ec95a81cf186209bc988937d13c900660138021093e018c02a826f00e60944a1496e107c6006428e8b7917024df45c184f500e10066013803900fe018c00c8f83070a0e2c5ff90650a8101ce013803900fe018c00c80810042127c13787930a3250a4b708423010a01cc28e4085a4d210dca1483e3038a4df42468571262216a44af8b7918722224442812910e621e427d876502f502060138021093e128c01c806300fe146456c8ab500b217040e7826f15ae4df41c292c12621)))) (q (q (ReplayFast.packedGroup 6 0x440ab800d0f1a1b940b6898d110a21e40488437091102460a9857302d24c3c2a780b5095a0fb4a0a80772f16586c05d408d8952032c0ab800d087e12240b48157087e396ca07852d001a1b941e283d307a20414174812702ba23cc0b68571095a031c4c695e5111221ac274406780ce166c03a872100264f2c242406f8ce219bc39b40659762035a011c60f00c9007e0d882ee8027003406d81cd0f36013403780751b3a58340f1899f003e004c01180a9262a057c4cd83ed0f7e242a037c0db30b600b40378721011a000c04291cf05a64f2a046c00d27925aac3cd81cd03c60632045c0970113190c066407d80da190c02e4077816212a4583406d811612a402e406b96da0424012406582b20082030c02d009749a406b402d8eaa1d443a58077000227043aa804b005a123c32d806107f6140ca1b8c5680c30004025802d00c201ac036853d1aee26940a3402d81ae00b423e806500023cb421a40658096109c3aa800101ae014e62b96e10519012e3aa831e805b014c000807d27d61d44032874b0eaa112c0d9865b11ce03842f58db102c2039c00f83ed0fb626ecbf792dd0fce0a3c441802d03ae315c4d0804a80fb1d543a8874b00ef1acc35587db2e6e246c9864053821e1d543ed404385721374125909e807f3fec85d83f08077259406140378d360aac763402f80262b3a015c7850d8e07ec01587a12eba21bc3368d7c802f03142548cb6802b00043cc9580800b045c1678fdf23f6134c9094003800601f4001833f01b5000e000800d1f823edc06d83af0006095409087da8007000c000800d1b3a545400284231f82036c4fd8a8501ee470c390809b1f7e0f441e98016800b036c0018079000200347e08fb7075e27ec07b91c31b3a5454391875f0f322544002801505ea01d404d81350f063cac0c040158002003400a84891f7d0056002800100ea055a002c003001a000406d89fb150a01e47e080f723863674a8a875f058e026c136800f085d000e000800301b627ec54281c30df605a2000c005007601fc00a80db012a1abc002803b03b60674b77948d011202ac0a787990dca1c04b55875d1baa03dc01b89c3000200bc6048b730af23f5201bce710122014c05c40019386269400090fa802b036c01d80950d5e076c0d7803b02fe1a9c01f93b7002a12f404a803b0112001405586af029e010c059817d264200da021c0db0e020254357803b03b60674b77948d0112023473883d503b100fe06d80950d5e00ec0ed819d2dde523404486a70d5a00fc380818b008639c40ec83f70261010e3578168807f022400280430d5e00ec0ed85dd01b602540ce96ef291a0e8c05586e52e0201dcb4281d927f64bc409183a903d100ee06d80950d4e1ab437f87b9073a038c01d81a71e8600fa002c0050dfe1ee41ce847528f21c2404a80ab0d5e053c05e80f72386026c0a281f125e2085c2468128817b00143dc84750e4a1ab437f80e3073a51e404a879909725594246899e800b1abc00280952d561abc00280950d4e1ab43cc80bd2b8a085408d40bd829e1abc05e809b12ba016c3578005012a02ac07b91c30a86214c1238286817b1ab435380950d5e3e8400293c8812b025405586af029e026c0fc981b013607e4254811e812b1ee404a40b98a3614bc59340958e9602ac357814f0f3217844ae84750daa026c04a92851046270c0858090812b1d2c3cc85e10daa02ac357814f012a270c1c58090812b02542ca86af029e026c3a5847502ae0ad41598f62812b1d2c3cc86af029e026c2f086d508ea02acb428095138602e405e84af016a12a466d40bd802212a466f40b981363f2c08f84a93035025615a82b307163d8c048c51b0a5e2b12044c6af0111023e3c783b6811b1ab40c34085801a32ca03ec00d20c90146028966c80eb0034bf5406f801a4afa033c00d2bb9019600692a480af0034037404d801a1e6c9524041801a4c0a01dc799119d00ce2e180ec80630db4146402b8f0a066a014c7b1020d003600680b900c900360328031005200740dd800d0bd25e6c16f400d80ca00ac0ba800d006206ec73685190076007402084a3094a009401993470d2a021402b80388083128c020400d80760034018805d009a0e4401d86c300ca06ec28c802b003a18e425481bf26220b24048808d0d2a015c072406583ba00c40158065026e06c4014801d00ce037403a8e730ca2075403f4075803a179c047804505bd019e01880650052007403385e730660832033c1b1035639cc9a1865080cb00ec00e812f005600c4014801d00ca575ca6582de80cb00ac032850903ba00c400e80db00fa42cc2f381d30d69019601881dd005600ec014801d117e1444a6580652f020b7a01dc031003a00ec0ad8d630bce019c10681a902fd019e03a80288077035c01890b3005200ec06d970b295e019c106817480cf00740d4807e807700ac014803b039e00c40339663012a584c09f80b9031e42cc0898115260e0b9c06840b9806200ac29d81bb035102562f3802b003a02e41064075ae16036a01dc1cf0062019c01d825f04c205d4b3180290056007409588eb09320fe4a12807480cf39cc2f496d88077007401d87712a22036a01dc02904d206b407a984701b500c606d8029039e00c43a481028063007497781a7039e1e6c32680bd00565ea4203402981b6) (q (ReplayFast.packedGroup 6 0x540038579019a1e4c0a980cf009624ac444888710e61f5402692c706f2004404e819d3002173435586b3005a01c40cb812d00e501360068003233a07242a0404b82e603340e481488057009401e8015000e15e4066879302a61c6c1c88a1f21de1d1426380ce802b0334040802b0e4a033c0068025007a165400a81af00c65cd400c402b804a00f40678587019a127c0b98059087e4df40e081670e620d9cbda83ed01f1009e0068025007a033402c80bf0c8a162c7a4402582e600940258097001a00ac00880cd011601ec0f080cf0b0a42042cb8080804b009401380378006025a013c089000e033c2bb871b004a05cc06687930056004434e975d11ba20ac0138073029212bc503819326450096015801100c60094067402b8056036a019c0cd0f1a14b49c586c90d8e05cc038807306720fb4896402b81ae00ac019808b2e16073401b95110eda003403180cf0a5a05ccb7093ab01b201cc2a088fb23ea001a01bd70b00c60074066807b0c16157a019c0750b365a24c2d402b81020332012c69b0dca00cc0128037009a12b425d8057009e2c1434d8025006e013425686e5006612ec02b804f038e1b1c04784a1118212a42b9805900562db2027c04f00e5015e14e82a303ea0f62027c6c7019a14b437b88cb093e223443a8059129613e401581951182025a026c0370a5a1e3c026804f038e018425485a9248e15cc5b2404f804a1a6c039804f01460062027c02500e6033402680370dca150401980ff001a14b43c7869b053a013c8f788cb10ea252c00380850d72025c90781ef0c82165c02c404f865601ea026c0370dca00942a0800d0a5a1a6c14e8889110a231c02684a900e61b1c43081f50d72025c9078dd300dd0136012869b16be02a4430402580ee0234012804d02e60fb400997a4809b009401b804d00ae1ceca0c404d804a00dc0fa84ad006614b414e804d00ce12a402781890a925384015858300b1019e0fa852d019a2cdc25094e100b215cc015404d853a013402781c709522d9459485732bee4f8c468404f8dca027400381550ae61c7c2a88879110a019c468403780ee0232012c077013200942548ac8804b02640b983ed004a05942508058804b1a6c296809900c222244638025009e0254372829d0d7200cc07f949f225a00dc18689570df202440354099812a1b9414e86b9006603fc04b8099110e229c050817300ee00f40b2874700b10286066949f000e00dc17b4099812e161403b803d019a025425686e5053a1ae401980ff0a5a0b8c0c98173093e01640b2949f000e00dc991938505ed0256372803301fe01dc296869b0142013c18a885d119622340308097007a0434ab7809d13e605ea030c1c7095222045b6404f80e212a458c40338a5a1a6c0308099006605ec4688889112221ac463883709d60094256804f0dca025495980a1161d02560508b1c809f00cc03086e5009e025437280610066013c04c817b11a2224441b92b309522cda027c29d012e0064078929f00e500ce14e869b0dca018435c800d0a5a02ac066809700661504321920e806701840558097053a1a6c37286b9087a026c296803300e203a408686c910ba55bc04e88c5032a204c1758279068a00d2019c0cd053a04dc37094ab001a05cc24f96e107da59c402c80eb0c32224c24483ad009e00ca055c69b0a5a02640e388d11112231c01284a91632018443584eb095a0a7437286b9087a026c055927b001e5052055c4a9038e026434d8b5f011e02a61958020814349ec37081372ce2151a04cc0610b0a025c04ac4a916d902463058ae680c301dc03085730b060164015808d959212a401e402ba75a00aa042c04d0055018634d829d001a14b43c786e500ce13b403083c5087a026c04297d100b1019e0b9800d038e05ec0a080cd00ce020624f805880c305cc296878f0dca13b41e2808102e201847ea40778a5a1e3c34d829d0dca05ac08581bf0b0e263404d843d09da222444386b9078a21ac3ea84eb2c3212b40b980771faa02062a08283234901de0b5802d00ee01642cf84a1093e4e8c0504077801a1222015c00709522d92012c31510b9004606b8011004202040b4802b28525b8466f83e319b600944d689a3160d00960088cdb0102071c0018ce72f7639bc25780248097004c9a4402ba6fa055a00bc28300b5004625480cb005626b40088003018d004600b801102d200ac4d68157087e012c96181b126ed012e0ab8017002210fc02597b50191012e00b801102ae4df42c2824d0131005e38d8169005626b403b820b0a5e2224442887310f2005c01380b50afa04b40b697b90175009e29d92c327660fb40d884ad004e125200bc0770416224441b80170bea02b2015c4a902d2055c3c686e5019614b404680110ae600ac1e283d307a2012c063871b2bca024405a86c7095e1e84274873f10da19c446586f2812305a40ab83ed02a254cc0c884ad00ee13a440b820a80971b9404a86e5019605b44c6888510f2024421b804a812b05a40ab800d00ce004c145402b82d212a404a804b0056004c063402b815212a4065808d002215cc29681690dca579403b802b0416283c05a888901760fb44359593282902a60258437012a12a404680110196055c00686e5010a1ae406395e50c861c6c2b991df0e7e134446e882b0599025625480cb011a) (ReplayFast.packedGroup 5 0x9e014802109520152005c0290016009c02a400b800e051c0948025038a0084321839101ae5b849be80af001614941bb40298006002406980070a6e00340028c56800f0094003402781b602dc25480270066008426e833f007200a2013c4a9004e0024002800d01ae00ac6d796e11b56148c62b402b8952008405b8391005300cc113402781b600a400680270fb6006c090402780520034004800502d601fc3ed83af0f3658346ce98010242029c017802680530004004800d0fb6001462b808301f1009e01583bf30024a5c16280108047001401d401987fa002200ac76b237d001600280da80270ec409c40058392150401380030392003c00a80050b4a008c0094005802a01e40e4800f00320cfc04d8011000a12ec37d4005801a001200cc027002a003c06b879d0766068c7db8367001a08b409280190136011cc094015804e000c3ce81c9001e00cc14187090dfe0ecc0d181a5069e00d400a900b06ca1ddc016809b00520fbc30040158b4248cc00a81a101ad00d66e197b72f6a0684bf740278082035a009c00d0b42478cbf797b4801f00343ed8027001a1f6c01b970b039a004c00794cd006a27cc17c4035839a00343ed80372e16003c00994cd287600cc168878105a627440f280352432050a007c00d0fb6035c12e8045001e06e2022c9f3005500de00687db01ae097412d800900220734009804507620ab4a6982b1295600dcbdc853b12b607f44854037801a1f6c06b825b039a011401b8540808b00343ed80d704b6073401989f704ae1c5c54085408027035c004801324d1010601996f2807b190c1c691b0804750a421180408013002401e8023008a017a01ec147007a002402e860b03cd0116006814a807b00ec0bf40238dca008a01dd497001100e61c58010806f00cc5408344801300dc00680390012107c2af4039801a00dc01c8c570836157a01cc00d0fb600e41199565162e00ec0229531144500ee016801901e611d201cc0370946129401c403781ca000c03e814700b600347458033822200343ed402d85aa0304008402b80320ec41d783bf00760042013c25b01ad00962548020803339e416f8010802b003412187611ee63f142dc4007804a0054003859f004d001e016802b003200540038025007a00dc006873507c216849cf402d819e018c0158019005a276403d402d802a001c0128579007900ae012803d002a001c2bc80cd0f2606fc00681530056022c3378671019e012c4958885110e21e43ea9333023e000c031802d013a60042e6869111c201c2016c025007a00540038579072a1c7cafb84d3006500ae0068025007a06fc0b9802b012e))) (q (ReplayFast.packedGroup 4 0x2c008801500f225fc143980d2f6e08d200ac29d04f60a0c73880310689002e099801b07620ebc14e82b106a61b3c1a282f100160a64478825d0441000600983b1075e002414e800504f60a0cae28133037a06ac0d68015000217ac28880171ce20a34ad7814900f1005623383530829004e0498004802304cc00f965305e6002c7f14005804610d406d800500120a741d782550762004402885eb002e54fc11a801311ce019413080d680271aec00186bc80230a741d7825500220054a5580491a92390c0034011875e0a7400882b1009223f41e48432800b00140094015802a001a009c01329de0022009c03300120a740098003000e008400a88210869004e0198009053a001c1a289a5002a004c21a4015801e5b5c00a819f007e084c1618f528043003cb6b8c9b23c20aa40104013800210e2008c22304be0984009400980220022010cdf504263d4a008c005000e004406d80d700420cfc02981ea8043004406d83391835005ea9780031ce900061b180011c71003e003800d00660a9a005c01700b60d6c1ac85e1023206d2003c0210952009c08e80270016001c0e2800d028e0ff406d8021004a02940e6800f0066190c06b825100520044b8580d30a6e39dc85e894d013e03648f289f30b9a50c43c083ed00d100a6010803d010d) (q (ReplayFast.packedGroup 1 0x402e80090006151ca1b800480130004004806d001e01f41c6904c800b003c83d4001801e004c1d883af00120a74002827b050600043ed801b0266) (ReplayFast.packedGroup 0 0x3003a0002001c0070066003402140018032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36222 : (runProg 6 (evenMask 217) (s36222,get4 s36222 0) p36222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h103 h104 h106 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s36222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R (R Z7191 u82 82) u94 94),(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R Z4649 u106 106),(R Z7841 u116 116),(R Z965 u84 84)⟩,⟨Z1821,(R Z5225 u84 84),Z1821,Z1821⟩,⟨(R Z2645 u116 116),(R Z6745 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z161,Z3745,(R Z7288 u82 82),Z161⟩,⟨Z1259,Z4827,Z1259,Z1259⟩,⟨Z1958,(R Z5466 u106 106),Z1958,Z1958⟩,⟨(R u113 Z2946 113),(R Z6875 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z4028,(R Z7486 u116 116),Z460⟩,⟨Z1387,(R Z4970 u76 76),Z1387,Z1387⟩,⟨Z2219,(R Z5618 u106 106),Z2219,Z2219⟩,⟨Z3101,(R Z6977 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z697,(R Z4252 u84 84),(R Z7695 u94 94),Z697⟩,⟨Z1512,(R Z5067 u84 84),Z1512,Z1512⟩,⟨Z2358,(R Z5786 u120 120),Z2358,Z2358⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7080,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7222 u82 82),(R u65 Z27 65)⟩,⟨Z1023,(R Z4724 u120 120),Z1023,Z1023⟩,⟨Z1838,(R Z5246 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2713 49),(R Z6763 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7343 u94 94),(R u1 Z201 1)⟩,⟨Z1290,(R Z4873 u120 120),Z1290,Z1290⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5519,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2989,(R Z6897 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4084 u76 76),Z7604,(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,(R Z4992 u76 76),Z1404,Z1404⟩,⟨(R u48 Z2247 48),Z5658,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3151 127),(R Z6997 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4378,(R (R Z7727 u94 94) u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5114,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5845 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3317,Z7116,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R Z7239 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u22 Z1085 22),(R Z4749 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u103 Z1900 103),(R Z5268 u84 84),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2767,(R Z6807 u94 94),Z2767,Z2767⟩⟩,⟨⟨Z269,Z3849,(R Z7395 u116 116),Z269⟩,⟨Z1306,(R Z4912 u76 76),Z1306,Z1306⟩,⟨Z2137,(R Z5548 u120 120),Z2137,Z2137⟩,⟨Z3018,(R (R Z6915 u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z581,Z4136,Z7643,Z581⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5015 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5714 u120 120),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3199,(R Z7027 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),Z4448,Z7747,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z6245,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z7136,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R Z7260 u82 82),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z4779 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1931,(R (R Z5300 u84 84) u120 120),Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6838 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3880,(R Z7436 u94 94),(R u88 Z396 88)⟩,⟨Z1341,(R (R Z4932 u76 76) u84 84),Z1341,Z1341⟩,⟨Z2153,Z5579,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6938 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4198 u84 84),Z7673,(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),(R Z5045 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2339,(R Z5751 u120 120),Z2339,Z2339⟩,⟨(R Z3229 u94 94),(R Z7047 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u22 Z875 22),Z4510,Z7770,(R u22 Z875 22)⟩,⟨(R Z1763 u106 106),(R Z5173 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),(R (R Z6720 u70 70) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R Z7196 u82 82),(R u1 Z7 1)⟩,⟨Z972,(R Z4656 u106 106),Z7845,Z972⟩,⟨Z1826,(R Z5230 u84 84),Z1826,Z1826⟩,⟨Z2664,(R Z6749 u82 82),Z2664,Z2664⟩⟩,⟨⟨Z166,Z3760,(R Z7292 u82 82),Z166⟩,⟨Z1265,(R Z4846 u120 120),Z1265,Z1265⟩,⟨(R (R Z1973 u70 70) u104 104),Z5479,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z475,Z4048,Z7573,Z475⟩,⟨Z1392,(R Z4977 u76 76),Z1392,Z1392⟩,⟨Z2229,(R (R Z5635 u106 106) u120 120),Z2229,Z2229⟩,⟨Z3113,(R Z6981 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R Z719 u70 70),Z4322,(R Z7703 u94 94),(R Z719 u70 70)⟩,⟨Z1516,(R Z5072 u84 84),Z1516,Z1516⟩,⟨(R u48 Z2362 48),(R (R Z5799 u106 106) u120 120),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7097,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7226 u82 82),(R u65 Z31 65)⟩,⟨(R u22 Z1032 22),(R (R Z4734 u76 76) u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1859,(R (R Z5251 u84 84) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2731 113),Z6769,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R (R Z7350 u94 94) u116 116),(R u65 Z233 65)⟩,⟨Z1294,(R (R Z4886 u106 106) u120 120),Z1294,Z1294⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5530,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2995,(R (R Z6901 u70 70) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4096 u76 76) u106 106),Z7629,(R u15 Z519 15)⟩,⟨Z1408,(R (R Z4999 u76 76) u120 120),Z1408,Z1408⟩,⟨Z2252,Z5663,Z2252,Z2252⟩,⟨(R u127 Z3162 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4400,(R (R Z7731 u94 94) u116 116),(R u79 Z745 79)⟩,⟨Z1629,Z5126,Z1629,Z1629⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5852 u106 106),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3321,(R Z7120 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R Z7244 u82 82) u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1095 22),Z4758,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1907,(R (R Z5274 u84 84) u120 120),Z1907,Z1907⟩,⟨Z2774,Z6820,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7417,(R u79 Z328 79)⟩,⟨Z1311,(R (R Z4918 u76 76) u120 120),Z1311,Z1311⟩,⟨Z2141,Z5554,Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z6920 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,Z4144,Z7648,Z589⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5022 u76 76) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2295,Z5720,Z2295,Z2295⟩,⟨Z3208,(R Z7032 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4464,Z7757,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1734,Z5151,Z1734,Z1734⟩,⟨(R u113 Z2537 113),Z6310,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7151,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R Z7267 u82 82),(R u65 Z129 65)⟩,⟨Z1181,Z4799,Z1181,Z1181⟩,⟨(R u40 Z1935 40),(R Z5305 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2850 127),Z6844,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3915,(R Z7442 u94 94),(R u1 Z426 1)⟩,⟨Z1363,(R Z4952 u76 76),Z1363,Z1363⟩,⟨Z2157,Z5586,Z2157,Z2157⟩,⟨Z3080,(R (R Z6943 u70 70) u116 116),Z3080,Z3080⟩⟩,⟨⟨Z669,(R Z4206 u84 84),(R Z7679 u116 116),Z669⟩,⟨Z1499,(R Z5050 u76 76),Z1499,Z1499⟩,⟨(R Z2343 u111 111),(R Z5758 u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3241 63),(R Z7051 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z888,Z4550,Z7803,Z888⟩,⟨(R Z1788 u39 39),(R Z5184 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2573 113),(R Z6725 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R Z7173 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7200 u82 82),(R u65 Z19 65)⟩,⟨Z979,(R Z4666 u106 106),(R Z7850 u116 116),Z979⟩,⟨(R u40 Z1830 40),(R Z5235 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2668,(R Z6754 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3764,Z7305,(R (R Z188 u76 76) u84 84)⟩,⟨Z1274,Z4857,Z1274,Z1274⟩,⟨(R u103 Z2022 103),(R Z5492 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2965,(R (R Z6884 u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z484,(R (R Z4056 u76 76) u84 84),(R Z7580 u94 94),Z484⟩,⟨Z1396,(R Z4981 u76 76),Z1396,Z1396⟩,⟨(R Z2237 u111 111),Z5642,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3120,(R (R Z6987 u70 70) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4348,(R Z7718 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u22 Z1520 22),Z5103,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2368,(R Z5808 u120 120),Z2368,Z2368⟩,⟨(R u63 Z3271 63),(R Z7104 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7230 u82 82),(R u1 Z36 1)⟩,⟨(R Z1071 u86 86),(R Z4739 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1868 u116 116),(R Z5258 u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2739 113),Z6777,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3830,(R Z7359 u116 116),(R Z244 u70 70)⟩,⟨Z1298,(R Z4901 u120 120),Z1298,Z1298⟩,⟨Z2107,(R Z5535 u106 106),Z2107,Z2107⟩,⟨Z3006,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),(R Z7634 u94 94),(R u79 Z551 79)⟩,⟨Z1412,(R Z5003 u76 76),Z1412,Z1412⟩,⟨Z2258,Z5679,Z2258,Z2258⟩,⟨(R u127 Z3166 127),(R Z7012 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4418,Z7737,(R u79 Z751 79)⟩,⟨(R u88 Z1650 88),(R Z5131 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2524 49),(R Z5962 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7125 u94 94) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R Z7248 u82 82),(R u1 Z92 1)⟩,⟨Z1129,(R Z4765 u120 120),Z1129,Z1129⟩,⟨Z1922,(R (R Z5282 u84 84) u120 120),Z1922,Z1922⟩,⟨(R (R Z2801 u86 86) u120 120),Z6827,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,Z7425,(R u79 Z340 79)⟩,⟨Z1324,(R (R Z4923 u76 76) u84 84),Z1324,Z1324⟩,⟨Z2145,(R Z5566 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R Z6927 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,Z7655,(R u15 Z621 15)⟩,⟨Z1456,(R Z5027 u76 76),Z1456,Z1456⟩,⟨(R Z2318 u47 47),(R Z5732 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3215,(R Z7036 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4478,Z7761,(R (R Z810 u76 76) u112 112)⟩,⟨Z1750,Z5156,Z1750,Z1750⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3439,Z7161,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z149,Z3718,(R (R Z7280 u82 82) u116 116),Z149⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4816,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u40 Z1939 40),(R Z5312 u84 84),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u40 Z2871 40),(R Z6853 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3996,Z7459,(R u65 Z441 65)⟩,⟨Z1370,(R (R Z4959 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2191,(R Z5601 u106 106),Z2191,Z2191⟩,⟨Z3091,(R (R Z6960 u70 70) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z688,(R (R Z4226 u84 84) u106 106),Z7684,Z688⟩,⟨Z1504,(R Z5058 u84 84),Z1504,Z1504⟩,⟨Z2348,(R (R Z5771 u106 106) u120 120),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7062,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z926,(R Z4578 u120 120),(R Z7815 u116 116),Z926⟩,⟨(R u103 Z1798 103),Z5192,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2597 49),(R Z6729 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R Z7178 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z7217 u82 82),(R u65 Z23 65)⟩,⟨Z986,(R Z4684 u120 120),Z986,Z986⟩,⟨Z1834,(R (R Z5240 u84 84) u106 106),Z1834,Z1834⟩,⟨Z2672,(R Z6759 u82 82),Z2672,Z2672⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3773,Z7338,(R (R Z192 u76 76) u84 84)⟩,⟨Z1286,Z4866,Z1286,Z1286⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5511,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2979,(R Z6891 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4074 u76 76),(R (R Z7585 u94 94) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1400,(R (R Z4988 u76 76) u120 120),Z1400,Z1400⟩,⟨Z2242,Z5652,Z2242,Z2242⟩,⟨Z3124,(R (R Z6991 u70 70) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),Z4368,(R Z7723 u94 94),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5108 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,(R (R Z5840 u106 106) u120 120),Z2384,Z2384⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7235 u82 82) u116 116),(R u1 Z40 1)⟩,⟨(R u22 Z1081 22),(R (R Z4744 u76 76) u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1880,(R Z5263 u84 84),Z1880,Z1880⟩,⟨Z2753,Z6783,Z2753,Z2753⟩⟩,⟨⟨(R u22 Z263 22),Z3843,Z7387,(R u22 Z263 22)⟩,⟨Z1302,(R Z4907 u76 76),Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z5540,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z6911 u70 70) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4124 u84 84),(R Z7639 u94 94),(R Z562 u76 76)⟩,⟨Z1421,(R Z5010 u76 76),Z1421,Z1421⟩,⟨Z2262,Z5707,Z2262,Z2262⟩,⟨Z3194,(R Z7023 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z759 15),Z4428,Z7743,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5138,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6186 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R Z7253 u82 82),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R Z4774 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1927 40),(R (R Z5293 u84 84) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6834 u94 94),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3876,(R Z7431 u116 116),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1337 u94 94),(R (R Z4927 u76 76) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2149,(R Z5571 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3056 127),(R Z6934 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,Z7662,(R u79 Z646 79)⟩,⟨Z1490,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1490,Z1490⟩,⟨Z2328,(R Z5737 u106 106),Z2328,Z2328⟩,⟨(R Z3225 u94 94),(R Z7041 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4496,Z7765,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1759 u106 106),(R Z5162 u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2545 49),(R Z6715 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z155,Z3733,(R (R Z7284 u82 82) u116 116),Z155⟩,⟨Z1235,Z4821,Z1235,Z1235⟩,⟨Z1943,(R Z5436 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2921 49),Z6870,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4008,(R Z7480 u116 116),(R u65 Z450 65)⟩,⟨Z1377,(R Z4966 u76 76),Z1377,Z1377⟩,⟨(R Z2212 u47 47),Z5608,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3095,(R Z6972 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z693,(R Z4236 u84 84),(R Z7691 u94 94),Z693⟩,⟨(R u22 Z1508 22),(R Z5062 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 Z2352 48),Z5778,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3256 127),Z7067,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z941,(R Z4596 u106 106),(R Z7837 u116 116),Z941⟩,⟨(R u103 Z1809 103),(R Z5220 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2633 113),(R Z6737 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z7186 u82 82),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R Z7192 u82 82),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4650 u106 106),Z7842,(R Z966 u84 84)⟩,⟨Z1822,(R Z5226 u84 84),Z1822,Z1822⟩,⟨Z2656,Z6746,Z2656,Z2656⟩⟩,⟨⟨Z163,Z3756,(R Z7289 u82 82),Z163⟩,⟨Z1260,(R Z4831 u106 106),Z1260,Z1260⟩,⟨Z1967,(R Z5470 u120 120),Z1967,Z1967⟩,⟨(R u113 Z2947 113),Z6876,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,Z4032,(R Z7487 u116 116),Z470⟩,⟨Z1388,(R (R Z4972 u76 76) u106 106),Z1388,Z1388⟩,⟨Z2223,(R Z5622 u120 120),Z2223,Z2223⟩,⟨Z3107,(R Z6978 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z704,Z4314,(R Z7696 u94 94),Z704⟩,⟨Z1513,(R Z5068 u84 84),Z1513,Z1513⟩,⟨(R u48 Z2359 48),(R Z5787 u120 120),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,Z7081,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7223 u82 82),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),(R Z4726 u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1846,(R Z5247 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2717 49),Z6764,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7347 u94 94),(R u1 Z206 1)⟩,⟨Z1291,Z4874,Z1291,Z1291⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5520,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2990,(R (R Z6898 u70 70) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4086 u76 76),Z7611,Z512⟩,⟨Z1405,(R Z4993 u76 76),Z1405,Z1405⟩,⟨(R u48 Z2248 48),(R Z5660 u120 120),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3152 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4380,(R Z7728 u94 94),(R u79 Z742 79)⟩,⟨Z1606,Z5117,Z1606,Z1606⟩,⟨(R Z2399 u106 106),(R Z5846 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7240 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1086 22),(R Z4750 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u103 Z1901 103),(R (R Z5270 u84 84) u106 106),(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨(R u22 Z2768 22),Z6817,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R Z7396 u116 116),(R u15 Z305 15)⟩,⟨Z1307,(R (R Z4914 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2138,Z5549,Z2138,Z2138⟩,⟨(R u63 Z3019 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z585,Z4138,Z7644,Z585⟩,⟨(R Z1443 u76 76),(R (R Z5018 u76 76) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5715,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3200,(R (R Z7028 u70 70) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z764 15),Z4450,Z7754,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6250 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7141,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R Z7262 u82 82) u116 116),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4781 u84 84) u120 120),Z1167,Z1167⟩,⟨Z1932,(R Z5301 u84 84),Z1932,Z1932⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6839,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3881,(R Z7439 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1343,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1343,Z1343⟩,⟨Z2154,Z5580,Z2154,Z2154⟩,⟨Z3068,(R Z6940 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),(R Z4200 u84 84),Z7674,(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),(R Z5046 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2340,Z5752,Z2340,Z2340⟩,⟨(R u63 Z3233 63),(R Z7048 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4512,(R Z7788 u116 116),(R u22 Z876 22)⟩,⟨Z1765,(R (R Z5175 u106 106) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R Z6721 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z7170 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R Z7197 u82 82),(R u1 Z9 1)⟩,⟨Z973,(R (R Z4661 u106 106) u120 120),(R Z7846 u116 116),Z973⟩,⟨Z1827,(R (R Z5232 u84 84) u120 120),Z1827,Z1827⟩,⟨Z2665,(R Z6751 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z167,Z3761,Z7295,Z167⟩,⟨Z1267,Z4849,Z1267,Z1267⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5488 u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u113 Z2956 113),(R Z6881 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z478,(R Z4050 u76 76),Z7574,Z478⟩,⟨Z1393,(R Z4978 u76 76),Z1393,Z1393⟩,⟨Z2230,(R Z5636 u106 106),Z2230,Z2230⟩,⟨Z3116,(R (R Z6982 u70 70) u94 94),Z3116,Z3116⟩⟩,⟨⟨(R Z720 u94 94),Z4324,(R Z7707 u94 94),(R Z720 u94 94)⟩,⟨(R u22 Z1517 22),Z5092,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u48 Z2363 48),(R Z5800 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3268 63),Z7098,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7227 u82 82) u94 94),(R u65 Z32 65)⟩,⟨Z1063,(R Z4736 u76 76),Z1063,Z1063⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5255 u84 84) u120 120),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z6774,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R Z7351 u94 94),(R u65 Z237 65)⟩,⟨Z1295,(R Z4887 u106 106),Z1295,Z1295⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5531,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2998,(R (R Z6902 u70 70) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z524 15),(R Z4098 u76 76),(R Z7631 u116 116),(R u15 Z524 15)⟩,⟨Z1409,(R Z5000 u76 76),Z1409,Z1409⟩,⟨(R u48 Z2253 48),(R Z5665 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3163 127),(R Z7007 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4404,(R Z7732 u94 94),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),Z5127,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R Z5861 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7122 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3645,(R (R (R Z7245 u82 82) u94 94) u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨(R u22 Z1096 22),Z4759,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u103 Z1912 103),(R Z5275 u84 84),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨Z2787,Z6824,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z7422,(R u79 Z331 79)⟩,⟨Z1314,(R Z4919 u76 76),Z1314,Z1314⟩,⟨Z2142,(R Z5556 u120 120),Z2142,Z2142⟩,⟨(R u63 Z3030 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z590,Z4146,(R Z7649 u116 116),Z590⟩,⟨Z1447,(R Z5023 u76 76),Z1447,Z1447⟩,⟨Z2300,(R Z5722 u120 120),Z2300,Z2300⟩,⟨Z3209,(R Z7033 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z786 79),Z4466,Z7758,(R u79 Z786 79)⟩,⟨Z1735,Z5152,Z1735,Z1735⟩,⟨(R u113 Z2538 113),(R Z6450 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,Z7158,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R Z7268 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),Z4813,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z1936 40),(R Z5306 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 (R u103 Z2852 103) 127),(R Z6845 u116 116),(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u76 76),Z7449,(R u65 Z434 65)⟩,⟨Z1364,(R Z4953 u76 76),Z1364,Z1364⟩,⟨Z2159,(R Z5591 u106 106),Z2159,Z2159⟩,⟨Z3085,(R Z6944 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4208 u84 84),Z7680,Z671⟩,⟨Z1501,(R (R Z5054 u76 76) u120 120),Z1501,Z1501⟩,⟨(R Z2344 u111 111),Z5759,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7052 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z917,(R Z4562 u106 106),Z7810,Z917⟩,⟨Z1789,Z5186,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6726 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7175 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7201 u82 82),(R u65 Z20 65)⟩,⟨Z980,(R Z4668 u106 106),Z7851,Z980⟩,⟨(R u40 Z1831 40),(R Z5236 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2669,(R Z6755 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R Z189 u76 76),Z3765,(R Z7332 u94 94),(R Z189 u76 76)⟩,⟨Z1282,Z4859,Z1282,Z1282⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5493 u106 106),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2966,(R Z6886 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z491,(R Z4062 u76 76),(R Z7582 u94 94),Z491⟩,⟨Z1397,(R Z4982 u76 76),Z1397,Z1397⟩,⟨(R Z2238 u111 111),Z5646,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3121 u116 116),(R (R Z6988 u70 70) u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4358 u120 120),(R Z7719 u94 94),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5104,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2373,(R Z5814 u120 120),Z2373,Z2373⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7105,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7232 u82 82),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),(R Z4740 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5259 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z6778,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z256,Z3831,Z7361,Z256⟩,⟨Z1299,(R Z4902 u120 120),Z1299,Z1299⟩,⟨Z2108,Z5536,Z2108,Z2108⟩,⟨Z3009,(R (R Z6907 u70 70) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),(R Z7635 u94 94),(R u79 Z555 79)⟩,⟨Z1413,(R (R Z5005 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R (R Z5690 u106 106) u120 120),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R (R Z7013 u70 70) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),Z4420,(R Z7738 u116 116),(R u79 Z754 79)⟩,⟨(R Z1655 u94 94),(R Z5135 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2525 113),Z5982,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z7126 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R Z7249 u82 82),(R u1 Z100 1)⟩,⟨(R Z1151 u24 24),Z4767,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1924,(R Z5283 u84 84),Z1924,Z1924⟩,⟨(R (R Z2802 u86 86) u120 120),Z6828,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3873,Z7428,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1330,(R (R Z4924 u76 76) u84 84),Z1330,Z1330⟩,⟨Z2146,(R Z5567 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,Z7656,(R u15 Z622 15)⟩,⟨Z1469,(R Z5028 u76 76),Z1469,Z1469⟩,⟨(R Z2319 u47 47),(R Z5733 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3217,(R Z7037 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4480,Z7762,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1751,(R Z5158 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2542 49),Z6685,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,Z7162,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z150,Z3719,(R Z7281 u82 82),Z150⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z4817,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u40 Z1940 40),Z5421,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2876 40),Z6854,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4000,Z7475,(R u65 Z446 65)⟩,⟨Z1371,(R Z4960 u76 76),Z1371,Z1371⟩,⟨Z2204,(R Z5605 u120 120),Z2204,Z2204⟩,⟨Z3092,(R Z6965 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z689,(R (R Z4228 u84 84) u106 106),(R Z7685 u116 116),Z689⟩,⟨(R u22 Z1505 22),(R Z5059 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 Z2349 48),(R Z5772 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3252 127),Z7063,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z934,(R Z4580 u120 120),Z7833,Z934⟩,⟨Z1799,(R Z5212 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R Z6730 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3508,(R Z7183 u82 82),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7218 u82 82),(R u65 Z24 65)⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨(R u40 Z1835 40),(R Z5241 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2673,(R Z6760 u82 82),Z2673,Z2673⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3793,Z7339,(R (R Z193 u76 76) u84 84)⟩,⟨Z1287,Z4867,Z1287,Z1287⟩,⟨(R (R u103 Z2029 103) u111 111),Z5512,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2981,(R Z6892 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4076 u76 76),(R Z7586 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1401,(R Z4989 u76 76),Z1401,Z1401⟩,⟨(R u48 Z2243 48),Z5653,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3127 63),(R Z6993 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4370,(R (R Z7724 u94 94) u116 116),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5110,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2394,(R Z5841 u106 106),Z2394,Z2394⟩,⟨(R u127 Z3294 127),Z7112,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7236 u82 82),(R u1 Z41 1)⟩,⟨(R u22 Z1082 22),(R Z4745 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1893 u39 39),(R (R Z5265 u84 84) u120 120),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u22 Z2757 22),Z6784,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z264 22),Z3845,(R Z7389 u116 116),(R u22 Z264 22)⟩,⟨Z1303,(R Z4909 u76 76),Z1303,Z1303⟩,⟨(R Z2133 u106 106),Z5541,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),(R (R Z6912 u70 70) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z567,Z4130,(R (R Z7640 u94 94) u116 116),Z567⟩,⟨Z1424,(R Z5011 u76 76),Z1424,Z1424⟩,⟨Z2276,Z5708,Z2276,Z2276⟩,⟨Z3195,(R (R Z7024 u70 70) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z760 15),Z4436,Z7744,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5139,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6194 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R (R Z7254 u82 82) u116 116),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z4775 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1928 40),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2806,(R Z6835 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3877,Z7432,Z353⟩,⟨(R Z1338 u82 82),(R (R Z4928 u76 76) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2150,(R Z5574 u120 120),Z2150,Z2150⟩,⟨(R u127 Z3057 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,Z7663,(R u79 Z647 79)⟩,⟨Z1491,(R (R Z5040 u76 76) u106 106),Z1491,Z1491⟩,⟨Z2329,Z5741,Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R (R Z7042 u82 82) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4502 u120 120),(R Z7766 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1760 u106 106),Z5163,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2546 49),(R Z6716 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7166,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7285 u82 82),Z158⟩,⟨Z1236,(R Z4823 u120 120),Z1236,Z1236⟩,⟨Z1944,(R Z5447 u106 106),Z1944,Z1944⟩,⟨(R u49 Z2932 49),Z6872,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4012,Z7481,(R u65 Z452 65)⟩,⟨Z1381,(R Z4967 u76 76),Z1381,Z1381⟩,⟨(R Z2214 u47 47),Z5611,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3096,(R Z6973 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z694,(R (R Z4242 u84 84) u120 120),(R Z7692 u94 94),Z694⟩,⟨(R u22 Z1509 22),(R Z5063 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2354,(R Z5780 u120 120),Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z7070,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z960,Z4604,Z7838,Z960⟩,⟨Z1815,(R Z5222 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2634 113),Z6738,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,(R Z7187 u82 82),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R Z7193 u82 82),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4651 u106 106),(R Z7843 u116 116),(R Z967 u84 84)⟩,⟨(R u40 Z1824 40),(R (R Z5228 u84 84) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2660,Z6747,Z2660,Z2660⟩⟩,⟨⟨Z164,Z3758,(R (R Z7290 u82 82) u116 116),Z164⟩,⟨Z1262,Z4836,Z1262,Z1262⟩,⟨(R Z1971 u104 104),Z5471,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2952 113),Z6877,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z471,(R Z4040 u120 120),(R Z7567 u94 94),Z471⟩,⟨Z1389,(R Z4973 u76 76),Z1389,Z1389⟩,⟨Z2224,Z5624,Z2224,Z2224⟩,⟨Z3109,(R (R Z6979 u70 70) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z710,Z4318,(R Z7700 u94 94),Z710⟩,⟨(R u22 Z1514 22),(R (R Z5070 u84 84) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u48 Z2360 48),(R Z5796 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3265 63),Z7095,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R (R Z7224 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u22 Z1026 22),(R Z4728 u120 120),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1848,(R Z5248 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2719 49),Z6767,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7348 u94 94),(R u1 Z213 1)⟩,⟨Z1292,(R Z4883 u106 106),Z1292,Z1292⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5521,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2991,(R Z6899 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z517 15),(R Z4088 u76 76),Z7622,(R u15 Z517 15)⟩,⟨Z1406,(R (R Z4995 u76 76) u106 106),Z1406,Z1406⟩,⟨(R u48 Z2249 48),Z5661,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3153 127),(R Z6999 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4384,(R Z7729 u94 94),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R Z5120 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5850 u106 106) u120 120),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3319,(R Z7118 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R (R Z7242 u82 82) u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1093 22),(R Z4751 u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1905,(R Z5271 u84 84),Z1905,Z1905⟩,⟨(R u22 Z2769 22),(R Z6818 u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z7412 u94 94),(R u15 Z308 15)⟩,⟨Z1308,(R Z4915 u76 76),Z1308,Z1308⟩,⟨Z2139,Z5550,Z2139,Z2139⟩,⟨(R u63 Z3023 63),(R Z6917 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z587,Z4140,Z7646,Z587⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5019 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5716,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3201,(R Z7029 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4452,Z7755,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1712,Z5148,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6286,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7144,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7263 u82 82),(R u65 Z127 65)⟩,⟨Z1171,(R Z4782 u84 84),Z1171,Z1171⟩,⟨Z1933,(R Z5302 u84 84),Z1933,Z1933⟩,⟨(R u127 Z2847 127),Z6842,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R Z7440 u94 94),(R u1 Z414 1)⟩,⟨Z1355,(R (R Z4935 u76 76) u84 84),Z1355,Z1355⟩,⟨Z2155,(R Z5584 u120 120),Z2155,Z2155⟩,⟨Z3071,(R Z6941 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R Z4202 u84 84),Z7677,(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),(R (R Z5048 u76 76) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2341,(R Z5754 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7049 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4544 u120 120),Z7789,(R u22 Z877 22)⟩,⟨Z1774,(R Z5176 u106 106),Z1774,Z1774⟩,⟨(R u49 Z2551 49),(R Z6722 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R Z7171 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R Z7198 u82 82),(R u1 Z12 1)⟩,⟨Z974,(R (R Z4663 u106 106) u120 120),(R Z7847 u116 116),Z974⟩,⟨Z1828,(R Z5233 u84 84),Z1828,Z1828⟩,⟨Z2666,(R Z6752 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z174,Z3762,(R Z7296 u94 94),Z174⟩,⟨Z1268,(R Z4852 u106 106),Z1268,Z1268⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5489 u106 106),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6882 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z481,(R Z4052 u76 76),Z7577,Z481⟩,⟨Z1394,(R Z4979 u76 76),Z1394,Z1394⟩,⟨Z2235,(R Z5637 u106 106),Z2235,Z2235⟩,⟨(R Z3118 u116 116),(R (R Z6984 u70 70) u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4342 u106 106),(R Z7708 u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u22 Z1518 22),(R Z5095 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u48 Z2364 48),(R Z5801 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3269 63),Z7101,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7228 u82 82),(R u65 Z34 65)⟩,⟨Z1064,(R Z4737 u76 76),Z1064,Z1064⟩,⟨(R Z1866 u104 104),(R Z5256 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2733 113),Z6775,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R Z7352 u94 94),(R u65 Z238 65)⟩,⟨Z1296,(R Z4888 u106 106),Z1296,Z1296⟩,⟨Z2083,Z5532,Z2083,Z2083⟩,⟨Z3002,(R (R Z6904 u70 70) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),Z7632,(R u15 Z531 15)⟩,⟨Z1410,(R Z5001 u76 76),Z1410,Z1410⟩,⟨(R u48 Z2254 48),(R Z5669 u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3164 127),(R Z7010 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4414,Z7735,(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z5128,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z5867 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7123 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R (R Z7246 u82 82) u94 94),Z88⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4761 u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u103 Z1913 103),(R Z5276 u84 84),(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨Z2796,Z6825,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R Z7423 u94 94),(R u79 Z334 79)⟩,⟨Z1317,(R Z4920 u76 76),Z1317,Z1317⟩,⟨Z2143,Z5557,Z2143,Z2143⟩,⟨(R u63 Z3035 63),(R Z6922 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z591,Z4152,Z7650,Z591⟩,⟨Z1452,(R Z5024 u76 76),Z1452,Z1452⟩,⟨(R Z2316 u47 47),Z5723,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3211,(R (R Z7034 u70 70) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z787 79),Z4468,Z7759,(R u79 Z787 79)⟩,⟨Z1736,(R Z5154 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2539 113),Z6454,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3713,(R Z7278 u82 82),Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4814,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z1937 40),(R (R Z5310 u84 84) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2860,Z6847,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R Z7450 u116 116),(R u65 Z437 65)⟩,⟨Z1366,(R Z4954 u76 76),Z1366,Z1366⟩,⟨Z2162,Z5598,Z2162,Z2162⟩,⟨Z3086,(R Z6945 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z676,(R Z4214 u84 84),Z7681,Z676⟩,⟨(R u22 Z1502 22),(R (R Z5055 u76 76) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2345 u111 111),(R Z5768 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7057 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z922,(R Z4564 u106 106),Z7811,Z922⟩,⟨(R u103 Z1796 103),(R Z5190 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6727 u70 70),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3498,(R Z7176 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7215 u82 82),(R u65 Z21 65)⟩,⟨Z984,(R Z4672 u106 106),(R Z7852 u116 116),Z984⟩,⟨Z1832,(R Z5237 u84 84),Z1832,Z1832⟩,⟨Z2670,(R Z6756 u82 82),Z2670,Z2670⟩⟩,⟨⟨(R Z190 u84 84),Z3767,Z7333,(R Z190 u84 84)⟩,⟨Z1283,(R Z4861 u106 106),Z1283,Z1283⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5506 u120 120),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2977,(R Z6889 u70 70),Z2977,Z2977⟩⟩,⟨⟨Z502,(R Z4064 u76 76),(R Z7583 u94 94),Z502⟩,⟨Z1398,(R (R Z4984 u76 76) u106 106),Z1398,Z1398⟩,⟨(R Z2240 u111 111),(R Z5650 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3122 u116 116),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R (R Z7720 u94 94) u116 116),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5105,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2382,Z5816,Z2382,Z2382⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7233 u82 82),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),(R Z4741 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5261 u84 84) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z6781,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3832,(R Z7385 u116 116),(R u22 Z259 22)⟩,⟨Z1300,(R (R Z4904 u76 76) u84 84),Z1300,Z1300⟩,⟨Z2121,Z5537,Z2121,Z2121⟩,⟨(R Z3012 u106 106),(R (R Z6908 u70 70) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),(R Z7637 u94 94),(R u79 Z556 79)⟩,⟨Z1414,(R Z5006 u76 76),Z1414,Z1414⟩,⟨(R u48 Z2260 48),(R Z5692 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3177,(R Z7014 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4422,Z7740,(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6054 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z7127 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R Z7251 u82 82),(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),(R Z4770 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1925 40),(R Z5284 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z6829 u94 94),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z7429,(R u79 Z343 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4925 u76 76) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2147,(R (R Z5569 u106 106) u120 120),Z2147,Z2147⟩,⟨(R u127 Z3050 127),(R Z6930 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4178 u120 120),(R Z7657 u116 116),(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5036 u76 76) u106 106),Z1470,Z1470⟩,⟨Z2326,(R (R Z5735 u106 106) u120 120),Z2326,Z2326⟩,⟨Z3220,(R Z7038 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4488 u106 106),(R Z7763 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1754,Z5159,Z1754,Z1754⟩,⟨(R u49 Z2543 49),(R Z6713 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7163,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3722,(R Z7282 u82 82),Z152⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4819 u106 106),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z1941,Z5422,Z1941,Z1941⟩,⟨(R Z2881 u24 24),Z6861,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4002,Z7477,(R u65 Z447 65)⟩,⟨Z1375,(R (R Z4963 u76 76) u120 120),Z1375,Z1375⟩,⟨(R Z2210 u47 47),Z5606,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3093,(R Z6970 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z690,(R Z4232 u84 84),(R Z7688 u94 94),Z690⟩,⟨Z1506,(R Z5060 u84 84),Z1506,Z1506⟩,⟨(R u48 Z2350 48),(R Z5773 u106 106),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3253 127),Z7064,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z939,Z4582,Z7835,Z939⟩,⟨Z1800,(R (R Z5215 u84 84) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R Z6731 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7184 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z7219 u82 82),(R u65 Z25 65)⟩,⟨(R Z991 u24 24),(R Z4700 u120 120),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u40 Z1836 40),(R (R Z5244 u84 84) u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2700,(R (R Z6761 u82 82) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3794,(R Z7340 u116 116),Z194⟩,⟨Z1288,(R Z4869 u106 106),Z1288,Z1288⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5514 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2984,(R Z6895 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4080 u76 76),(R Z7587 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1402,(R Z4990 u76 76),Z1402,Z1402⟩,⟨Z2245,Z5654,Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R Z6995 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4372,(R Z7725 u94 94),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5112 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5842 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z7113,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7237 u82 82),(R u1 Z42 1)⟩,⟨(R u22 Z1083 22),(R Z4746 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1894 u39 39),(R Z5266 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u22 Z2762 22),(R Z6790 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u22 Z266 22),Z3847,Z7390,(R u22 Z266 22)⟩,⟨Z1304,(R Z4910 u76 76),Z1304,Z1304⟩,⟨(R Z2134 u106 106),Z5542,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z6913 u70 70) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z579,Z4132,(R Z7641 u94 94),Z579⟩,⟨Z1427,(R Z5012 u76 76),Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5710 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,(R Z7025 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z761 15),(R Z4442 u106 106),(R Z7745 u116 116),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6225 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7134 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R Z7255 u82 82),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R (R Z4777 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1929,(R (R Z5296 u84 84) u106 106),Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R (R Z6836 u94 94) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3878,Z7433,(R u40 Z366 40)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z4930 u76 76) u84 84) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨(R u127 Z3061 127),(R Z6936 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4194 u84 84),(R Z7664 u116 116),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5041 u76 76) u106 106),Z1492,Z1492⟩,⟨Z2330,Z5745,Z2330,Z2330⟩,⟨(R Z3227 u94 94),(R Z7043 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4504 u120 120),(R Z7767 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1761,Z5164,Z1761,Z1761⟩,⟨(R u49 Z2547 49),(R Z6718 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z7167 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R Z7286 u82 82),Z159⟩,⟨Z1247,Z4824,Z1247,Z1247⟩,⟨Z1955,(R Z5457 u106 106),Z1955,Z1955⟩,⟨(R u113 Z2940 113),Z6873,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4016,Z7484,Z455⟩,⟨Z1382,(R Z4968 u76 76),Z1382,Z1382⟩,⟨Z2217,(R Z5614 u120 120),Z2217,Z2217⟩,⟨Z3097,(R Z6974 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z695,(R Z4246 u84 84),(R Z7693 u94 94),Z695⟩,⟨Z1510,(R Z5064 u84 84),Z1510,Z1510⟩,⟨Z2355,Z5781,Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R Z7071 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z961,(R Z4610 u120 120),Z7839,Z961⟩,⟨Z1818,(R Z5223 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2635 113),Z6742,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3534,(R Z7189 u82 82),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R Z7194 u82 82),(R u1 Z6 1)⟩,⟨Z969,(R Z4652 u106 106),Z7844,Z969⟩,⟨(R u40 Z1825 40),(R Z5229 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2662,(R Z6748 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z165,Z3759,(R (R Z7291 u82 82) u116 116),Z165⟩,⟨Z1264,(R Z4842 u106 106),Z1264,Z1264⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5474 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6878 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z4044,Z7568,Z472⟩,⟨Z1390,(R (R Z4976 u76 76) u120 120),Z1390,Z1390⟩,⟨Z2225,(R Z5633 u106 106),Z2225,Z2225⟩,⟨Z3110,(R Z6980 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4320,(R (R Z7702 u94 94) u116 116),(R (R Z718 u70 70) u94 94)⟩,⟨(R u22 Z1515 22),(R Z5071 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u48 Z2361 48),(R Z5797 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3266 63),(R Z7096 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7225 u82 82),(R u65 Z30 65)⟩,⟨(R u22 Z1031 22),(R Z4733 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1853,(R Z5249 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2727 113),(R Z6768 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7349 u94 94),(R u65 Z232 65)⟩,⟨Z1293,(R Z4884 u106 106),Z1293,Z1293⟩,⟨(R u40 Z2049 40),(R Z5525 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2992,(R Z6900 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4094 u76 76) u106 106),Z7626,(R u15 Z518 15)⟩,⟨Z1407,(R Z4996 u76 76),Z1407,Z1407⟩,⟨Z2251,Z5662,Z2251,Z2251⟩,⟨(R u127 Z3154 127),(R Z7000 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4396 u106 106),(R (R Z7730 u94 94) u116 116),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),Z5125,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z5851 u106 106) u120 120),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3320,(R Z7119 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7243 u82 82) u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1094 22),Z4754,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1906,(R Z5272 u84 84),Z1906,Z1906⟩,⟨(R u22 Z2773 22),Z6819,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3860,Z7413,(R u15 Z317 15)⟩,⟨Z1310,(R Z4916 u76 76),Z1310,Z1310⟩,⟨Z2140,(R Z5552 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R Z6919 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,Z4142,Z7647,Z588⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5020 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5718 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3203,(R Z7030 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4458 u120 120),(R Z7756 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1733,(R Z5150 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2536 113),Z6302,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7147,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7264 u82 82),(R u65 Z128 65)⟩,⟨Z1174,(R Z4783 u84 84),Z1174,Z1174⟩,⟨Z1934,(R (R Z5304 u84 84) u120 120),Z1934,Z1934⟩,⟨(R u127 (R u103 Z2849 103) 127),Z6843,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R (R Z7441 u94 94) u116 116),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z4936 u76 76) u84 84),Z1356,Z1356⟩,⟨Z2156,(R Z5585 u120 120),Z2156,Z2156⟩,⟨Z3073,(R Z6942 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z660 79),(R Z4204 u84 84),Z7678,(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),(R Z5049 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2342 u111 111),Z5756,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3238 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z881 22),Z4548,(R Z7794 u116 116),(R u22 Z881 22)⟩,⟨(R Z1787 u39 39),(R Z5177 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2572 113),(R Z6723 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z7172,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R (R Z7199 u82 82) u116 116),(R u1 Z18 1)⟩,⟨Z978,(R (R Z4664 u106 106) u120 120),Z7848,Z978⟩,⟨(R u40 Z1829 40),(R Z5234 u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2667,(R (R Z6753 u82 82) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z180,Z3763,(R Z7304 u116 116),Z180⟩,⟨Z1273,(R Z4856 u120 120),Z1273,Z1273⟩,⟨(R u103 Z2015 103),(R (R Z5491 u106 106) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2961,Z6883,Z2961,Z2961⟩⟩,⟨⟨Z483,(R (R Z4054 u76 76) u84 84),(R Z7578 u94 94),Z483⟩,⟨Z1395,(R Z4980 u76 76),Z1395,Z1395⟩,⟨(R Z2236 u111 111),(R Z5640 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3119 u116 116),(R (R Z6986 u70 70) u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4344 u106 106),(R Z7711 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1519,Z5100,Z1519,Z1519⟩,⟨Z2367,Z5805,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7102,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7229 u82 82),Z35⟩,⟨(R Z1070 u86 86),(R Z4738 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5257 u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R Z6776 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7356,(R u65 Z239 65)⟩,⟨Z1297,Z4897,Z1297,Z1297⟩,⟨Z2084,Z5533,Z2084,Z2084⟩,⟨Z3004,(R (R Z6905 u70 70) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),(R Z7633 u94 94),(R u79 Z550 79)⟩,⟨Z1411,(R Z5002 u76 76),Z1411,Z1411⟩,⟨(R u48 Z2255 48),Z5678,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3165 127),(R Z7011 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4416,Z7736,(R u79 Z749 79)⟩,⟨(R u88 Z1649 88),Z5129,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),(R Z5872 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7124 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R Z7247 u82 82) u94 94),(R u1 Z91 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4763,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1917,(R (R Z5278 u84 84) u106 106),Z1917,Z1917⟩,⟨(R Z2800 u120 120),(R Z6826 u116 116),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3866,Z7424,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1318,(R (R Z4922 u76 76) u84 84),Z1318,Z1318⟩,⟨Z2144,Z5558,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z6926 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4164 u106 106),Z7651,Z618⟩,⟨Z1454,(R (R Z5026 u76 76) u120 120),Z1454,Z1454⟩,⟨(R Z2317 u47 47),Z5724,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3214,(R (R Z7035 u70 70) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z792 79),Z4470,(R Z7760 u116 116),(R u79 Z792 79)⟩,⟨Z1737,Z5155,Z1737,Z1737⟩,⟨(R u113 Z2540 113),(R Z6494 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7160 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7279 u82 82),Z141⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z4815,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u40 Z1938 40),(R (R Z5311 u84 84) u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u40 Z2862 40),Z6851,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3984 u84 84),(R Z7458 u116 116),(R u65 Z440 65)⟩,⟨Z1369,(R Z4957 u76 76),Z1369,Z1369⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z3087,(R Z6959 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z682,(R Z4216 u84 84),(R Z7682 u116 116),Z682⟩,⟨Z1503,(R Z5056 u76 76),Z1503,Z1503⟩,⟨(R Z2347 u111 111),(R Z5769 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z925,Z4568,Z7813,Z925⟩,⟨(R u103 Z1797 103),(R Z5191 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2594,(R (R Z6728 u70 70) u116 116),Z2594,Z2594⟩,⟨Z3505,(R (R Z7177 u82 82) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R (R Z7216 u82 82) u94 94),(R u65 Z22 65)⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨Z1833,(R Z5238 u84 84),Z1833,Z1833⟩,⟨Z2671,(R Z6758 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3771,Z7335,(R (R Z191 u76 76) u84 84)⟩,⟨Z1285,(R Z4865 u120 120),Z1285,Z1285⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5510,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2978,(R (R Z6890 u70 70) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z506 u76 76),(R Z4072 u76 76),(R Z7584 u94 94),(R Z506 u76 76)⟩,⟨Z1399,(R Z4985 u76 76),Z1399,Z1399⟩,⟨(R Z2241 u111 111),(R Z5651 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3123 u116 116),(R (R Z6990 u70 70) u94 94),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R Z7722 u94 94),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2383,(R Z5838 u106 106),Z2383,Z2383⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7107 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7234 u82 82),(R u1 Z39 1)⟩,⟨Z1075,(R Z4742 u76 76),Z1075,Z1075⟩,⟨Z1871,(R Z5262 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6782 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3842,Z7386,(R u22 Z261 22)⟩,⟨Z1301,(R Z4906 u76 76),Z1301,Z1301⟩,⟨(R Z2130 u106 106),(R Z5539 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3013,(R (R Z6909 u70 70) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),(R Z4122 u84 84),(R Z7638 u94 94),(R u79 Z557 79)⟩,⟨Z1420,(R (R Z5009 u76 76) u120 120),Z1420,Z1420⟩,⟨(R u48 Z2261 48),(R Z5705 u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R Z7022 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z758,Z4424,Z7742,Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5137,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6170 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R Z7252 u82 82),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R Z4772 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1926 40),(R (R Z5292 u84 84) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2804 u86 86),(R Z6830 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3875,Z7430,(R u103 (R u79 Z344 79) 103)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4926 u76 76) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2148,(R Z5570 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3051 127),(R Z6931 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4182,Z7659,(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5037 u76 76) u106 106),Z1471,Z1471⟩,⟨Z2327,(R Z5736 u106 106),Z2327,Z2327⟩,⟨Z3224,(R Z7040 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4492,Z7764,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1757,Z5160,Z1757,Z1757⟩,⟨(R u49 Z2544 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R Z7164 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z153,Z3724,(R Z7283 u82 82),Z153⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z4820,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨Z1942,(R Z5424 u106 106),Z1942,Z1942⟩,⟨(R u49 Z2920 49),Z6869,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4004,Z7479,(R u65 Z449 65)⟩,⟨Z1376,(R Z4964 u76 76),Z1376,Z1376⟩,⟨(R Z2211 u47 47),Z5607,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3094,(R (R Z6971 u70 70) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z691,(R Z4234 u84 84),(R Z7689 u94 94),Z691⟩,⟨Z1507,(R Z5061 u84 84),Z1507,Z1507⟩,⟨(R u48 Z2351 48),Z5777,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3254 127),(R Z7065 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z940,Z4584,Z7836,Z940⟩,⟨(R u103 Z1808 103),(R (R Z5219 u84 84) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2632 113),Z6735,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3515,(R (R Z7185 u82 82) u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7221 u82 82),(R u65 Z26 65)⟩,⟨(R Z992 u24 24),Z4708,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 Z1837 40),(R Z5245 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2706 49),(R Z6762 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,Z7341,(R u1 Z200 1)⟩,⟨Z1289,Z4870,Z1289,Z1289⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5515,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2986,(R Z6896 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R Z510 u106 106),(R Z4082 u76 76),Z7596,(R Z510 u106 106)⟩,⟨Z1403,(R Z4991 u76 76),Z1403,Z1403⟩,⟨Z2246,(R Z5656 u106 106),Z2246,Z2246⟩,⟨(R u63 Z3140 63),(R Z6996 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4374,(R Z7726 u94 94),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5113,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5844 u106 106) u120 120),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7114,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7238 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1084 22),(R (R Z4748 u76 76) u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u103 Z1899 103),(R Z5267 u84 84),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u22 Z2766 22),Z6791,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u22 Z267 22),Z3848,(R Z7392 u116 116),(R u22 Z267 22)⟩,⟨Z1305,(R Z4911 u76 76),Z1305,Z1305⟩,⟨Z2135,(R Z5544 u106 106),Z2135,Z2135⟩,⟨(R Z3017 u106 106),(R (R (R Z6914 u70 70) u82 82) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z580,Z4134,(R Z7642 u94 94),Z580⟩,⟨Z1433,(R (R Z5014 u76 76) u106 106),Z1433,Z1433⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5711,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3198,(R Z7026 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4444 u106 106),Z7746,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5145 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R Z7256 u82 82),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R Z4778 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1930,(R (R Z5297 u84 84) u106 106),Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R Z6837 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3879,(R Z7434 u94 94),(R u88 Z385 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4931 u76 76) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2152,(R Z5578 u120 120),Z2152,Z2152⟩,⟨(R u127 Z3062 127),(R Z6937 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4196 u84 84),Z7666,(R u79 Z656 79)⟩,⟨Z1493,(R (R Z5044 u76 76) u120 120),Z1493,Z1493⟩,⟨Z2338,(R Z5750 u120 120),Z2338,Z2338⟩,⟨(R Z3228 u94 94),(R Z7044 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4506,Z7768,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u106 106),(R Z5172 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),(R Z6719 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,Z7168,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3741,(R (R Z7287 u82 82) u116 116),Z160⟩,⟨Z1248,Z4825,Z1248,Z1248⟩,⟨Z1956,Z5464,Z1956,Z1956⟩,⟨(R u113 Z2943 113),Z6874,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R Z4024 u106 106),Z7485,Z459⟩,⟨Z1383,(R Z4969 u76 76),Z1383,Z1383⟩,⟨Z2218,Z5615,Z2218,Z2218⟩,⟨Z3100,(R Z6976 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z696,(R Z4250 u84 84),(R (R Z7694 u94 94) u116 116),Z696⟩,⟨(R u22 Z1511 22),(R (R Z5066 u84 84) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2357,Z5782,Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R Z7079 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4620,(R Z7840 u116 116),(R Z964 u84 84)⟩,⟨(R u40 Z1819 40),(R Z5224 u84 84),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2636 113),Z6744,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7190 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36222 ok36222)
