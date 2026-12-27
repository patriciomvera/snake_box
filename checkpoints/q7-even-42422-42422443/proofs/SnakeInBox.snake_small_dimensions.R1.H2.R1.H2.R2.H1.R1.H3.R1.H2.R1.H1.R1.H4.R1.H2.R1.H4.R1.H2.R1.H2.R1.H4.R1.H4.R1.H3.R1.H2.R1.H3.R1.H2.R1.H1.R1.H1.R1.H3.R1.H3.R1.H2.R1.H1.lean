import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 1044946171204288548) (lf 57349)) (node (lf 1581217) (lf 79172354015248) (lf 1581217) (lf 1581217)) (node (lf 47834058006599) (lf 98961684234292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200723048) (lf 118760812568650) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9664798854) (lf 837759151358033948) (lf 990893079265771576) (lf 9664798854)) (node (lf 24741897609229) (lf 105558217064472) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 105558754033728) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599005) (lf 7305676339897124077576) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731940489) (lf 864793393975787578) (lf 8707908146763358076998) (lf 9731940489)) (node (lf 33538930286613) (lf 837755298235498524) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839352759550854397980) (lf 119854284357716) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3490077) (lf 6272640659568023879692) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 119857707155546) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078618) (lf 9297996777246626889772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 108858027065380) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 8117396136133673811988) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 837759150552727568) (lf 8117396146029278461990) (lf 1204363)) (node (lf 3691372583) (lf 963856087935844376) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 837769594302578742) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980418741) (lf 630578717038575624) (lf 16980418741) (lf 16980418741))) (node (node (lf 1155085) (lf 810742501865848876) (lf 8117513249515194957880) (lf 1155085)) (node (lf 1433647) (lf 8053686296) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 113254932774984) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105595) (lf 882780298319200264) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 107215269199936) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 85769423749148) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752254075040) (lf 74771019038728) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522857) (lf 972875385442549772) (lf 3522857) (lf 3522857))) (node (node (lf 85835946946058649289785356) (lf 79170474541072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 94563637755948) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 909832139229970470) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 990910675210174484) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 89620666875928) (lf 8707691958588081111082) (lf 4630814725)) (node (lf 3825524745) (lf 94566053412888) (lf 3825524745) (lf 3825524745)) (node (lf 129206509461643) (lf 100063611879478) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 810743601377476654) (lf 1062960569982206012) (lf 95118293082253)) (node (lf 12953444497) (lf 6420241642551826022428) (lf 12953444497) (lf 12953444497)) (node (lf 1777878) (lf 138546787287112) (lf 1777878) (lf 1777878)) (node (lf 8657969217) (lf 8707754990291166740488) (lf 8657969217) (lf 8657969217))) (node (node (lf 99516339626131) (lf 119859854393416) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 1134992876326518812) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 801717705861644300) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 8560172032700990390284) (lf 3162419) (lf 3162419))) (node (node (lf 990879889489035404) (lf 7084324422609508073488) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564855) (lf 819750795330633774) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 118759201955890) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178861) (lf 93462515236900) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 8560118010396182773810) (lf 13355835527)) (node (lf 58827831894059) (lf 98963563118616) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285601153092) (lf 1135009369000869946) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980598971) (lf 1044909887320260616) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892722831) (lf 98966986162228) (lf 8560199085085080240196) (lf 13892722831)) (node (lf 100617462112403) (lf 783712102706954268) (lf 100617462112403) (lf 100617462112403)) (node (lf 990912328639266970) (lf 8053751884) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408145) (lf 7231790286609372577804) (lf 3408145) (lf 3408145))) (node (node (lf 12282159239) (lf 113262784872526) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897460) (lf 7084360466799689891884) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906676933) (lf 882786897200971796) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 747678904554389524) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 1135002771931463726) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 127550328922172) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 111055640952868) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 107215269134371) (lf 127557845188644) (lf 155655)) (node (lf 352291) (lf 963849493148254224) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 98961684267060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255332403) (lf 1062960569982378058) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 89620667236380) (lf 7453367412465659838520) (lf 5033271307)) (node (lf 59926403964941) (lf 105561169854488) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 105561169952832) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153060609606910172) (lf 801715504489578504) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10805715081) (lf 107214866579514) (lf 1044953874362597450) (lf 10805715081)) (node (lf 12148170901) (lf 864776895194464284) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 117655798153302) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473695) (lf 7453232280287582666764) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 138551552344176) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 864785693971841068) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642313) (lf 120952655151140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 7305793440084505690132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 107212048007184) (lf 1062940778772791334) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1134992876326060056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477237857281671176) (lf 864791191529979958) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16242213044) (lf 630578718649188360) (lf 16242213044) (lf 16242213044))) (node (node (lf 42334217707533) (lf 94562832375852) (lf 8560280143281303289912) (lf 42334217707533)) (node (lf 11142328850567594819598) (lf 113257751363608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 7516815432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 118756383096840) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 107215269298240) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 85767544733724) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 909801897895477256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 972878683977482252) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 79172890460176) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 8043708252224643252268) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726091) (lf 990896932522786854) (lf 15906726091) (lf 15906726091)) (node (lf 3473755) (lf 8707854076080038838292) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 95668450738200) (lf 1062942977796046890) (lf 10000375941)) (node (lf 7046897701) (lf 927837185984806936) (lf 7046897701) (lf 7046897701)) (node (lf 1053962173196812426) (lf 864793388137316410) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13872528070710259417144) (lf 8117233999950018412552) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 774698310208405636) (lf 864786796906020910) (lf 129756868476988) (lf 774698310208405636)) (node (lf 11678351504) (lf 774704902646890524) (lf 11678351504) (lf 11678351504)) (node (lf 67626072694859) (lf 119854821228616) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162371) (lf 8707773004689676255240) (lf 3162371) (lf 3162371))) (node (node (lf 98966046916740) (lf 13087211592) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 9298140883638609985564) (lf 4362543157) (lf 4362543157)) (node (lf 8929278100447367282850) (lf 891789698409218060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473719) (lf 972888579582279692) (lf 3473719) (lf 3473719))) (node (node (lf 221207) (lf 774698308261478416) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 864786791604420654) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016382146554406048989228) (lf 101161445589048) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342701) (lf 990885382684229668) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 10939662360) (lf 8560172053591711318066) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 100060658843672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339945998) (lf 102262635364410) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 878304194132918326) (lf 990910678431400004) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 7084360458003596869660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 117655797940300) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 8559955859918876213260) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 7516880931) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 810742498443296812) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 118757188689940) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 945837291111481364) (lf 3260741) (lf 3260741))) (node (node (lf 855771900466610318) (lf 864770298930003984) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 819754096281436212) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 118760409915460) (lf 16040943823) (lf 16040943823)) (node (lf 3187075) (lf 891820483057057828) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1062977062656868388) (lf 1138821)) (node (lf 1466531) (lf 783712100156669976) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 98964100251700) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990867) (lf 1062964968028889170) (lf 1990867) (lf 1990867))) (node (node (lf 11476770955) (lf 107212853379100) (lf 8560172056890246201400) (lf 11476770955)) (node (lf 59927477723149) (lf 7516782616) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 9298086860234290741312) (lf 133605361377491) (lf 133605361377491)) (node (lf 1056863) (lf 828737102253850632) (lf 1056863) (lf 1056863))) (node (node (lf 1543675923) (lf 963872585778118714) (lf 8707908148962381332554) (lf 1543675923)) (node (lf 31339772796967) (lf 864776897878818844) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 666607518017028104) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 8707610877302113878028) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 783705503086870544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 927836086473392172) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638249700) (lf 860280998456541222) (lf 15638249700) (lf 15638249700)) (node (lf 3440975) (lf 8560172037099036901396) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 8707773021182350671910) (lf 1409359877)) (node (lf 819750800901554310) (lf 864785690750451736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060747) (lf 100063611781174) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121147479) (lf 972854494452875272) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 927836092177694764) (lf 909834881834975292) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 8053751832) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 963883575726948424) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023615) (lf 7453367386077380771848) (lf 2023615) (lf 2023615))) (node (node (lf 46731190542357) (lf 107215269527616) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 85769960652828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 1044940126038065160) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 118756651532300) (lf 3506477) (lf 3506477))) (node (node (lf 121506840682645) (lf 6862891436130552741904) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899516968988) (lf 1135001672419541036) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846250187) (lf 1062954526560845862) (lf 16846250187) (lf 16846250187)) (node (lf 3244381) (lf 91263491948580) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 102265520603160) (lf 8560172049193664806954) (lf 1105927)) (node (lf 1333122668064718884) (lf 95665565057048) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 42336231399437) (lf 864793391090106426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693423836756508728) (lf 765686706262540296) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1171471) (lf 95668451049518) (lf 7453376426261984362564) (lf 1171471)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 113255335444556) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 8707809033486695284744) (lf 3285391) (lf 3285391))) (node (node (lf 1677910035) (lf 117660831105100) (lf 1677910035) (lf 1677910035)) (node (lf 8120639541) (lf 783720897994670124) (lf 8120639541) (lf 8120639541)) (node (lf 7047258149) (lf 990868890211549196) (lf 7047258149) (lf 7047258149)) (node (lf 3178813) (lf 972892977628856332) (lf 3178813) (lf 3178813))) (node (node (lf 778263) (lf 7084360451406527102992) (lf 778263) (lf 778263)) (node (lf 12953526433) (lf 95665565270062) (lf 12953526433) (lf 12953526433)) (node (lf 139104127639725) (lf 1044936275599810616) (lf 139104127639725) (lf 139104127639725)) (node (lf 3441009) (lf 101159096746020) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1677860873) (lf 138551552344088) (lf 1044953872751984690) (lf 1677860873)) (node (lf 102816082649227) (lf 100063611633688) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197967) (lf 927847081589669952) (lf 13893197967) (lf 13893197967)) (node (lf 68726792364093) (lf 7748380183268449107976) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 8707854102468317904964) (lf 10035172900632860393480)) (node (lf 1482805) (lf 810733702887145500) (lf 1482805) (lf 1482805)) (node (lf 68725718605901) (lf 8053981260) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326229) (lf 828739301008506892) (lf 3326229) (lf 3326229))) (node (node (lf 10330428896601853558792) (lf 13087211604) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 819749695013699628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 105014500835364) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 6567788569145960087572) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 79169938063376) (lf 2214797329) (lf 2214797329)) (node (lf 97926090784102505085681668) (lf 9297996781644673400884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040714415) (lf 1062957271447494724) (lf 16040714415) (lf 16040714415)) (node (lf 3416479) (lf 990899676335603748) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 7453286337776762372134) (lf 1138823)) (node (lf 3557072901) (lf 85766739034136) (lf 3557072901) (lf 3557072901)) (node (lf 963883583311200390) (lf 1135006070466347060) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315731) (lf 1044956066809110620) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 107212853608476) (lf 972888582535069752) (lf 11476885643)) (node (lf 15906218155) (lf 5637767192) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970752647314) (lf 981890279399964736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974959) (lf 972878683709046792) (lf 974959) (lf 974959))) (node (node (lf 10134659219) (lf 107214866874426) (lf 1062970472834891868) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 927827290380369948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810593) (lf 860285394489851912) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 7305676342096147333132) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 864770297587499024) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 94565516771372) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908966) (lf 105014501015590) (lf 1908966) (lf 1908966)) (node (lf 3195219) (lf 8117477200926966628372) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483134469) (lf 107212048302096) (lf 8707908129171172032550) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 94563637493784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 100063611813942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 666607514057605128) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098436) (lf 981891932693938220) (lf 1062957271447273532) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 119854821228568) (lf 131403384938639) (lf 131403384938639)) (node (lf 972895731106496662) (lf 117653516222536) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8658067569) (lf 8560172030501967134728) (lf 8658067569) (lf 8658067569))) (node (node (lf 83417800140907063963435012) (lf 113262784528456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 927827293198991388) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 76972189581324) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 7453367388276404027404) (lf 3440943) (lf 3440943))) (node (node (lf 8117288054694580748428) (lf 702640712344371216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 1135001672419770412) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 1044940128319766570) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 990883183660941348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 13086818328) (lf 8707773023381373927466) (lf 10134560903)) (node (lf 32438747504683) (lf 98960878764056) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 1135009369000837178) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255135803) (lf 891787497707962376) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301985295) (lf 95668451344430) (lf 8707755023276515573828) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 7084333436405832597532) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855819) (lf 1135020364117164108) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244301) (lf 8707854069482969071624) (lf 3244301) (lf 3244301))) (node (node (lf 3691175943) (lf 13087211596) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023577) (lf 783720900679024684) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906709733) (lf 860278798225293332) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 1062968268711362572) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 810727105817378832) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 927837186387722286) (lf 565315) (lf 565315)) (node (lf 130307833233580) (lf 14496292924) (lf 130307833233580) (lf 130307833233580)) (node (lf 3539313) (lf 1044936275599491108) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79174032212100) (lf 810737553593761820) (lf 882806686598266936) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 102260219002904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071970524325265550) (lf 105560633049152) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 114852675792889672121417788) (lf 8707610875103090622472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1224996691971768328) (lf 107214598438966) (lf 8560235114981610897478) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 819740902141902876) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995575837) (lf 113257214541902) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473689) (lf 909804095509135372) (lf 3473689) (lf 3473689))) (node (node (lf 3959660571) (lf 117660831318102) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 7084387488397454164012) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 12818284580) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 972875385979420692) (lf 3424585) (lf 3424585))) (node (node (lf 12953329821) (lf 1134986279256653840) (lf 12953329821) (lf 12953329821)) (node (lf 15302435010) (lf 864790092018352180) (lf 15302435010) (lf 15302435010)) (node (lf 13577380161132323242088) (lf 990900776048754758) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539325) (lf 1044943972181000228) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 1062960569982205988) (lf 90117)) (node (lf 1335331) (lf 79172890886160) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 98963563282484) (lf 56630151028807) (lf 56630151028807)) (node (lf 1657395039200706664) (lf 990902975072010314) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9664798852) (lf 864780749122306076) (lf 1044936275599523896) (lf 9664798852)) (node (lf 59926403964965) (lf 105558753935384) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026200147) (lf 963875879145537600) (lf 63228026200147) (lf 63228026200147)) (node (lf 17249050861) (lf 8117333079141820743688) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805715085) (lf 878307492936286266) (lf 972892981789605962) (lf 10805715085)) (node (lf 33538661720085) (lf 837755300114546716) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492372788972978204) (lf 1135026961187029076) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3522845) (lf 6789149493632830849036) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 119859854639194) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998013082) (lf 864785691287486508) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266164902) (lf 111057050353700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260747) (lf 8560117993903508357140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 878307490117713936) (lf 8560118003799113007142) (lf 1335435)) (node (lf 3154436103) (lf 981870486713761816) (lf 3154436103) (lf 3154436103)) (node (lf 57729259986953) (lf 864791188845625398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16913416420) (lf 6124949611188743929864) (lf 16913416420) (lf 16913416420))) (node (node (lf 42333143932939) (lf 837764099630121004) (lf 990910677626093624) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 138546787221528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1531274456545771540) (lf 5637767240) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2105591) (lf 891787497708158984) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 105564055633984) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 85769960620060) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 74773166522376) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 828739301277106188) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 963849490866044944) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 94565516804140) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 945860936248999974) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 1044953870738718740) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 107212852920344) (lf 882798990016872490) (lf 9463472261)) (node (lf 7046897703) (lf 1135001672419213336) (lf 7046897703) (lf 7046897703)) (node (lf 1053962173398212802) (lf 100063612108854) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577650871) (lf 7305577260705321746440) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 1044950569250865212) (lf 95118293049477)) (node (lf 12953428113) (lf 6641602571436743295004) (lf 12953428113) (lf 12953428113)) (node (lf 51133398278219) (lf 981902372551442504) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 972888579313844232) (lf 2105597) (lf 2105597))) (node (node (lf 99516339626117) (lf 7516782627) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655833) (lf 963856089681149980) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 828739303625916428) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 8707745985290935238668) (lf 3227955) (lf 3227955))) (node (node (lf 270359) (lf 774698305577123856) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 819750797746552878) (lf 1564847) (lf 1564847)) (node (lf 62129722466349) (lf 990889780932476978) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244397) (lf 882798990016725028) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 13086916632) (lf 1044932977064640562) (lf 11208417415)) (node (lf 90067113590792198824411146) (lf 98964099989528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153036) (lf 102262098264122) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315707) (lf 1062924286098178056) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 98964099989539) (lf 8707773037675025088580) (lf 11745222795)) (node (lf 133602945179827) (lf 783712104586002460) (lf 133602945179827) (lf 133602945179827)) (node (lf 1126020867820241050) (lf 138546787287116) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3440913) (lf 7453151215494289850380) (lf 3440913) (lf 3440913))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 12416630964) (lf 810742495758942252) (lf 12416630964) (lf 12416630964)) (node (lf 1876165) (lf 891794096455729172) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 828743699055018004) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 9297996761853464100880) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 6863008549512073887796) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 129749620613180) (lf 7584211023) (lf 7584211023)) (node (lf 3473785) (lf 14496006180) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 13086818339) (lf 129756868476964) (lf 155659)) (node (lf 417827) (lf 79172891181072) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 98964100186164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7718199347) (lf 118761349439570) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 107212853280796) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 33538124849165) (lf 1135012667535654936) (lf 33538124849165) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 1135012667535753280) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1056891) (lf 972875385174114312) (lf 1056891) (lf 1056891))) (node (node (lf 1187977) (lf 927848738104918074) (lf 1062968272872112202) (lf 1187977)) (node (lf 12416622741) (lf 864776895462899740) (lf 12416622741) (lf 12416622741)) (node (lf 16980353181) (lf 138546787582064) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 972868788372684812) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 138551552344184) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 864785694508711980) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098345) (lf 127556167467044) (lf 8121098345) (lf 8121098345)) (node (lf 3490125) (lf 7453367392674450538516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 927848735286345744) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 783720896249823256) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 864791192066850870) (lf 1663051) (lf 1663051)) (node (lf 138554707312820) (lf 7231754255613330292744) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 42333143932933) (lf 107213927022636) (lf 8707854095871248138296) (lf 42333143932933)) (node (lf 11745452199) (lf 1135020364117164056) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 8053686344) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056431) (lf 990866690986704904) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 963877535526600768) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 945830694914506760) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 8117396131735627300876) (lf 3375405) (lf 3375405))) (node (node (lf 121506572230805) (lf 1134986279256260624) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 927836089292013612) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726059) (lf 990883183862710310) (lf 15906726059) (lf 15906726059)) (node (lf 3490139) (lf 765703198936973348) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 98966985670680) (lf 7305793452179133595690) (lf 13221601413)) (node (lf 7046733833) (lf 95663149137944) (lf 7046733833) (lf 7046733833)) (node (lf 8634058124478159274122) (lf 7600923351756606799930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1693423836756623416) (lf 8559955857719852957704) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 774704907479523466) (lf 878307492130979886) (lf 1044956066809086012) (lf 774704907479523466)) (node (lf 105564794618000) (lf 774704902915325980) (lf 105564794618000) (lf 105564794618000)) (node (lf 104576584825608357357961242) (lf 8053981256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 972892977360420872) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 138551552344136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 85769960947740) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876069) (lf 909804096918732812) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 8117477196528920117260) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 774698308798349328) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 95662612480046) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630434348) (lf 891813887665029176) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3285391) (lf 1044928579017981988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 13087146008) (lf 8707746006181656166450) (lf 1122313)) (node (lf 102816082665643) (lf 927841584031383576) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322920488879339913230) (lf 1135009369001164858) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2072701) (lf 747672308961034248) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 878307492667850806) (lf 1044953873959944260) (lf 13892968591)) (node (lf 8929043885775664726162) (lf 810733699665920028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398294605) (lf 119854284357708) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178773) (lf 8707529812508821061644) (lf 3178773) (lf 3178773))) (node (node (lf 84626873552489231146975240) (lf 10939662420) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 810742498980167724) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 990873288258060308) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 118757188206612) (lf 3293509) (lf 3293509))) (node (node (lf 2214830105) (lf 864770300809052176) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 7084387492795500675124) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943791) (lf 990899676537126980) (lf 16040943791) (lf 16040943791)) (node (lf 3219847) (lf 909834881834975268) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 878287698908119056) (lf 6567806593440074252326) (lf 1204357)) (node (lf 3557138469) (lf 819740897712504856) (lf 3557138469) (lf 3557138469)) (node (lf 118211393151111) (lf 963869284357554228) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990835) (lf 120960775348316) (lf 1990835) (lf 1990835))) (node (node (lf 13624254603) (lf 963877533110681628) (lf 8707746009480191049784) (lf 13624254603)) (node (lf 11068532865973856059428) (lf 8053653528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 133605092909203) (lf 105560633147456) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007735) (lf 7231952413996934955016) (lf 1007735) (lf 1007735))) (node (node (lf 3422724115) (lf 963877535123947578) (lf 1062968273408983122) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 864776898415689756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 74773166325768) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 6789167508031340363788) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 810727101253746704) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 94563637723180) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638249700) (lf 860285396503117862) (lf 15638249700) (lf 15638249700)) (node (lf 3490127) (lf 8707745989688981749780) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483101701) (lf 981874338628845584) (lf 8560235097389424853030) (lf 2483101701)) (node (lf 1035927981531652258) (lf 94562832187416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 1135007169977581622) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 8117197971152999383048) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 927848737165393964) (lf 118760409694268) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 138546787287064) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 981897974504865864) (lf 119311441649815) (lf 119311441649815)) (node (lf 1958079) (lf 7748515291257270468616) (lf 1958079) (lf 1958079))) (node (node (lf 46730922074117) (lf 107215269593152) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 1134992876326453276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 1044909887320743944) (lf 1876131) (lf 1876131)) (node (lf 3522861) (lf 1044912086343712780) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682637) (lf 7084252365015470014480) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 963864885774172204) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 1062940778773078054) (lf 16846250155) (lf 16846250155)) (node (lf 3277149) (lf 882796790993436708) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 107214866432024) (lf 8707746001783609655338) (lf 4764803079)) (node (lf 1333122668064718856) (lf 1135002771930857496) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59929625469003) (lf 9298023806540972556346) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056315) (lf 828737101985251336) (lf 2056315) (lf 2056315))) (node (node (lf 1140973575) (lf 107214061338670) (lf 972886384317087812) (lf 1140973575)) (node (lf 32439284441139) (lf 774704905331245084) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 963883575726948428) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 1044953869933412360) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 119859854393420) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 783720898263105580) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 1044912086343999500) (lf 7315693637) (lf 7315693637)) (node (lf 3277117) (lf 8117513225325939146764) (lf 3277117) (lf 3277117))) (node (node (lf 778255) (lf 810727102596153360) (lf 778255) (lf 778255)) (node (lf 17248559289) (lf 927837185985052718) (lf 17248559289) (lf 17248559289)) (node (lf 139104127590573) (lf 107758515421244) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457393) (lf 882806686598234148) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852274697) (lf 774708756574732316) (lf 1062968271261499442) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 1135007169977434136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 105558754000960) (lf 16040714439) (lf 16040714439)) (node (lf 14020102025499227553884) (lf 972868788104249352) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1224988445433233416) (lf 107214598209590) (lf 8707908145663846449220) (lf 1224988445433233416)) (node (lf 33538930286643) (lf 7084369465202851627036) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398229021) (lf 138546787582028) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375385) (lf 76969840771084) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345598984) (lf 138551552344148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 7600878308063751618604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 105015306240036) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 6789149498030877360148) (lf 3227975) (lf 3227975))) (node (node (lf 4362346521) (lf 79170474934288) (lf 4362346521) (lf 4362346521)) (node (lf 97926681079912863791333380) (lf 864790089333997620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1076488969238724782) (lf 909835982755938374) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3441021) (lf 1044942872669356068) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 810737552788455440) (lf 8560090982201348735014) (lf 1204359)) (node (lf 6778429477) (lf 85767007469592) (lf 6778429477) (lf 6778429477)) (node (lf 1035941177349128326) (lf 7084387493895012302902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315699) (lf 1062970465587028060) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 89620667629596) (lf 8117477220718175928376) (lf 13624369291)) (node (lf 130303739125901) (lf 117653516156952) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 105561170247744) (lf 51132995625029) (lf 51132995625029)) (node (lf 974943) (lf 8117396129536604045320) (lf 974943) (lf 974943))) (node (node (lf 10403094675) (lf 102265521111098) (lf 1062977069904658536) (lf 10403094675)) (node (lf 101717107957927) (lf 85767544700956) (lf 101717107957927) (lf 101717107957927)) (node (lf 2105561) (lf 801715506838388744) (lf 2105561) (lf 2105561)) (node (lf 3211559) (lf 8560054939110678544396) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 79169669234704) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 94566053642284) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908964) (lf 882810541465698342) (lf 1908964) (lf 1908964)) (node (lf 3277139) (lf 8707773011286746021908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 89619862323216) (lf 828755793951522858) (lf 4630618117)) (node (lf 3825524773) (lf 963864884028997656) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233316286277107722) (lf 927841584434233398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880279) (lf 6124985639985762959368) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 107213927350316) (lf 1044943972181000252) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8053981208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068054) (lf 119852807913544) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8658067521) (lf 8707745983091911983112) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980732527781374738436) (lf 10939433032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136309) (lf 981870486714220572) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 860278797688422412) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 7748515293456293724172) (lf 3457327) (lf 3457327))) (node (node (lf 990879889489084564) (lf 702640714760290320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516143) (lf 1135001672419835948) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 1062942977796333610) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162467) (lf 1044926379994693668) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 10939367448) (lf 1062968270724628522) (lf 11208302727)) (node (lf 32438613270539) (lf 98961147199512) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458639373) (lf 102260219150394) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980599027) (lf 909801896485879816) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956875) (lf 1135002774548742190) (lf 7748542345840383574084) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 783712101901647900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 117653516222540) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8707908112678497615880) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 138551552344140) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 783720901215895596) (lf 8120639513) (lf 8120639513)) (node (lf 1908965) (lf 747678908379611156) (lf 1908965) (lf 1908965)) (node (lf 3440961) (lf 8560280119092047478796) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 7084369458605781860368) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 95665028497454) (lf 581699) (lf 581699)) (node (lf 138554371817644) (lf 120952655151164) (lf 138554371817644) (lf 138554371817644)) (node (lf 3252619) (lf 1062950674377408548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 878300893853155356) (lf 909828284765143096) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 102262634922008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695889) (lf 105561169920064) (lf 1695889) (lf 1695889)) (node (lf 14020088513050138345532) (lf 6789167505832317108232) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9731956877) (lf 100066497855542) (lf 1044953874094161990) (lf 9731956877)) (node (lf 33538661834773) (lf 7084387479601361141788) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718556701) (lf 9298122896727891165262) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490073) (lf 118756651335692) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 117658683899990) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 837764093523214380) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 6375833636) (lf 16040911015) (lf 16040911015)) (node (lf 3539273) (lf 8560090972305744085012) (lf 3539273) (lf 3539273))) (node (node (lf 1319069) (lf 79170474967056) (lf 1319069) (lf 1319069)) (node (lf 125357547602052) (lf 864790092555223092) (lf 125357547602052) (lf 125357547602052)) (node (lf 13577380161132323242088) (lf 1044943978019749958) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359103) (lf 1062958370958917668) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 118761349333028) (lf 155653)) (node (lf 303139) (lf 1134986279256686608) (lf 303139) (lf 303139)) (node (lf 43435608825863) (lf 98964100153396) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990771) (lf 1044946177043005514) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 864776894858919964) (lf 1062950674377441336) (lf 1138699)) (node (lf 33538124898317) (lf 963875879145439256) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033483997203) (lf 981890277923455040) (lf 50033483997203) (lf 50033483997203)) (node (lf 17249050845) (lf 8560054936911655288840) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805715085) (lf 107214866546746) (lf 8117513259410799607882) (lf 10805715085)) (node (lf 101716973740181) (lf 837755300651417628) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 8053981268) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 747674507984289804) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 864785691555921964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 115455096930340) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 118757188403220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 107212047974416) (lf 118758396362790) (lf 1597579)) (node (lf 3691307015) (lf 85769423388696) (lf 3691307015) (lf 3691307015)) (node (lf 57729259970569) (lf 864791189114060854) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554707312820) (lf 6272523563778688778248) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 24740957921293) (lf 878307491996762156) (lf 1044953873154637880) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 113255335444504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834326425623) (lf 117653516157000) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105583) (lf 909801896486076424) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 107215269232704) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1134992876326420508) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 882780300131205128) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 7231952416195958210572) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 981863889643962384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 94566053675052) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 118760074952742) (lf 16040960235) (lf 16040960235)) (node (lf 3490135) (lf 1062968269248233492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 94568939094040) (lf 118758664798250) (lf 10000343173)) (node (lf 7046750217) (lf 810743593928343576) (lf 7046750217) (lf 7046750217)) (node (lf 981897982089117834) (lf 1135007169977974838) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1112522164304265398) (lf 7748299118475156291592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6346382602072256233604) (lf 837765199141748782) (lf 120960775323708) (lf 6346382602072256233604)) (node (lf 105564794618000) (lf 6715389547731715719196) (lf 105564794618000) (lf 105564794618000)) (node (lf 67626206978123) (lf 117655261069384) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050817) (lf 8117477194329896861704) (lf 17249050817) (lf 17249050817))) (node (node (lf 85771907383428) (lf 7516782659) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 981870488190664732) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 76972189777932) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 8560181039900245147660) (lf 3359031) (lf 3359031))) (node (node (lf 270351) (lf 774698305845559312) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 837765193840148526) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 1044940128856637490) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260781) (lf 891806189405683748) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355901063) (lf 117658683621400) (lf 972885283597484082) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 837769590141796376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 1135009369000935482) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250171) (lf 6272640657369000624136) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 98964100112436) (lf 8117513256112264724548) (lf 13892706443)) (node (lf 102816485367955) (lf 783712105122873372) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126020867820175514) (lf 981902372551442508) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457297) (lf 972858892767887372) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 12886417590) (lf 810742496027377708) (lf 12886417590) (lf 12886417590)) (node (lf 1892455) (lf 909808494965243924) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 81367887282196) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 864770298124697616) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991)) (node (lf 3506553) (lf 127550328635428) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619861536784) (lf 1044956066809085988) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1134986279257047056) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 927840487338524724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023667) (lf 990907373118521426) (lf 2023667) (lf 2023667))) (node (node (lf 9597722763) (lf 107212853313564) (lf 972885284000137272) (lf 9597722763)) (node (lf 59927477723173) (lf 5100863512) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 927847081992372288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1056887) (lf 8117369107938839773192) (lf 1056887) (lf 1056887))) (node (node (lf 1319057) (lf 102265520816186) (lf 8560280153176907939914) (lf 1319057)) (node (lf 101167217918100) (lf 7600923335263932383260) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 105014501302310) (lf 138553297944732) (lf 138553297944732)) (node (lf 3522847) (lf 8117315066942334484492) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 702640708586242064) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 9298023798844391161900) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584161865) (lf 127550328922148) (lf 7584161865) (lf 7584161865)) (node (lf 3359055) (lf 972885281584218132) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 107212048072720) (lf 8117450189224807006246) (lf 1089541)) (node (lf 127005875364007) (lf 810742494416699416) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 100060658991158) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913301684) (lf 7305541231908302716936) (lf 16913301684) (lf 16913301684))) (node (node (lf 42334217805837) (lf 94568939356204) (lf 8707908139066776682552) (lf 42334217805837)) (node (lf 11745452175) (lf 119852807913496) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 138546787221576) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056383) (lf 1044909887320457224) (lf 2056383) (lf 2056383))) (node (node (lf 15944596496389) (lf 981891934036115520) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 981870486714155036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 118756383383560) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 8560117989505461846028) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 6346382602065745772560) (lf 121506572230797) (lf 121506572230797)) (node (lf 95507501207548606221221916) (lf 94565516869676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040943819) (lf 1044940128051331110) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 801731996492808228) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 100066497314840) (lf 7453367404769078444074) (lf 13221666949)) (node (lf 7046897673) (lf 981880382318559256) (lf 7046897673) (lf 7046897673)) (node (lf 51132458688581) (lf 864793388674187322) (lf 51132458688581) (lf 51132458688581)) (node (lf 1693419988264484920) (lf 8707529810309797806088) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 774704907278172292) (lf 107214061240366) (lf 1062970465587003452) (lf 774704907278172292)) (node (lf 12886327440) (lf 7600833263271384809500) (lf 12886327440) (lf 12886327440)) (node (lf 104576584825608357357895706) (lf 138546787516488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 8117513223126915891208) (lf 3195139) (lf 3195139))) (node (node (lf 98966516703364) (lf 113262784528460) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023605) (lf 1134992876326748188) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315726437) (lf 945832893937762316) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 8560199054298754662412) (lf 3522871) (lf 3522871))) (node (node (lf 778267) (lf 9297933711458680799248) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 95663149350958) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824868412175078228012) (lf 118760075100216) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375473) (lf 1062942977795899428) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40133315338247) (lf 10939727896) (lf 8117477217419641045042) (lf 40133315338247)) (node (lf 102815948431499) (lf 100061195714584) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893198023) (lf 1135009369001230394) (lf 13893198023) (lf 13893198023)) (node (lf 70926889492573) (lf 7231871349203642138632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7600842263877932630150) (lf 107214598111286) (lf 1062968272469459012) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 810733699934355484) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 119854821228620) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277077) (lf 747674506507878412) (lf 3277077) (lf 3277077))) (node (node (lf 10330320810210796666888) (lf 7516880963) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 9297969755648862617644) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449927719) (lf 1044916484390510612) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 990873288056274964) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 864770301345923088) (lf 2214830097) (lf 2214830097)) (node (lf 55531042054213) (lf 837768491838160948) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911055) (lf 1044942878508122180) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 945863679390810148) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 774708755769425936) (lf 765703200144965670) (lf 1335429)) (node (lf 3020201989) (lf 837755296490422296) (lf 3020201989) (lf 3020201989)) (node (lf 127008023044231) (lf 981883682867068980) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577880275) (lf 127557845188703) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 972886383511781432) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 138546787188760) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1089990970954113218) (lf 105561170018368) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1007727) (lf 7305739390291907379208) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 981891933633462330) (lf 8560280157574954451026) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 9298023790048298139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810649) (lf 860278797419986952) (lf 1810649) (lf 1810649)) (node (lf 3260709) (lf 765688906493804556) (lf 3260709) (lf 3260709))) (node (node (lf 33537051025421) (lf 819734300642705424) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 963864884029227052) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638249700) (lf 801731999512805414) (lf 15638249700) (lf 15638249700)) (node (lf 3539279) (lf 8560181044298291658772) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630585349) (lf 981891930814890000) (lf 1044953871946678310) (lf 4630585349)) (node (lf 1035923583015338118) (lf 94563100622872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 927841584031563830) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986896951) (lf 8559919828922833928200) (lf 7986896951) (lf 7986896951))) (node (node (lf 81000834017453136398098442) (lf 94568939421740) (lf 990899676335603772) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 117655797940248) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 113257214492744) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058960071049406) (lf 972885280778911752) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 46732801155093) (lf 1135014321366990912) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 7896134290838605381660) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 1062926485121630220) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 702640711539064848) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 981879284283686956) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 882798991828877354) (lf 15772246187) (lf 15772246187)) (node (lf 3342685) (lf 909818389160312868) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 8560181056392919564330) (lf 4765048839)) (node (lf 1333122668064702472) (lf 819754091852234776) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 51132458688525) (lf 102259682246714) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389615707) (lf 74770817515528) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 963865988708352046) (lf 8117459212916736180292) (lf 3154255887)) (node (lf 32439284424723) (lf 774704905868115996) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139083) (lf 981897974504865868) (lf 138003542139083) (lf 138003542139083)) (node (lf 3318163) (lf 1062968268442927112) (lf 3318163) (lf 3318163))) (node (node (lf 5838675991) (lf 10939662412) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 7600842279266732589100) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 1062926485121916940) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 990910674673303564) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 810727103401459728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 95665028431918) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138554371817700) (lf 108858027065404) (lf 138554371817700) (lf 138554371817700)) (node (lf 3482023) (lf 118759604289572) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 783715955829489692) (lf 8707854092572713254962) (lf 4899086345)) (node (lf 8633913991695816810658) (lf 864793387331960856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893165199) (lf 963875879145504832) (lf 13893165199) (lf 13893165199)) (node (lf 14020102025499227553852) (lf 8117315064743311228936) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1224996691971784716) (lf 981891933365026870) (lf 8117477228414757322822) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 819740898920677404) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 963883575726997582) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 882782497342259212) (lf 3408153) (lf 3408153))) (node (node (lf 10330428900450345582600) (lf 981902377450422358) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 819749697698054188) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 105015708942372) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 972868788909555732) (lf 3260743) (lf 3260743))) (node (node (lf 4362346513) (lf 79172353982480) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115941660810297348) (lf 864790089602433076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856946281) (lf 945864779774967878) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473789) (lf 1062957271447273508) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 7231952430489609371686) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 927827290380009496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 837769591349788726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 107212853674012) (lf 8707773031077955321912) (lf 13624500363)) (node (lf 15906218125) (lf 119852807847960) (lf 15906218125) (lf 15906218125)) (node (lf 51132995624981) (lf 1135012667536048192) (lf 51132995624981) (lf 51132995624981)) (node (lf 909407) (lf 8560117987306438590472) (lf 909407) (lf 909407))) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 8707908158857985982556) (lf 12013707411)) (node (lf 101717107957911) (lf 963856087936204828) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777825) (lf 860288693024784392) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 8707628891700623392780) (lf 3424553) (lf 3424553))) (node (node (lf 51131384569877) (lf 79169937670160) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 1135001672419442732) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 882796792805621798) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 8117513229723985657876) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 107212048367632) (lf 972878685990748202) (lf 2483200005)) (node (lf 2617548809) (lf 981879282806915096) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 963870381587464246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293049483) (lf 94566053601324) (lf 990902974870536252) (lf 95118293049483)) (node (lf 12953444525) (lf 138546787516440) (lf 12953444525) (lf 12953444525)) (node (lf 1108004270018969750) (lf 7516880968) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8658034801) (lf 972886380290555912) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980840614172431630340) (lf 13086916680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543159) (lf 85769423847452) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 747674510333100044) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 972885281047347212) (lf 3506479) (lf 3506479))) (node (node (lf 990879889489084556) (lf 9297861653864642740240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581247) (lf 6715425586424339398702) (lf 1581247) (lf 1581247)) (node (lf 62129722662989) (lf 882803389875388466) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309923) (lf 1062940778772611108) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355786375) (lf 13086851096) (lf 8707854088174666743850) (lf 13355786375)) (node (lf 58827831877675) (lf 927840484519739416) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 102262098198586) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980599019) (lf 118756382900232) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956871) (lf 837768497676632116) (lf 972888583340376132) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 783712102170083356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855771) (lf 119852807913548) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326221) (lf 666609713080860684) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 113262784577614) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 6715425585324827770924) (lf 106115288719541) (lf 106115288719541)) (node (lf 15638241477) (lf 801722103908155412) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 8707854071681992327180) (lf 3473729) (lf 3473729))) (node (node (lf 1564833) (lf 819734302119346192) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 95665565368366) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 127550328660028) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375481) (lf 107756703416356) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 819744752848519196) (lf 945857082320977976) (lf 79174032212100)) (node (lf 1417261) (lf 1135009369000722456) (lf 1417261) (lf 1417261)) (node (lf 1687696) (lf 1135012667535720512) (lf 1687696) (lf 1687696)) (node (lf 14020102025498287898684) (lf 765686707470549000) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1187983) (lf 107214598504502) (lf 8560280150977884684358) (lf 1187983)) (node (lf 29140480991253) (lf 837755297430192156) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718491165) (lf 981902372551442516) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391773) (lf 1044912086343516172) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 119857707090010) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 837764093791649836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 828743699323617300) (lf 3162443) (lf 3162443))) (node (node (lf 12953329809) (lf 963849490866470928) (lf 12953329809) (lf 12953329809)) (node (lf 125357547602052) (lf 9298023803242437673012) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657386792662171752) (lf 1044943972181205062) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3383707) (lf 118760812396580) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 95668450910254) (lf 990907372917112868) (lf 90119)) (node (lf 319523) (lf 79172354080784) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 1135006070465953844) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896947) (lf 1044946171204460618) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885787659) (lf 878307490923020316) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 59927477723179) (lf 105560632983576) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 105560633081920) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484317) (lf 8707628889501600137224) (lf 16980484317) (lf 16980484317))) (node (node (lf 1187981) (lf 102265520750650) (lf 990910678834053194) (lf 1187981)) (node (lf 12416622771) (lf 9297996768450533867548) (lf 12416622771) (lf 12416622771)) (node (lf 14832853149) (lf 138546787516500) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 7231871351402665394188) (lf 3440927) (lf 3440927))) (node (node (lf 12550627475) (lf 10939727984) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 864785692092792876) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584161895) (lf 14496292900) (lf 7584161895) (lf 7584161895)) (node (lf 3391821) (lf 1044916484390223892) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 89619861962768) (lf 1044926379994873894) (lf 1335443)) (node (lf 6912663591) (lf 85769960259608) (lf 6912663591) (lf 6912663591)) (node (lf 1477237857281687560) (lf 864791189650931766) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16913416372) (lf 6789032397843495747592) (lf 16913416372) (lf 16913416372))) (node (node (lf 42333143965709) (lf 94568939323436) (lf 1062968271664152632) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 963883575726948376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 119852807848008) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105535) (lf 945830694041911304) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 927848738507571264) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 927827290380402716) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 891787499385962504) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 7453313345080875483148) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280076) (lf 79172353589264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 927836086876094508) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 118758396649510) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 8560280123490093989908) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 107213926793240) (lf 1044928579018129450) (lf 13221568645)) (node (lf 3825508361) (lf 95662612267032) (lf 3825508361) (lf 3825508361)) (node (lf 1053955576127045770) (lf 864793387868880954) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1693423836756623464) (lf 972858892499451912) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 702640716170477700) (lf 878304193596047406) (lf 127557845188668) (lf 702640716170477700)) (node (lf 12886327468) (lf 7084324429206577840156) (lf 12886327468) (lf 12886327468)) (node (lf 51133398212635) (lf 119854284357704) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105537) (lf 8560199052099731406856) (lf 2105537) (lf 2105537))) (node (node (lf 98966516703378) (lf 13087146056) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 981870488727535644) (lf 66524279136281) (lf 66524279136281)) (node (lf 1597603) (lf 882782499154460684) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 8707754992490189996044) (lf 3424567) (lf 3424567))) (node (node (lf 778273) (lf 774698306382430224) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 864786791067549742) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623630630956) (lf 105015708975160) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309933) (lf 118758664650788) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 119857706909720) (lf 8117450195821876772914) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 864791188308672536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 981886981401952314) (lf 1695823) (lf 1695823)) (node (lf 16846119099) (lf 6567788562548890320904) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 837769597188259894) (lf 8560235113882099269700) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 6715425576528734748700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126020317460381850) (lf 117655261069388) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490065) (lf 8117234002149041668108) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 119859854393428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12886417588) (lf 810742496564248620) (lf 12886417588) (lf 12886417588)) (node (lf 7449944167) (lf 945837291984273428) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 882786895388770324) (lf 3227973) (lf 3227973))) (node (node (lf 1564823) (lf 864770298393133072) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 819754093328646196) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 909834883244310596) (lf 7449731119) (lf 7449731119)) (node (lf 3539321) (lf 129749620326436) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 107212047581200) (lf 1062970465587003428) (lf 1106053)) (node (lf 1400995) (lf 774704900767711256) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 98963563380788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056435) (lf 1044950569250971730) (lf 2056435) (lf 2056435))) (node (node (lf 10403029131) (lf 927848736091652124) (lf 8117450199120411656248) (lf 10403029131)) (node (lf 59926403915789) (lf 5637734424) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 7896134310629814681664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1056879) (lf 8560090965708674318344) (lf 1056879) (lf 1056879))) (node (node (lf 1204243) (lf 107214866645050) (lf 8707854105766852788298) (lf 1204243)) (node (lf 1499191) (lf 864776895999770652) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 630578720997998600) (lf 778331) (lf 778331)) (node (lf 3178789) (lf 8560036924712169029644) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 774698303697911824) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 94563100852268) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121032777) (lf 129749620613156) (lf 8121032777) (lf 8121032777)) (node (lf 3408207) (lf 8117450179329202356244) (lf 3408207) (lf 3408207)))) (node (node (node (lf 872488965) (lf 963859940119330832) (lf 8560172046994641551398) (lf 872488965)) (node (lf 127005338427527) (lf 819749693805658136) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435877294091) (lf 100063074910262) (lf 43435877294091) (lf 43435877294091)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 107213927055404) (lf 891820483057057852) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 7516880920) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 113255335444552) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023663) (lf 1062924286098374664) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 105564055928896) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 85769423781916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 990866691188293640) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 8707691942095406694412) (lf 3440941) (lf 3440941))) (node (node (lf 88521223348365) (lf 6641530507245635469328) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714830349899919687724) (lf 94566053740588) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040943787) (lf 1044926379995160614) (lf 16040943787) (lf 16040943787)) (node (lf 3178845) (lf 828753594659684388) (lf 3178845) (lf 3178845)))) (node (node (node (lf 882786900221427845) (lf 107214597963800) (lf 8117450191423830261802) (lf 882786900221427845)) (node (lf 1333096278577676296) (lf 95665028186136) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 59928551710789) (lf 864793390553235514) (lf 59928551710789) (lf 59928551710789)) (node (lf 13872528070710259417144) (lf 747672307484622856) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 774704907479523460) (lf 107214061273134) (lf 1062977062656868412) (lf 774704907479523460)) (node (lf 12886311056) (lf 774704903452196892) (lf 12886311056) (lf 12886311056)) (node (lf 121510733439179) (lf 138546787582024) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 8560235080896750436360) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 13086916684) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1134992876326813724) (lf 3825639449) (lf 3825639449)) (node (lf 7047258181) (lf 118756651819020) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 8707773006888699510796) (lf 3359035) (lf 3359035))) (node (node (lf 188431) (lf 783705505637187600) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 95665028399150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623227781164) (lf 118759604609080) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3408241) (lf 1044932977064558628) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1677795333) (lf 13087211544) (lf 972892980178993202) (lf 1677795333)) (node (lf 129205167038635) (lf 100063074762776) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 105558217130048) (lf 16040714443) (lf 16040714443)) (node (lf 70926889492541) (lf 7453232278088559411208) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1187857) (lf 107214598144054) (lf 8560280149878373056580) (lf 1187857)) (node (lf 8929061901273685835922) (lf 810733702350274588) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1135026961187029068) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293461) (lf 765688905285795852) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345598996) (lf 13087146068) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064422427) (lf 7084369473998944649260) (lf 33539064422427) (lf 33539064422427)) (node (lf 6912794663) (lf 1062930883168428052) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 1044916484390027284) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 9298023783451228373008) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 837768494790950964) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911023) (lf 1044942872669577284) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 118760409694244) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 878296495001272336) (lf 8560054953404329705510) (lf 1597573)) (node (lf 6778363941) (lf 864776894657298456) (lf 6778363941) (lf 6778363941)) (node (lf 1035945575865442498) (lf 98964100481076) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880243) (lf 129756868477023) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 89620667564060) (lf 8560181064089500958776) (lf 13624270987)) (node (lf 11611234445) (lf 113254932774936) (lf 11611234445) (lf 11611234445)) (node (lf 1089988771729391762) (lf 1135012667535818816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007711) (lf 7748461248061741924360) (lf 1007711) (lf 1007711))) (node (node (lf 5570453523) (lf 102265521045562) (lf 8707854110164899299410) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 85767007830044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2105565) (lf 747672311309844488) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 7231889365801174908940) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477261) (lf 837748699420622864) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 981879282807144492) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638249700) (lf 860288695038050342) (lf 15638249700) (lf 15638249700)) (node (lf 3162451) (lf 972888580119150612) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409392645) (lf 89619862257680) (lf 8560280133385698639910) (lf 1409392645)) (node (lf 1035927981061849222) (lf 927836086473162776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 100063074943030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 8707493781512778776584) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136196747268) (lf 981879287706239020) (lf 1044942872669356092) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 119854284357656) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108004270019068102) (lf 113257751363656) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8658067577) (lf 8117450172732132589576) (lf 8658067577) (lf 8658067577))) (node (node (lf 46732801187861) (lf 13086851144) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 927827292662120476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 666609717040283660) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 7305793435686459179020) (lf 3408175) (lf 3408175))) (node (node (lf 720662262378037388) (lf 702640711807500304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 94566053969964) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 118758665084970) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 118758396182564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 107215269134360) (lf 8707755008982864412714) (lf 9597689991)) (node (lf 1400875) (lf 864790088797028376) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 102262098165818) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389615675) (lf 882780298319003656) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 95668451278894) (lf 8560181070686570725444) (lf 5301739535)) (node (lf 63225878470707) (lf 6641611578635998052380) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733373595) (lf 113257214492748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 8560280116893024223240) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 13087146060) (lf 3691175955) (lf 3691175955)) (node (lf 8120705081) (lf 783720898799976492) (lf 8120705081) (lf 8120705081)) (node (lf 6778560549) (lf 81370236092436) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 1044953870201847820) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 810727105280507920) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 95665565302830) (lf 1597507) (lf 1597507)) (node (lf 1135037413930598572) (lf 111057050353724) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506545) (lf 990893079265738788) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4899151881) (lf 878297595318222876) (lf 8707908135768241799218) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 102259682131992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532717255) (lf 981890277923422272) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025499227422780) (lf 8560036922513145774088) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1224996691971784712) (lf 100066497790006) (lf 972892981521170502) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 819740899189112860) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718556749) (lf 981897974504915022) (lf 68725718556749) (lf 68725718556749)) (node (lf 3424537) (lf 891789696731217932) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 117658683834454) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 819749698234925100) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 101161445556260) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 8560036929110215540756) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 79172890853392) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 864790090139303988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70926084186217) (lf 118760544133190) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506557) (lf 118760543928356) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 972878685722312742) (lf 1597575)) (node (lf 1368103) (lf 85767544340504) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 837769591886659638) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980533429) (lf 5460866824533992112136) (lf 16980533429) (lf 16980533429))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 972892980581646392) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 7516815384) (lf 129753983303820) (lf 129753983303820)) (node (lf 46734814781461) (lf 1135012667536113728) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138689183988937637950) (lf 8707691939896383438856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 105564055601216) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 981870486714122268) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248755873) (lf 828737104602660872) (lf 17248755873) (lf 17248755873)) (node (lf 3457321) (lf 7231925394598193938444) (lf 3457321) (lf 3457321))) (node (node (lf 51131384569869) (lf 927820693310210064) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 927836086473424940) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 891817740720455718) (lf 7315742795) (lf 7315742795)) (node (lf 3490133) (lf 8560235087493820203028) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1135014318145765392) (lf 8560118005998136262698) (lf 4630683653)) (node (lf 7046750245) (lf 94565516541976) (lf 7046750245) (lf 7046750245)) (node (lf 129207314800843) (lf 100063075008566) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 1135014320024813612) (lf 1044946171204288572) (lf 86321394720901)) (node (lf 11745468561) (lf 138546787581976) (lf 11745468561) (lf 11745468561)) (node (lf 1108003719927611542) (lf 8053751880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034753) (lf 8560181037701221892104) (lf 8658034753) (lf 8658034753))) (node (node (lf 83418980840616371454885892) (lf 117660831105096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 85769960718364) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 765688908842614796) (lf 1925315) (lf 1925315)) (node (lf 3522863) (lf 8117450174931155845132) (lf 3522863) (lf 3522863))) (node (node (lf 990878240020267148) (lf 6862963493724590800912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564859) (lf 810743598491795502) (lf 1564859) (lf 1564859)) (node (lf 68727060930637) (lf 891810589130145842) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342691) (lf 828755793682972708) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 113260637044760) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 32438747488267) (lf 98961684070424) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468941) (lf 102262635069498) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980599003) (lf 990866690986508296) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745239183) (lf 107214463893556) (lf 8117477227315245695044) (lf 11745239183)) (node (lf 102816619602099) (lf 7600842270470639566876) (lf 102816619602099) (lf 102816619602099)) (node (lf 1126020867820241098) (lf 7516880972) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375377) (lf 6789068428839538032652) (lf 3375377) (lf 3375377))) (node (node (lf 14429642899) (lf 113262784806990) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897460) (lf 6862999537914772619308) (lf 105565532897460) (lf 105565532897460)) (node (lf 1941733) (lf 81370236289044) (lf 1941733) (lf 1941733)) (node (lf 3506497) (lf 8707908114877520871436) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 819734305072136208) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 95665565597742) (lf 680003) (lf 680003)) (node (lf 138554371768492) (lf 127556167467068) (lf 138554371768492) (lf 138554371768492)) (node (lf 3424633) (lf 108856349261860) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9195012228) (lf 878301993364799516) (lf 118759604322360) (lf 9195012228)) (node (lf 33538124898341) (lf 105557948629016) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 927847081589702720) (lf 1728595) (lf 1728595)) (node (lf 16980599021) (lf 7231889363602151653384) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731940489) (lf 1135014320695902262) (lf 8707854103567829532742) (lf 9731940489)) (node (lf 33538930286629) (lf 837755297698627612) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839492372788973043788) (lf 117655261069396) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3473693) (lf 1062926485121433612) (lf 3473693) (lf 3473693))) (node (node (lf 10537361555) (lf 119859854573658) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078634) (lf 837764096207568940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 972878684514353172) (lf 3195211) (lf 3195211))) (node (node (lf 1319057) (lf 981863889644388368) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 98961147363380) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723052) (lf 1062958370959122502) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408255) (lf 990902974870536228) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p26546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125e094849693ef2a4c03889f6a36b0f942da8548a36714e400f823687030efc1c047298b42021c29482650f7e1d543944c2b86aa0d0c61551b194e20cf454451af823e12628d6c017003e01e28d5c045028a46a600d8078a34f062c1c151a58afe15ec35a42db84160b6a8d1c49f1d69401e1f3811f092d3db633083809ed3401c7b4849b1ed9401e250849f200d46866448b310712317a1eac6c507a9467e1f3849680ff011403f5141841a15dc1194735a2821cd28cec0d505510e0e1df8382a3370efc3308382a1f7060c0de50d38bde17ac2a443f187b20fc27a5c9f1162e02945c74f439e8643ac21190d29e87109421090fa94ab29547a18f3f089e3d727a1ca551e9611347a15199884a153c1fa4f4b88a629567a78f4b08b23ce219bc33714aa46645f2835917d1466619f834717f5295619b8a6314aa0d0452b519788aa11448785195807646428c9c2090116099a8c8c55307ed1dae3db876a8ddf1edc37746f18eaa1bc28c7c45908b638da334c5350a6e19a21e6c5810799463635686ab0d5208b419981e50575462e1de86c704020f528c4c6c50d11461e2f283bb01aa0a9a8c2c6b90caa16fc2788679230717fc3f787f10f9d460635d83caa243030405e912100be00aa8bfc5550b42082404387c304ca44e4387517d811609923a0c7e90e81407680e824704823eca80ed01d047a3f4a18bc3b9062d45ee01a83f2846b083403382b3046945e60c28181088945de2ef802b02fe07a28bac7fd0e691bf63f886fca12b18cc84a5173a2821e32067c65d0cb61522065c0cb0022033a8b8c20d046945ae0498446879b08341e65169877a0f528b2c55b0b25458e0e580f4a2c3197c2848688a2bf05ec26650a78bca1802851c5e504420aa284fc093089142662d485d8a12b0ee411085e50552073c18c43fb809a0fea0e0c60d0c5106fe0df81d7038104260849168a11b0404063507f820e032281ec6cb0e253dfe3d087fd0de53ca689e87649b9b14c4295841a8f87081401c828f04391e6e2cf85c88edf010c3b7477d835206bc0f4476f8202032236ac7670d971f6c3e141098a6214b42af8563214e3f5484683d90efa1e6c084870f0daa1b2c2cf85a10ede426481e844722e208fc7948e9900b6407a084c77d1faa158c8468041040a152c299852b1b9a425410e823f0496407c74c805b046a0ac40848f7f060641fa391d1650e4504262998531008a042284acfd50abe427c853479b9faa158c84683d90abe429c2a585310a56107c21290951d32017420d846708da4264227879b1e5240f284fc28d20fd3ca6299852b047e458a3cdc59f01160a0c8b5477d9faa158c846804107b2157c853854b0efa1e6c8b083f28f373f542af90a722be021400c82050a6614ac3b286cb0e4608fc80f823505560a843cd903c8efb113c22e909901263ca236ac7170daa1dac38786cb0ede3f542b1908d00820f642ad90a50a9614c4296877d1efe427c1f9844f08b2117484c90a31e5206d402480c702023a64223917188ce11b484a856b00a6102a84fc563211a156c85285330a6214ac6e6841f084a425474c805d0836011423a81098056451c084807a8efb1c5c36a876b0e1e1b2c3be8fd50ac6423402083d90ab642942a585310a56427c84c844f07e6107c21290951d32017420d846708720224794916f8086456284fc563211a14c4296916f213e11228b7cfd50ac6423402083d90ab642942a585310a560fd420f8425212a3a64236805d0835427e24f84a12146133c84f516d8c8605941975161a2da458484c516d87b2152c2958085004a00642af855b214e42947ea859f083e457c84a841b08ce45ae21c877d0d961f042c685c8a2c3458484a841f22d3156c85251618a56009400c9160a2cf1df48b2c7e90ec9458e80f82ab04694586236841aa2bf0a0c147903d01223ca28aec019002201f28adc01900224566080807aa2af190c0b284ba8ddb1c543e586ec8daf1df43f486d6a2ab0554318915382e64546327914d8df61ee43f2414d8772054c31983190c9e1d143fe87dc828f197c2714083829a004c0a340818106003c04045cf87ca45322e5c5cf0a4a172a8a7c59f08a617328a6c5b5013a111a8a5c5490be6183c35a514981220aac13b5147823604640f451458be211e27e4c2871f9144860d481af017a07a408c820d018e00ac0d481af224144c610883092261450e34f86010ff645063fe87cca27f1fa43be513d8d961dba89dc11d02911e263ea8788a2731fa43914fdd850e3f7289bc2f1029544d6367877e8f37168413246d18da21e6a899c11f02891dc601081448d9f1b3c3b847eb8b9a1df43f487c08e871ae4300471b8fd61c6a392c55d0dcb0f841fd43fd87c2158c1fe462d8e861f6c39246278faa1b922efc15f02c600aa2edc5df0a5a176a0aec16102ba00aa1e6c067046d0cee1da83cc867318b42978626866f0cdc19c83530676299a19cc33718560ce45444337869a0cdc1a58a70a263047430982eaa25f07640ef81bca25b44b48478451213544b622a845b211144ae0c08185089106c60d8909d08ba42220d8c45708a2424a0d5c1ab036207a2894c1db03c206f2893c41f084a3af2892c48112a1448e02f912180c607a288fc04902953b7688f9121005e00cc76e5121a23e38e401c8e1ea23f00c401b803d1c41) (q (ReplayFast.packedGroup 6 0x3d437387d70bfa16346024111a292306460b89d915e2302c05381ed177e035407a86df0dc245d437e918704ae04445fd922117de466c0bb81a3182204c45314111977e305c4ec8af11816452460c82c923160cd40f680a701aa03d436f9175230e095c2f287e10dce1f5c37086fd0dc61c7431388e511c609f41118a6300e230142c690a70bfa095434885bd02222fbc8cd81772396068a088c3bb02f2097c0d18709022204b4364870f0439452660b89d915e2302c05381ed0d7216fc9118bbf244e0af45fd83a3229247aa913cc0b182e16fc33589d915e2029c5b580cb0bb648961d58f34a44703542f28c2aa44305e41c481a6a3d70e8c8f5521f8b5609d290ec33b0cf21f2c3ac521b8f4612a28e9c47b180a474c6065219a42603e290bc07301ed485602583fca42705cc908c6f70dc5483e38c876ca41b45d436f520b8cb210b42665209a33205ca903c15d0661481606c846aa407299c07a44e78cce139a900c13102dd47fe06b846b084618028fec049018d47ee19d91d701e947e62f291f8a29347e43ac8695229147e68ed91d10bfd477e2df86b909fa05ec32a842d0cf2477c26651f78cf21fe638187f88dff069c37f80f4a3eb01d460251f3839603c28f8c25523df0d5453151ed8aee45c22b0c56107f147ae35d833aa3d3061427251e78bc611a28f2c5810839478e0bd84f523c3195426651df8eaa1fda347c18f0cce1392301c131034917f6301868f0bf947761f58c10a3b707bc8ecc6c10675475e373875ea3ab1f4c30051d38bc6100423551d18ec21f628e7c4f91821471e05685c30529467637e86f4a3331bec3af519781f2029c605519588f6305c60691918b1a46062f18600a2ff299c07b517d821602028bdc5e70551458e07b8a670c011bfe31386fea2bf1b443b451498f9619e2890c013233d1c2e02b805903d10036006870aa12b458c0d34c2b81ea17fc533c6e90fb1122632a8488900b035c07b48038252187417648018092448215cc3c305711ca610487288fff0d1484a414d868e05323fec3bf238d132e28784ca8fe3115c8cb47ef88ba46523f4c03523311f861dd919c8fb7299c61547d5876a46023dcc3d923211ede147917e8f570f648bd47638b4645f2244c50f22bd0b6610791488417082c16c43cf876a0f3a153c3bb054d099e104826684d3082413442658412099221ec3dd0879101e1ed8406881b0f6c206431987720c62114c20704510aa61dd82a885470eec151443987ba10e218ac3b906290c4e1dc8312854b0eec15242638412098a10ec20504390b7610582dc87970ed41e543c9876a0f221e3c3b5078d0fce1ec83f287ef0f641fb440987b61022205c3db0815103e1ed840e87bf0f7c244448f87be123a245c3df0915133628784cc88d3144c23447078ec61c1a3b0c7630ec11d363b1874c8e7f1d8c39f47338ec61cca390c7630e411ba63b186e883ab1ee40ea479f8f721e7a380c7b90e011e2e3dc878a8f271ee43c947558f721eaa373c7b90dcd1bee3dc86fa8e331d5438c46dd8eaa1b72006c7b700191b6e3db86da8fa71f543e9473b8faa1cea38fc7d50e3d1e8e3f087a28ef31f843bc47cb8fe21fba3d3c7f10f4d1e1e3f887868e5b1fc439647bb8ffa1eea369c7fd0da51e863fe87a08f1b1ff43c6474f8ffa1d3a3a2c7fd0e891ece3e587b28ea71f2c3a947b18fb61ec23c0c7db0f011b663ed86d88a531fa429446c98fd21b223cbc7e90f2d1a7e402869e8ff71ffc34f47bf90061a7a3dec8010d3d1eee3fd869e8a531eec294470d8f7e14a2385c7bd0a51075638581d48e131c240ea47078e1a0752382c70703a91b4e38281d4801b1b4c00646cd8d9a0032364c6c900190dc61db837086e70edc1b944a78a22129a254c511095111ae289846a886f0f7421b443b87ba10ea21ac3dd086912361ef848c9eeb0efc7ba43d5877a0f528dac20f23693db61df8f6ca35f0f9c8d751938b46464a8bcc3e522f1427e1f2909e8f8715543e14dcd80ba37328b5c3e522d50fee1f083faa367012c37242bb87860aea139c20f04e509de107827684eb083c13a43f987c20fe2225c3e5089511161f2844488870f94221432d87820cb2198c3c106610cce1e08332892b0f9c24a437f877e0dfa1bec3bf06f908de1068236846708341194239841a08e213cc20f04f10b9e10882e685d708441754231841a08c220ec3e308390cae1e0832a865f0f0419742ef84220bba174c21105d10bb610882ec84f7083c13d441b87c6106a20bc3e3082d10661f18418888f0f94223444987ca112224cc3e7093144ae1f2912a8a8f151c8d9516d878245b2392c04b0e49473602683fca39704c460846f78fc21bda11ac5810469472601f83f48e3b1f8438e47a58f721e923a3c7e10e8d471e135837ca38b060c0db51c3831a051a15cc6b5057207a28e0c2110cc2196c17740e381ce038c01543f587b20fd28dfc539003e45c224bc3e7092d40960f7838902f206927f6c5590b2d1c0e3b18702899705f432c848109953dd6330837e9ed33da47f68f67093a3fc2785cf75204a066478551bd9d5238c40cc8e468fbf1f843ef4a6786b60d141ab8a66a3773ab471a81991c9546c68d891bb033a067c70f51bb9c92066471951b98aee164a8d8ce3f1c52066c75544978c3a125a615cc2b236146de0c080bd036d) (ReplayFast.packedGroup 6 0x368c94e8d92a55715741fc529d877e0f0494bc1290c3a0bba949c5a90ba9002e6ac8ae700160c246c9459d8b4216746c84da18db202ca005cd99075e4a7400543af9ae209f4146827f252d002e6b88d150066366457382f125264a6414b829d1b2236c41b585550b420874387871522721d043a9919304ce0eb41d78da10016064c335867105ba36a43058da3099e1432949cd151a764a4c1df83bd1a2a29d403b8c46a52735c40198d9906d6364495480ef252636c414c9294a52735c457382f10aaa1f0c2ce87170e261b6c365929301720e5c2e6529388ba366c2ae9292a5530f0c1de82cc9853326c1a38c28a54f0a94952c73f0d3d4a8e319926d0d7a1d3294cc3bf077a2de494c8be3877e0f0c5f152a197160cfc5bb52979b62364494ac3bf0786487a949c45d07f6366a948c087016d16761df83c30b3a167c13d809d1b411b6636c871297cf0f041de836097c702441394bbd884615ac029840c96bb12ac8034ae7877e0f0457392911b252b9e6b883c1077a4a5c6b883c1077a2d74573855b1b5a092494a4b5d87820f0c9498bbd077e2f8c6b88b5d04b2364413a82730b5602445f2cdb1051e34ea573d2931b320f041de8be5077e2f8c0ee81e306d60e246c88ae705320a5c0db8db11a760fec5f3845d1b354a661b58d90a5270f041de835f25260ef494c8d96a53f345494ec3c3077a042c166529b8c2246ba94cc33d0686295a94bc2f525294a4e9498d931ae20be46cc529586be365a949c3bf07824a4630982e8a51f0f041e1805b04614a362f285fea5170edc32b87baa3f707d48fd44938a6e106c24984be8c2f186c30b52898cae19e2943c6310c8d4a162d585d4a39f03648e7528388ba3e32940c0731d6949fe0e584cc89c7063c33384e281bb036c06e802aa4fb475c1e7527b8cae0dc293cc1fb0a4149de31c815b063149d60aa8631094d47661cb91d8a4e7178c2ff52718c660d1c324526f8d2a17e2936c34702a618cc18c526b833a067c77251818b164602934c165097d499e318864aa4cb29543f890df08ba443a091c127024607a2931d10b1eb211448764bbb8b8616fc5dd5261948616fc51f525f8b862af292ec6bb0caa13c490e525b877e060c0f4525983060e0a92bc0730cc549562d58276a4a7060c7b652518c2618a291cc50b03f643ea4ecc1ed0d72029c4ec459b8f7648e22ccc5990a56166a84ac1ed0dce1c0484a524f84d60e0a926d24101e9492e2af8624a49301cc0b9521983e24862923c6550cf14916354863d0c86401c2715243808a01ea91fc16509791d363a6869ea4770f9c1f284e0a46f060c0dd5229a3a605ca90dc6b903da17040528c2aa3ef486c3c851f18e0e1e528eec7f9034d47660bc865723ee069a8e9c6f70e0946763fc8676a32b1b743b646ad8d5a1a228bbd209079d3066332826f0705305e022870b005530560228c138e1601e2023c04707f9304637b875b079d30368ce81a29817061428381bc980b14b429e862897f7156c3144bef8fa617f25f4c13103452efe0f8807101ed2dae19d81a715e31c043af4a63a41e0fd24ecc5bf244504465318111020e305c4ec8bfb0d8211ec60685e3181607fc5df8b6b0b8617fc3ec876123b20e7c1d0838724522bc25dfcc1713b22fec360811108f630342f18c05057e2efc06c858d232a1f443e687d90e3a45d43b082a9079e090411d91f094c727645fd81f314c527660888c0b08f6303460281ff182e0ef416080fd05862efc5b583bb01b216342e185fd0fae1f343c9917523a647bc85191cb182630545f4825902ca2fbc0c781e8817f02fc8bb48e58bca428c39a85fe91c705fc0c0802a8cc7054c0b9411193b248dc6058c1713b204443608bfb11c603545df82bd0cc5238e60b8c0b13b230142c6807501ee1b8c3bc91dd085104466058c1713b20444331cb6b0152170c0968c04864b1844803412d8b1a01d42fe8a6701f104466058c17022207ec4ec923b177e0af45fd812d064a034406b8c0d0be230142c680750cc6306436188e3014202f414e80f922c21a24371865d0ef2112421383ff08f1238e0fd8c0b037a061460a8c1113b2301403a8bfb14c60d9c04083551d35198e2df85fd0fae1f64373876101f2476405088e2864b48ec5df82bd17f62764602807511ca03da096d23b177e0af45fd83c31816305c08881fb09d2141c2858c15183216fc32a921d07162fbc0c187fd04d60e0c3558663025a03440f482bb02420c94175412d8222142c60c923b177e0af45fd8507182a19542748c0b182e16fc90e838b17de060c13583830cc61aac3fe83c303f6276409680a1036e0474175923f181a03ac0f48325057548fe2f1842d247d30462758c10a483189c384523f8bfe45cc234523d8f4e1e3a91dcc170bca276406a9235180948e63e685fea46f07c453152358b1a01d48b152338306466a918c285219d48be35186a90d111f2636e87c8a45b197413d829ea4571b0c3308688a4532fbc60c850b21f5489e08f8148a3eb18ec35a51ef885a473e2f384688c2f185c35a51cb8bce0a9a8cbc03b016d4526332838291c743ec1c58bee8447197c282868882232bc460591cf182e2764578811104462fec36081ed11c62396313875d23de0f3a471c1ed23ea465a111c9d915e2302c15e8b6b0b8630140f6858d00ea17f45339196825b))) (q (q (ReplayFast.packedGroup 6 0x4b9e14d80c8a5cb0c1c175405b80b645ba971c11d00920522261c49b089a130a970c285033e02da96fc76d0dba307a96ec0452352052296dc4250f554b662d58278a32b46541f951f1a3e211a296bd1d302d94b5608e82eca5a7154401c821ca5a3184c08e830905d942362ab908c8f7b1f7c3de52cf80aa15bc20552cd86b64552965c45107ed4b261fb920f21194b1e30982eca58b116c1fb51cb81b2472a961d1d5079d4b0636083c8a3ab47543ae407f80b601fa95ec5a908854aee02e8418a5731b0c28592788707199c0c78382a56f0e8c1cb8a74a43b1aec32a921ca56b167c6bcc5531af1479603391e4a33f048c8cf52b385023a1a957c56307f14ab632f84de8987130c66e52a98b561762953c5a9088d4a7e13b929d8a6a45c294cc5b508914a560448457016510e6044859f08714a3e76a85151db115ae2b5842300a6102a934c47b083510e622b8438a4a314547ad515988ba0fca8a7c64324d1450600c8446a11b010410e47eb8112167c22b87eb087140f601c80331c553816136818b06f9377e08b82f905ba377c10e471b86124942388c71b0e2137ee30884cf235d37b601080c885b70b6c6efc7410e1d089e1038225044e00325b5c1ef16d5371e08380ca891b045c305848c9b8b113c2cf85cc9b730e2c5b04db18ec21f9a6d6c1f3079d36a635f864b0fce1d841e74da58d7e0f3a6d1c3a31701367e22c87b89b3714b429e8622983b2bdc612838918393666080843a9b2f0a740644c4d872e3132375c6c90dd5364e2d085c89b2300640644d8b8a6e14bc2cb443b808610ea6bec0130042031a6bcc3f70daa17226bac3c3077a0b1a615c5bf1855077602181dc9a3b004c0108107018d319608392a896df40f42e4466f80b6490a179c611233d002e005859d05e5171e1a3835916dd0bce33782f30b8e15442a78d7c8b8f37b42ab8d8a85e719bc00582f318ca347494785c69a631d1c38245c78b8e37ec6f68d310842014c02083c107860ef411882331a1a006429a85651b8a0b1c1df83c304f636e413e821d1bbe1c3c1b59139227a464c2058e0508ce111a6b9c5350ba934760058c6507820ef4124824b251e0d9468e4d718abe188c29e85d49ab305549338d19a29a05ba620c33d188134562af86870c4531961e083bd0fb60d946ba4be78a7a1892179cd1505e231946b982f317ce35d2179c2f31af134561788d1505f20bd468c4d3b801e006c0a44d1997ce371a68acc651b8a092c9478d189a1b0efc1e083c30462006c1778537046531961df83c107860ba41738537003608e260fc08701652f9608382cc978b16d404e827a8cdf002c1e083c30cde14ac1194ae78b4610e256cc535088d19be337800a8d9b1b3c3664885932a0d044cc46ef81de11f2337c3c107861b9400782308b8f0f041e1858100ce08e22cec3c1078645022b4c5a9213d0db62aa821d207a453a005c00b1ab20db48e68d9a887701ec1d7c019018d0db69598da906da116422d8db11a760f0c1de829d020e0b2a1b6cd710082155c9598da90016356457382f106da126c6d28da30c2236645ae83af1b3e087438b876b07e6108494f436d9ae201042ab8ae705e20fdc3b6871906d90ece57881a4875b15ac20342c5899e427a005c00b255a35c401e8ae705e20eb438b86ef256a04e2105c08b0b4610ea0b4c089016d002e005813d87820ef41b2400b801604ac5738d9702d234540238d9b093e368c94e830c801736642b492ad075a1c3c3a08ae705e235c401e87170dde04fc09e92b7058a36c42ce87130d964a540058d0d077e0ecc1e183890746171c360866f1b2e0c1c6c9820b0c12181c0a983190e8e2f142f287bc8cdf4ab41d68ae705e235c401e87170dde04f400583bf07820cfc60f4569a55a0eb4387874115ce0bc46b8803d0e2e1bbc09f813d0326002c1df83c11b320e240cc82dd1a76364c18386131b2e0bbc0b480130042423468a42c59ae200f49568ae705e20b146d483ad0e2e1bbc09f800b077e1a1c6cc856787120e8c63243ada52a35c401e8ae705e24abc10e42c5858a34546b883c1077a091c1b28d9686db4a5410e42c59ae200f457382f107860ef40238d9b0aae0db438b821d04fa2f946c88281058a03fc69d436d9ae24ab401e8ae705e21bbc95c813e8017002c6cc41dd80ba4562005d295257a04ac1df81dd03c60ef495d8d93075a34ec0db8199158e2bec1b58d9105324aec6c983bd257a04ac0ee81e3075a06dc1df8d3b03322bec1b5836d07822bcc16b8d71001636b42a88ae705e24a5401e821d0e2a1d4c1d8888507862b6438782051a1a0ecc6d8859d0cde14a42b38569254d0eb695d8d93252a4a641d6836b25810eb695e8ae71ae2002c6d6855105e24a5401e821d0e2a1d4c1df83bd075a31340988a74a5830a5c6c852bb9ae2002c6d68ae7060e4aea95fc74b0df605ba95ecae71ab20c2c6b8800b1b5a4aee1248d96a52b0ebc6cc400b87860ef4005827d058d2f9613e8d7117c64a545f2400ba56e002a95cc19d1b314ade6b892af8aae366c2a583f8801735c4005803d15ce0bc410e87150ea64abc95a83b11b314ad66cc819d1b524ace28a8da4a55f19ac957800b25664aac6cd52b38ab6127c6d192b18c22188a957cd7115ce0bc4005803d043a1c5c37792ad027e0efc1de8c4d072e3662956c1150226) (ReplayFast.packedGroup 6 0x4e9e2e98548825304a424c49d193a24e9c4f6835313314e9e1a5834d1351274608889d106b2264a9a6c2df274e0e024efc0552699276e021807a910b277c4428359068e276a4efc9ed13520cfc4ef53d38b5e452a9e8c41300d10ebe00783aea79f05040db51dd8db602ca53ac3a323b9284e50b83411425299653a834114c94f369cb8341109d4f2e7b580391dc94f26499833f11f94f1e226845b1e994f1616f8e04a7231aac3529390813f09b404f53c38a7615042f953c187162bfa57ec38b15f94d962288f92a543184c1754b3fa5422cfa537ca6f06822a1a614d36518514cee99d8bf8a77f15e420b53bd83fe14829dac52b27694da664e8b11072e313a950d369026e2ac2941d2a125054eee31887a6a7731afc3608ccaa76f145487753b58a5a17ca633c17b02f2319a9c2c53927094ece2d68446a7632484445839b11bd449e047808d03d112a63188401224e12a29d7c5af04ed4eb604c81e8a75706a406653a985be3db49d3c1df065d4e962128e30a74701243b880cca7330d1c9cc53a186b24e6a3eac3590fa91b4e36986f2a73f4c84326539d8b5e09d29cdc39f026213bc3fd53998d6e07ac098938ca72f215c1a388eaa72b22ac4538548a72715c42ca46d382f61b4a9c8c50b0d114e3e29b853d0be51e9e28991eb0cb21e9a3fdc1eb0ff60f2a3eac13103e60e8c27d87d50ff71d6c3af86f70e021fea9c6c1530c6634629c5c34b022106960d281a108aa473a9c4c32f065a05848b85387831609da3fcc4fb0ff14d5e09883eb1f1a14549ab53858a7e17ca93bd27702dd4cf6106821106591fee99e816e8f4f1e9c3fd53838b4a17622f4c5ed0bd14e0635b864aa6ff005c01280cca6fb16241f58f90a6f70e2c1b953798092051225dc4bb096e058c20d52a187ce0f8c25b45c78b8e4a82423c21107ce18742a44845908a211c2a44ff99ff210847f94ac3826a162c35e8174945b2b0c5168a39026e283a941c5df09791a367d292831dc91936328868d0c994dde0c284988caf0e2c32b8676a6c312f49b084b6a6eb025413b523da3d647de91e91ee95af04d40988ad682b703640ad91f68ff319dc3fc81a4a3ef100431c91f696c32d841ac834d14592d86518835316c14d4e35b935288cb0fac23253738a1247a27aecf590a2a3d7268ccd190c954dc60538ac881db008400d80eca6df47bc5cb536d85be45b29b5c16506652bbe0ad84a6959f4dac5678aeea6d704bc0988c0e959f04d459e4ac3a6d62b3c561536b825e04c45b352778df61f947f8474d877218e43a69276a6d304bc59f51f7a3ee11aa9b3c481094d4d961ac833f188545360a98347229a3fc29b1c3eb08514d860af8498a6bf0b7c7b6535d85be3db40ef8332a617054c985535b87d613e4232535982a605ba9abc3eb09f204c47c744e58a0a1392893c1cf08d53d0e7a191269fd310942118fe8a6ab01041fb535389ee19f28e9d1d302dd4d4609281e8a2a718cc0a99152a29b45340b941b183623cbc792844f1e4d4d3e76d8ec708ae38d29a6c56f081d4d2e22787b8a693063c0c38498a68f05cc8a6864aa68b059419851019db643cc2109100a22344447af845121e54d0e88d8f5708ba43aa9a0c7a70eb14cfe0918498a3bb05ec8ee924682eb19443f286fb02e305d40e18170a67b07240d2400180020fca99dca8706a6326a99cc35b150d4cde0318236a66b404473184251fe94cce7fa8eff08a2400a998ccdf0b82338a997c5c10b8632b2399c7330fb102e605c90031fea1134807532b80ce45c292bc06326554546319915124ad449e76991271d694cb62e180ad085a3d3a995c321046d3fde72e8fef08423fda994c341145d00c60188e56a64f100425450d98846109486c4acf826a2b3a992c38516f93fc6319864e817302e47f884531fd502e622784591ffd02d605c800301694c8e3de864ea6431f7c3e8531f8fa617e283bc36b20ed4c7615b85f297034c741ce838517014c765bc839117194c6e98d8feb08ae3bd298dc45d089e3be298cc09101911bae375813ea62f07dc0db531580ba106a981c01904ed200610688009bbf182c6ef472985121ca2970c08725c14ad622792b4a4af07c492b51f98d8247e297fc57126054b2e09292fea593155c96452c580764b2a8e4c54f2391482e01d92c49b8b154c6e251ef81b247ba8f5c17d2415428e1dd90a2a07b155c98a426585120992605c04120791fbe0f791ea8fd307ec60543d987b21fba3b1c3d90fd10826104876285b30a5c16c531580820fca96dc54f25b5099604385a104c94c4e0228148a47f190c91f53118ab646e2987c5710ae61ad2986c613060e18a2985c633062d4c261358382820b008400981050366031a983c5390a621642982c0650831124e00d815f09254c0e2d285590a914c062bc841a80c301840f452ff83c6185e30b82eca5fb07cc0b752fb841a0f8c2c080cea16b07bc0fa81f3131942c68588459089e42f2858d0b508a642c259fca27026a2cfa97cd2f925f62fdc0978a82a5f704dc0988a56a5f3285c5748135161d4bde72e8e8b05f23aa297ac48109de3e728ffc5e301ae1d7c3ae86e70f261f4c8ff80f68bd317a42a452f38b821ae42ff52f184021b1c29052ef8c26188a976c09b09ae1122964c04125914bae0488278a5d307e48b4522183de48828e4c41f2391)) (q (ReplayFast.packedGroup 6 0x1d543c984cd08d3072c2344c4b961a312c1cb8c90969b0e2c5a651f18b1a17f28d3c26d234d46f62ab940ca06f07c49ec44e58cbe1392800c34726153eae2f39204892718ec2494f358cbe4dca785c64326893bbe2c0932a984b144c8f848e5877623922b8c5711ddd0cf619e8c2519110cf619e8357187130961a28c249ddf18842cb4c239dde0d141ab8c229ddf30c419e8c7a88e711cc9804eed86aa0d5c5584c719dda31c46444eed86ae0d6c5404c77851e3efa63ad2df07e531c61aa8aa098bb2ce479a4b7d84a61c743ad4b7b990e31741c48b2e92f325e44bf848112dd2ce65bd8b3895972e145be8aca98db40449fb8f5e96f70a44143828d1ddd2ce659c8ef305063c5259cc28f28652cde7f28f330502411a3d8c3f709fe1ec43b3410d82160432582ceed050a3eaa455c28b04fe3c0411f8f1a8be722ac7d7410d8be6041c08682bf08f64ed49c9938f27864e14121857b27aa31b2510c1ef114d1e9e8d88b05033e092c9ff45f3866a041c08682bf08f64e3c9da82c30d4a17cc9de92b927260fe428293f11e862884185829f0b5e1e9c59c8a19161207cc59b4b39a37a2c141228f0a966f2c8ca018b20944304342f9847b0d4a0afc9c793bd0a0a4fc49da83f927261abc9b08f4305860d9427492b9066a4e149e186b30d5617842dc93d5234a4d74a028a2118f231c463d8c6f188e31d463b86bd076e4eea510d3e714420e244538c568be711ec35586a50be6145434445f38b4a043415f82c30d661aac35286af0be64694260836502ca4002582d405237650640cc8f6f047a3dda510c3b514422c0c5a586bf166d28861da86c1160a2ce40f98a2114292c169e68b7b0ebe162c3aa8b049ceb39d47dccfb9049608f481b4c6d8c3e188415f94091fee018c6365001a87a0d927fbc57b046531b635986a50d5e4cf419885e90af64f4c14f4b7ba7924f32453d41b2799211e16f8f748f4f15ec98e410d821a1664a16410da7f2509c8ed84e9020e17842cc810d058207f4310835d273a40041838f7511564e4428283f901fa11ec28a92651e862d445b88b9b17322dec5c78b9717220eec31986bd0f4d04362cc93f9284e476c08382f120020b1ca1d810d01fa0a842f585ef0be24e442828515114e31b49578621108e3fda636d431285e4fea455d20f2071229e2cc9435114e22ac63653f98b324fe2a1fc28b1e39211e25d9265108e3dd2932d30100324992a1ec30706651fee09887faa8770abc16354399fb63cbc1409040a86f3b4c739823f1cb950d608390392002483aa19c28905223f02a18ce230f6e501aa17c23d04961edc787520fa7f6483c14493fea73b16bc9ce8307168d4fe6a1390011f5d40e69fc8289051e39427d7cfaf2072404411e8eda9f5f3ebc731823f1cf13ebe1258faea85b4004121542b8af211cc2f95429a06a08f480453c9a3a24f22a13c621270550969da9382a84701dc0b94e2d9c5a107c71a54218b1e1634682541f8e320872a0ec58f0b1a2aeaa0dd1d127c92b9e0458ae6a8274e1c5c44f01851609fc7804e2584fe3892a08d4132821470e8e192a69ceb39d472f823f1dad506677e823d1e1d505e0fe83d4a82350447109415850a3942a09d3fb241e0a149ff54119c460a04a034e239c4608fc71a53ff9dfa09147764fb9a01a09147dc520fa7f608f412582811e1d40062bd93ff056607f41634a63a11a155c0208a629f7b08ac1b24fb5a00209147da4faf9f7a09148084e4fa11a483c81e42439f5e39a47308e4f0486394a734ce69049208ec73b4e699cd23a727d7cfaf049a09041238fba9f5f408c7d782451fb1408e125823d2045503e75c823f1cd950362a9854f2021502e2a885550aae43caa04c57b22e139a611f8e68a4cb1acc00d806524c93ece7f98fb3048a395aa03ce85047e3992a02d4051d5a395411f8e6aa80b50147f282451f61501611e824b204d500e2c58b44a03f3a647ea823d203d4fb61c493eca80331bc1aa8a8ca7ff0acc163823306ba0f529fec58f0b1a33c29fdd3fb048a092c7d553fb9f9608f480b53f99c4a0a0c71053f78502417a959ce372566398a15bc2b7275d4fd67fa905304fe42e29f9c27f21914fc698084bb00361262094c61d02514fbe01e8e408b8f171c51851db8d561a9434451d58d8247548ed53ed82f22daa994c5c7265229029f5c131153942b6856828f1fb14f7e09881eb15f30d1c9c64a1394262be27f3cf33051e3f9279acf3520920a047f34b7d87120e7c5be4b458d7e4f7c1e74b4387263122510ca1d1446286c9dd8a20966f2cdc5a28b4327762cba9c3d38715a60e1c5814a1386b2284a9f4c015004603329dfc5890c0112ee357857909764efa9f3c1f303de2862437d39710dd4f3636083cea72f4f341ac9396a7cb1b042ff4f4588423d129f1c3190e920a929f0c1eb17d14f2636085faa70f0e7c1c48b7ea4cb06440f44b479eea4e1c7b64af995f20cfc5134b3983e607bc5134b0596722c1459891eb168d31b6310861f21a5308653d833f184121be9e4886e969f2d3c1c583a316092d3e5a7838918d9295628285ad08de110a3f8ca5524ca1fc422f845b21c54f7e6d8864ca7bb01cc0b8460389f6180a9edc5bf251147a628391e88e931cec3a44d0389fa13cc27c8d0293630e2c1d189b0a7b307cc0f589b2a7af16942ea53d58b4a) (ReplayFast.packedGroup 6 0x2abc15289a114f228e41538a1f014a07b454c812d8b8604b45474aad848209143274a79955e1af42c582a513420a9c50f81ed057a292c06a8a99014e480c8534a6d8cc24622152d2e305822ac41528257054e287c525825914f20e0c5578aad0d7a1794536930315663fc41d585c1248e1fd42c5931ea6070a9412b81fd1eea0c1c1ea4a6d955e0a94525825914f22ac412b81fd054e287c52f83a506723dd4109858b07aa198436283bd06c60c7c53686b48e671ae49ed4295815a171414a45fb83fa45a2152d2e30582292c55785e50e662acc35c82a5054e287c1d585c123160d7452f8ab10426162c2fd473385821cca536c3bd293a3f92399cab1155e0b0c51c82a51496179435e858b054e287c0fe83d506ba297c1d28213294a17ee14987330bf50a965578ab10d7a29b431982c114961794110858b068a0a9439c87df0c914b8e1618a389fe30a9c50f84fd15310dce11982310a6a4c0a153cab123164b8c1b98a39155e162c1538ab30b820d7453683350d6e17f43e887df1fe14b8e153833886e70af454c8a4b054e2acc55786b90b7e4a343e887df1562162c8c583350c990a9e0fc94a314be52a44d082c3058228e45258aaf295a2a642e192e30bca084c1c682930e561cb48ba874f0f9e0a9c0e583730d1617ec2c58ab0a96345cc8f752e394f2142c97154af830a3cd428491610376365e6cb81bca95b095c12c923314f152ae03a8ed2a67f185499f54a9955e03bca518a5f03f20f5419a850b25c616645478a7901022ac42c580751d5a0e3451c82bd14964f562f293d4a94f0c3c1b154a383f20f5419a835d14da2ac431994a3057a28e455786bd0b16193c3f187d30bfa52962e18a98a9472ac40fc83d506ba29b452594a30586268439a8aaea947529c52581f907aa528c53c8a3904b20d745368221156218cc19a83bd155e1af42c585e527c60a940a791750f9a17eca528b38a94f292c0fc83d5294629e451c825906ba29b41108ab10c660cd405081071342035415187390e7a1d1c3738319038603d2a52c273275b02549d654a3860e494aa50c22101aa17943f0920da41a03daa4fc35d1e15527635586a529374c3c8b2414d844205321a7c34f06b60442a4cc129229d525e49289230055217642e885b005552562c58252a927524c9c58aa0a9270d341ac8a5aa92305c4608c1f3182150be1f0948729054ca62d484489e3b07cca1746d99dfe09fc78e45c7a652171a057c039043a1b64057533986ae4ce2a47cabb06aa326aa46c5c30b8a341a5ddcbbb176e1714685548b8a7614cc2c954898a8214cc2ea54878a7e14c42ea5485970a2e941ac8a34a7b3083c9ec54838a2a1fc2a40c39718914ca61e29328a8ff3e94876849f2225056e2f3815aa8fb16842e647c98f924a42a3dceef01d65122937d26f0ce951e60c281fb0a0e06ea971d253030643ec97181ba8da71b4c0b75477878617bc35a418d83ee03040de4189831a0622a3ac097088d357e6ed8dd30942357aa39c55f0ba951c619a918aa8df0d748c5546d831e199c1c046038746180a6d8cdb10c9151ae3e08d92a33b14cc2a286228c0713ec8ce8602a8c3156c311515187ca157ca304189831200aa578c34722a10f2e57883caa81b50342a45469808a44caa33c575097d139e0c784e699ef144c2878cf6a8cb005401381448ee300443b8463b8ae618ec2a4546385563bba21bc5130a1e10daa30c5a90a91517e14e8d38a8bb00eca2a916707e5168e289850f0116168c21e545b8a6a1762a2cc01b0289365e04980491b2d10de3b9913d0f021d9421b800307e55156289850f28a9515e289850f0b3e10d21d6c5130a220eb2a2ac089086d457e8af9450a8a7066c28054518a1e144408a848aa89f10dc89f87aea89b047c015544b80a61022932c0d924c94b360f8807125994a6604e9298a893019ca244ded802637b29b8d1230471412e8e681b89ff3412c82884231cfd3fa605493709cb339647f48ff893a7296403889d2a893160420d4e599cc2395c20f8e58a88f01dc03a8992a88b14d429685969f5301c450c4f939f523e4c2268f9a8c2b186430a86b4a88707ac0f6899ca8832a3403889f08c1f183c30686b4a87b07b41d580a5034d50ee1d0833aa2f705040a180e29eff03648bd44a7826205bc7bf84a6a86b0f3c0e7875b0dee49229d3c5d1274d49f60fa927ca6434c849df54338c62193a94ad2950dae10e2a18c1f500e249f693e80f6a85f18c46d4542d8fbe192a924c1f1249146668cc93cc8e6b162c35e80d5214e1cd485154278d321802a0dc5cb0f9202d2a06c02308914fe61098294a7ef179406a9234a7e315f435a53e7a61e16429ecc20d05754f562c4939f277d4f4e0fa833a9b7316242f28db9250d4f262f282a90e6a4efa9e1c5e50bfe1cd415453bf8d7a4efa932c5e7239e499415452a58a260eec2f392a505514ed62f186bd0b1218043e887d70f464ed2376d27d01e904e63768138a77743bc24e90e6a76b1e4c254539d8c2212529c2c5370b214dce8c582cea6c3084c2c59011268b3f2c1438fe49b734c843004b5f96be36e45b6532b86ae500a98ec1db03c2030498b93cf02860372985c5b1088505362c7814ca6030d9c8b652dfa396473c932c7930e79483e2ac85350b25481614c92a8899b10b42f186b90b7e13c432a85f90fae)))) (q (q (q (ReplayFast.packedGroup 6 0x142c421881703e24454285888f113201c444e882b8d7a213a312c6ff09be203c40b8625105621fc362887b06ba08048b4487fa8de07c488a88f111fe23f435b807111f2213e06b85e30b16458a415c4df101e1bfc312884f28de137a312c82b0c4920fe1918236905720ac285884290571894415883e90f7142c43f483f8a162272415c625102e142c43d835300e2226456188908c4b150c29886248dff137c407882b057a205c37f883f014e22ba41fd1151166035c45f81ed1176178c61588ae907b0f941f3890509ce250237fc5310a7e175c40b80a50326009400b80c503da13a488a83e507ce1bfc4af898901ae03d437086fd287a509c0bd891909ce25fa37fc817014a07b42749115107a20fc4b1891d01ae05e41c986fe907f02940f686b90b82476490d890a907b0f9c1f284e7102e02940f69115107a0eac4b1898501ae03d436f878d23ce10b44ad483d902e029462e8ef305563c1411e91ad260e388a415c4df1056203a41cd3ff0496506241ad14f11dd20ae0c98817222a009400b80c7057a1414298853f07c20f942ec882b116622e4457842d014e20d2415c50507c20f94052882b12fe257c4ab842d106b520c7a4482b814a14140f684e90052007c01280171056170c4a78953129a05ec06b80f50dc21bf45f4885c905714547ac4817a22a14c4012853f002e0f944158839057a205c41e8813018a20fc28288290bb24cb441a483f902e20e4298853f107e175c2e0882907ca50bc0568f58907b205c2f18531004a14fc1f0801707ca142c28388290bba032441f88350b7e4c6c8c2842d05163d3a418c5c12511207e0eb9168901f4e3488a883d260e20b441c88250b1220ac2f183e307ce435c2008831229e207c41285890d7a203c9909270a1af0f841f183e721fa435c24d90f8a71b137ca64938ca99f0f0c158925703d153367d78e750ce25012a64d4c92315532e0fc83d4a9930af40128017299203240df54c98052005ca63c30b029153162e08faea71b137c0128017271a0af4062489390fe453c4494e259c52389471052cd8d7a162c96654c387ca0f9c956538da71a0af4a5fc5310a7e17629c6c3e107ca1fc44468029003e009400b91ad10ba01c40a291b0a437035c2f1921a9c8b2244495ce45111523ae1f183e70c6618c4475914f125543fe1f083e321fe1084878524d87c20f9c91dd0c32196126c85b521987d624a282ec5071df1137e88a8927104646b426f905d126224d435c83e107ca521c49285bf1d763b24939845110af1f5c37380f289bf0f941f38857125a197c28284de90af208c82e8931222a249c06b921923ce1e5437480f703e2215a90cc029003e009400b842d292d44562f883e307ca03ac23c50d583be07640dd505d904601c442b500fa22a127c7d34fc9a0ba3f24807505d84fe0a3482e4e459086007c1f08017102601ec0398e451d663adc24f8e489d67127424d8e409c8b0f841f38e451d9a1284759486f80520f8400b83e307ca0f9c49c894109d610b488290df093e12047cc893f229e0524437830b21353be60c2923a92cb0fac1f083e310c743bc75b842321a91c16448924d0e0a218c0f881f3105a24a41618ef88e0b48640f0896f298249340c289670306243c1db81770e0a20b423d894f1df22574216896501b20afc469496592ca3092382d21902ee060c48783b7030a259c287924d037e07844b794c1297e16e49c689650256075438287d70dee4f94494918b066a05bc43154c187c60f942f085e308f22572a5fc3e107ca1fc44a74ef98a6214fc1f083e51df2253a926c107243220b4a5f8929249a25964b28862a49b05dc0fa8183121e0edc0f0938d030a259c28780a1249952fe90c81e1271a02840c289670a1e060c48783b702ee52fc92681f1054952fe4b282a4a71b0f8c1f280d501ae52fa90cd4c10142218c4b2938d1252462c19a8107105a01c490c538d90c607ec0dd812b298607cc1f183e72719530e360896e92cb0f8c1f3815302aa25928a2c0eb228953060fd81bca71b25c41ac938d1ab22596479914f12c952fe4ae914511a54cce0bf814103754c6e98d93328cf31a4c33c54bd86b60d5c545540b8abe17629b4c6b509b252a28dec46d254d3fae16f83669df317643f8409f8316027a2d3c5a71df200ec7f545a78072010479c45a58b4a169c35a49bd873e26f2635cacf144a04dc5304b4d86160d9a581d369169a2c0c1d18c6a969b0e245a650059fde401424f8f6a9feb184424c4ff3a81646f47fa854d1fe552ee32183629f9f0dac80d40b3811202ca17dcf6f05f63f3aa5cc03f07e552de308915095070a9454154b58d0e51ca4e1c9c300ea01dc4c749c3938601c4519536b8c864daaa59c2f10f853fa67f489c289ab16c426a8448a95b11b4a2454a98c2a1262a52c09708e21112832d2af08ba117c833851520c9528e26a930aa93b11b420d544d8c22133c24c51d7a3ae03ca698c1531a624002911c1ed014e488aa13c179072e069a5f3c52d17cd198e19f8662816f02240cf8455016d4f6e07782cca60715642ea4c2b8d7230aa0d0c6e10dfa0682971c52f0ba94a760568b6aa40730a455d42d9808a513207cc2ab253a0b62079c0f3038a03e27f8c6bd0eb61d743ef87d314f3509c32742a78d7605ec27a8b6a854b0a94558412d943e02940f6812c854b) (ReplayFast.packedGroup 6 0x21861e2883107c60f9c260914f272e1d8435f886f107a36b4430487190e224fa43dc1f3279921c641883e107ce0fac8728979260e16248774857853600a400b8145108a1fec216888f08f624aa3fdc3e107ca0f9c86f9105093e3e6237fc6bf06b21fea066c025002e1bfc06647bf8d7a0f8c1f384850f7e20d63188633106a254214dc953053610cc28a885712fe259c41883e107ca4c1c4a083eb0b12438422990ee90af25fc4b3883107c24c1c4a083eb0b1243ca14dc95312fe259c1b488310a6214fc1f083e70bb210cc28a9307128221c41f5858910ae439c877829b093a4144926937d06d64b44834487192fe259c41883e107ca4c1c4a083eb0b12438422a90ee90af25fc4b3883107c24c1c4a083eb0b123d02427cf011609210e2408aee9063150c29886230156260c41889611086211628a8432908702ac4c1894912e2256441ec3e107ca13ac21683eb21bd20c6983894912e2007c00b847b12b213ac02ac07b00aa14544b2480f8c961934319880e81c30f8c1f280e0904741fc3f848178d7a36e2409c1eb03e2204a407c8ed0b1223e2234c7930eaa10b423491e08a730f841f2942f0a71202ea4182f490132024012801707ca0b0c21980c7285d2026298853f07c20f942ee937f0fdb520c219478f87c60f9c318863311251e1e0f786c114e90a9e1d182a68dff0b0c06345c98c161722070c0e108f11b2635d927c88c310047d540d781ae0354230462d83e201c4a5043b387664f4a315c6bb079118960528b6a8baf0a3c7f145c9822e0dac16e862d232516ee0c1837c8b2f0824227913928d5151e17f908c891f1444287848e8a73521c17ad26305ea437422b8f3c894b440c24f8f9685eb113c17a448788a23d5a219c43302160152219d1ad00a90bd622e8f4880ab14c41f0853907c601542ca8f4280ab14c429c80550a8e0bd42ca83d7a852092c1228fb685eb4c1ca1b405585ea01549838ed30492397202ac3e31d7a0f9c8a7893f1d96129402a8e9906ba028c42c894903e61afc8bb42f587c60f9c8a7893f00aa0bd41eb835d0146216478e894887af0bd429885391faa092c2ca90a485eb14c429c8247049a1654804405587c2015475a8fef07c2092c98390ea80ab0bd402a8fe307ae14c429c8403237e3edc2cb824520110f5e46f83c5073a4ec495c894a85eb015446f82f507ae0be41259307218d0bd602a82f50496091c11e9307214a0c6c81a43d787ae00a400b814885eb150c014801705d60bd40a483d787ce41bc7bc849f12790bd646f82f905fa3e1447688df05a624142a1802905d6150c0148531002e18ac929814a80ab237c2a1802900aa0bac97b40559cba0bd474c85570b76237c97b83e307ce453c49f83e51d863b2c75e880b0a8600a41eb831b05da39cc1b48055107a121c24083f50eca44f43648433259d0bd61f38ecb11be150c01483e305ea3a2c17582ed229e0da449f883d090224f22ddc0350082397226fc1f31689122675a8ec3089e3b52242c5e50bc611864679115129910162a982890b921b543d540a39242137c2028935015624b424289250806232c23d8931124e10b48f7878f0f0e122444384f3014616e490c84608913137c2028935015624b44928403119648e448184892479137e0838484891313ac494448588060b32241d1ef085a1e3c3c38462880b120c492866b1262521c2df85151252101444383e107ca0f9ca3f81b524c5120e492866b1262521c2df862501421014443905d125a13c420188cb07ca443c216892708f624c441189210d724a3487f8856880b249420188cb07ca0f9c20283971206139c24189271262276423d8822890724b449284fd0806232c21691f70911101649289310806232c4ec8823080a11ec49344058806232c2f286b909fa0f941f3851323be24b427389030e661fb494588eb1265100e88a84df0bae100c1608927110e24d449885e30d7210142418903124a13f42df91830e65120e20184df0bae0b0449a893107ce0f94273892d110e101400f80170052009488a892723be525a202c4df0bae100c1608935110e0eac15f88a48807137c160840309be14c429f82bf0bb1100e2eb8887222a249c26f8925015624b421684f3080624a449283e107ca24841f5851521b9100e1f083e307ca189486f90f502023b14210892081571414a6140a390120f5c1f083e307ca0f9c3128505125224b41f5842d21a2438c86d8f39080a100c2dd85bd0906121405580a30019175e26f82bf09be0b04452880f126a24c488a89270a6214fc2eb81f707ca0f9c40b84e7030624b449286ff0b8214e41f2842d099a400c12482ab299e041ca1c4817914a24d449886b90bc6240c1ca892525e646143e7892d0f963be42748830901f137c16083e51e6a24b44529115124e24c4a5f880f124a0aac2e1842d2006416408382811e9d203e1f28f35125a042c49285c3085a40c4801823d1d911bfe49888a50a6214fc29c89350bae170408591651f5d18961f083e50fe2249226fc4df101e1bfc312830f1086211440b830f222a007c29c82bd235a08dc42793070a6214fc2eb81f100e23ebc43889631056262a438c5c10b7e22ba427d307003e0c3c29c82370a6214fc2eb898911763ebc2e28956908b210c43588710a86007c298853f0a720af42eb8845235a08dc98394c49087)) (q (ReplayFast.packedGroup 6 0xe4419a846b118a0d7442488c30b7a21d41c9889f0a8604c446845bd87220d7446188d90c66212419a846b118a083410785bd113e192c46b948b0d7a162c32487dd0e8a40041b593fb1f963a1407f88aa8c970b242dec0170b7a236c0fc81930d8a212446c82f1078a151400e85330a8214ec107801504fa0b0c1d8881900f252bc46b948b281a1d44038858b1d8e44e41048e848b7b212446c846b118a084400e820f002a0e5444f82c3103201e446b948b00e2162c2d3ce8506d63a3a1c8c21107222304186919d299651921c8c46b118a0e3c1c888752996236a2a1c84902a6236423588c5003a14cc29d820f002a0b0c40c807900e214fc3798745200249b41b58e51047e164c742453f83e201c40b545399032007400a884900f201c472a453191b2083410782c311ae522c254889f0b165014823828101fe3cca273c593280912a646c88d72916162c7f2446b8422083c2dd887506fa0dfc424820d03be1aa419988c308c6236c46c939911a1118e108820f1ee9100e33e868b0cf510061ae92e887df1aa4351881f07010f9e200878d0f4211ac34c932687cb18cca1643e3895647921f0c2ab058d0ede04991fc8683128424f90a085371b0496141d783ae3a8421190b683af108420f8eac828b47fc9e6413380ee392a070c423210d035e313875d078d02ae74a841f1d39028e2108425212d01ee31c884280ab1794a5893e4805307648b44025a0724aca00fc42520a9005e02a8029003e009400b885d00f60f8c1f381d7229e028c02a80ab106214c4484894f026623bc33083410a1e0ee43198153068e22340f5813102f605bc8e986f30e8a0c5c1688f750702077c25f86af01c2253406c88cf080609ac35f939b115d01ee1f183e703ae453c0518055106201ec285894f026623bc4148813111a143c1dc8153068e035c09886d280f7015449b801f002e01ec14d80a300aa02ac014853107c224244a78829068201cc0a283b71d6604c472443b78052005c0a28e448537028c02a80ab0a6224241a0829b11190d06285925303f6060c38d81ba83af015441881d7129a254488a88cf12ae205c49b41d783ae01544a791250265075e02a81d7126d0a6e4228055129e04cc27781930052007c012801707ce21740a281311f39075e02a81d7080225420ebc3e307ce130487b413380aa02ac1f283e71212139c4a940a38a8614c431140558146075c4af8133076e0f9c1f280ab1232139c4bf84eb003e005c4a3930700a9075e0eb80a307ce0f94055891909ce25fc1db85430a620a6c95c86228537251c28a883c83af0edc051889900520f8400b814510d64d5c4a3413388ce0edc05183e707ca02ac48c84e712fe13ac23140a3908a150c29886230a6214fc099829b240a176414e84a9076e48cca61889509f214c47ba919b03ae0fbc05188310a860f841f28629261a211c47a8341099344b479544a98a6204cc14d92051eea48cc2dc83b7106213ac38d87fb085a118c983847d0f1e44543c4888a87df4c341ea429ba45604cea6183b70156245427583ef02660f841f283e7220a4394227911682670f841f283b70156530c48a84eb10621af41f183e70902244c29c83b90c6612a42e185bd053648bc25f80b9029e214c1a3864b0fca1f7437d8745062e377c099803302e112a61f284a9221d0fbe1db84eb0156150c01485310a7e0f8c1f385b90bb20a7413e84c909020fbc489914f05dd13261f083e507ce441487284511ea50fbe1db84eb10621af405583e107ca120429c83b90c6612a483690df217a3ffc2d383ef1bbd12a628784c9085a242c88a84a9118d14e61f183e71226453c47444cba1de3d0422a90e0876f0edc4b984cb0326203a265c3b712e61b0c448896f0156243c33088310a8614c442286890b724814314919b1eea211c0eb81e1261a23cca6083d501460d04510443382f613cc1cf929c876f10cc055890f0cd6132c1f383e509ce259c2788193076e25bc3c38809014510ce21985150e09132e2df896e895317942cd40ab8a8614c40558622890b0cd497443b7814214e214dc3e107ca033685890c12172113486640ab81560edc418829b0a1e196406684cb0052007c012801707c60f9c4ab89370d7a12143df85890f4a1e4c2548951229e23bc42e86330f7a49c2381c6bd0b122bc2265c0cd0536196428783b710620f8c1f3894d222a233c4ab89370bca1af42c488352285033614d84cb09e60334231847d222a10cc9838025002e064c06384f310620f841f294830b721e243c7882d11a61c0c4b7478f803e005c02a4789928e233441287038d7a488a231c83107c211ec983893912be25742c483eb276e10ca066c29b099613cc0c983e107ca119c21691eb0f521eb43c48703260e1e3c9108463014616e406687ec8f1f11f4298853f07c20f8c1f280a108661454a4190df21ea44342ec841f058621bc49e44cb8536132c27484eb0e09132e14d86590a1e0edc41888570996100c05188230f1e21dc44c888b0d7a16242f291429047142c4119307237e0b0c28591ad1ce9208e29880250a7e0f8400b83e50bb2208a42bc891101f142c38244cb90621afc1e2829b07c60f9c42b850b257221643d687e7099621c48a79397101d216641886bf078a007c00b83e307ce1d84260914f272e218423d807b260e0f3c4b281f310b1) (ReplayFast.packedGroup 6 0x341618855003b085c0f988690bca07cc0e280c5001a0304107829f0b72009c00e8023002a4f943eb879310ba0314060919d041a142ca45810b08f616f473a845523ce217a0abc0c5233a084410683350d0e1f6c897832a81e310b496f407980e203c2006c00d042e0844107919d1eea208406a891700f2239c851873d0dce2efc42840798422083c8ce8f75041a4dac488891b259a2142006d19d018a1ea436281f9295e007400a800d080201e4a45815702b22074426880b11f5056610b85e5077608840ac8833101a20ec28786592545056610b82210bca03543f0873d0dce164c5df886c82af007400a8079042e0eec41b897d10d223dc4c380d50a1e05f40f88d3106d6203a006d19d018a1ea4a6583350d8a07e4a578217077608441068531001a20dc4be80d50a1e05f40ab88f726d625dc434815503e201c49144157842e084400e820d0a7600540ac400d8f52467406286c503f252bc298821704220074106853b002a0034419865902ae20740acc2d304423eb48b2901b049601e47334157818a467436281f9295e20cc28782170bca532c19a83bb042208349b5882f107618c435e858b26450036062919d0f5207e4a6586c5295e14c4006948b06c6007400a807910160844106936b0f7a1af410b85e50776219c432858b0cb218c48a1400d801a07c4436400d818a467436281f9295e003410b80d507760844106898111f6143c0be936b12f621b40aa9241177d003600b821701aa151429d85330a8250348ce80c529960cd416981c305a6085c1dd8211040608341078221214636548098fad20321ce439e826104be0dbc10d821907ba1d1c0ea831502b2055c31b86350019070e10b80d5233a0314a6583350386088485187490625164e39a82168a63207c40d40c5a91603143d680c5041a14c4a0240c58422083c8ce8f75018a22042c9878710f20e1444182c30a62204444b88411016226a2c9c5930422083c8ce8f75018a220444b810b108222242d3c58d00ee169a2c9c21705420b3406288110422083c8ce8f751102085c106946f0a6221f44098840818b0844107919d1eea085c1068593018a208441b948b0cfa14c43a8838f103651bc40e883b0442162c7e790168cfb085c3d080c5820e0314107948b053e1eb433e820d021616f40cf8e748cfb1a1c8ce40c5818a19f43df847b116119f68ce93e90422083c7ba8217041a2ce440a88190f0e19f44278901044251bc47348198a66150410785d918b9205610b85330a82083c12c83930bb241223dfc8ad0422083c8ce8f751146085c29985410bb2088c45b84f3247903162c98211041e46747ba82170046005440a8821018a1efa2c9c59301de089a111c6c304451efe12c87be9013076419945939012164c40c838f103f2384077801d002a01e4425948b0222202e038880a90334674108820f1eea164c8c5833503da083446e89171032239c9b5891110a2246c3188155025e1af468c4819a33a08441078f7511ba085c013820d002a0884486814b026e3d8417c8f708b27462c19a81ed042e03540778211041e46747ba83bb003a083400a946f00f2164c473891b10a218cc110807102a60c6468b874b0dce07540ca80f08b2703bc00e801500f251bc0f68217042208340bc859311f621b4409c22100e2203c1b58e668b2703bc00e801500f251bc2c9884d00e223dca45880b8b16169a2c9c0ef10160dac2c9480f842e0834107822100e239922c9c01d002a01e410b820d041e164c1108e64901703bc00e801500f2085c108820d10160884a4588690b16406a405c21701aa0eec1088d3100e2346a404c21705424f6a403c9230586209a2c9c533041a14ec107859327f51fee3ae83ce8fdb083ca1f8fcc8f7f083c1c98f15014a02b441347bd8a22143c4ba47ad841a1eb216bc2d71de51eb608594048f53085c3d0c2a105991e3e01d92908b4f084410785a68f1309047db46018b1618023c3c7870f12228c1d288808f130e341c788728f0f228446e839310f11d4610694048e0b178c45346d383e60d5414d414583ea1b040a2467d8cfa21cc1c488a28cfb0e1c1cf88808cf707d49e6464ba6d61302273cbef0fc50e461ab858b0535085e10b839109cd16f610685439072388c71044a99e063bc411e8e2687230e44254453983ca0aea298c01d002a01e21c8c5410722008c22382bf020e150429985d9002a1b9440544e7842e14cc2a0820d0a76083c27382bf0bb222b4083810b0b2a17ca273c21709530e4423e446b86aa50c21c8c0eb0be24f6216bc23f1e650b5629985410bb105c6038817084bb12c420e4217842e235a12dc533041a14ec08584e6842f23644248217119207cc1ac9402842f085c44f82c30722089e00e820d0a7600548b280792809085e1c884a907220074106820f002a085c80a823d1cfa14c403c4217842a085c403846b118a0e4429c88c304ba096c2a1823f0b7a0b5c16a82268b7b0844299853b0b26418a2a1c8490722007410680150a62206403c80711cd514e6106854306ba0e442a2801d002a14e444f82c300f22feca0245398a860d744608213072214c429c454384220834196832b0d4600a21c8c84908d623142a188c1071a227c46b82c310320e4419a8211041a07c403885bd11864dac46a88d90c62055435e93468b7b150ca5383908a87))) (q (q (ReplayFast.packedGroup 6 0x234c08848d58c7e160a469c35b06ae295a468c3bf03d1233e9a2828d268a0a0c82348bb9cc622ec74348cda0763f44141908491970cc47f5833291930a2482348c7918e39441438e54918f0a0c1468e7c918b20ec0c1889891870bc419c48c19f6a396a36ccc5d0db20a141458fcc90473bec4118f3085af0b5c78248bf8a5614dc31148bb84fe3aba45cd3f320b522de1ad8355162522d61ad835518f522ce820827f2109227e1108c2c9137226c44f8afb072a2c52458c5b30d6920868648821201522b67138e53051e3a7a451c025115a228a457cb3918d922b6126824718da3bf41448fca906f018441b81e8915740241268e5c914b45c412148a3a872228c1448c7691473bc41418f12907350147d7828d052220e471048a182ca190c16f8332913f0e1c1d08b06913b0fbc514489b873e0eac1c98c5280d301a41ee4899913231f41ca8c4691330e841c38c58912f054c95f926c912b026413c48938ab21762448c6bd0c9d223e56b8a11026e2912446c09308f1023e024808e817f113488540bb817602fa0b3c01902cd222e5678c6b155d221e030841c9107448c118488190ce1ad243cc8791c5a10947a2487fa34a08da43ec6b5234a219c11b48799e6e3d042118e2a90ef0c8c35a4875a3ea18fc11345dd8a7a09e2297c52f0bb921ce30a919e90e34d947cd486f9dc23bac2278ee290db171492f486b8a62106a434c8691f22392c2108f9490d321a4212841f1c8521a672084231f11219e320863d044d16c62d886b490cb14f432248619cba40242128fee82cf00840b3485f87562a2a42ecb110726313a42cd0c509423e1242bd10121b23aec20f8ec0803f3fe442b801f1d01215e20f84211d09215605680a9136921060eb8841215d214e7ab93a51e7921464f0839513dd213e04d92a69093173c17a483f8afe20fa422c8491089213611b83dd02ba07a241dc84d10762c22426c3a1073e2c92425c1b3035a07a2424c3a1137921164d983ab13dd210e0259318908342ec2128ea2907b1a0c307483b875631f241bc4b30831032689380c88473469411c4835820603ec0f44833906620d44c98137131920d60988135135d20ce4d089d5025e26e2418c26f0b6d20be0908166905b30a45379202816700e4059481f903e20b47a3828120ad20b6141828f1e31137626e81d490532df41e7482786f609ea412c65f03211efe04487be90470a34410c28b1eb1207e77b8ffb05123f1240ec1870055206e1c181289033142494143b98772054c96b402985be00a2201c4fb0805205634986488aaf155c9aa481389a63fd2408c0210291203e0d481e8901b162c1ad864c9017201c5cc8b8f0b7e2e72403d32f195217146664801a70a188a33bc6b70ced0f2e0f78389079640923f6c061083502be14580ae8f7f1f0c01c8da08adf15bc29442dd8c160b723dec2ab053d1eb64f289b113f11ea629b86288f430a0ca3e4305860a0c6c1b1478785560a5c16446578cae2c921fbc54f007e0fda3a8c35718811d3600794588e93524c6448a8106a62fd203ec0431b2201f239ac53d0a5e1762372c00f1b2119f614b93188cb30924123934e8caf2bf458443efa56e28541c58a1680530d741f7934d065e1a8401446518086304a31dc11d0612052231bc38305dd18ae21581531849125e71885151c6501962f2829a80c301940304381814e42520c7c18f0cce138c24b83808bd302948fd45b5813a16d413b45698ad211242d886888bbf420483e849b20f116f6074802a8b4f09bc2c9c621044d15e606180bd04b5152630893491ed9151604892e6811f023c9d5446989e2178c234454183e201cc8bf93be8a77013491345318af24fc200bc017274d0b6600b82d88a13005c31d4189802e062205fc017017d0f7600b88e286df005c98e436b802e45ea195c017240d0c5600b85e88627005c97f40dd802e037216ac01721a50b4e00b8c1684c3005c40040cf802e033a12fc0172295057600b815c84b7005c2ef402b802e00aa113c0170a9108662c49286841f16242fc86990c8d080e9fd94071ca107560f186b4838b0e8431541c388a2517200ec01d1cd1038e00b82a1042e038a0bec3c514250566288874c82af0d6c56140c58d76195a013c6b70ca1008e308919e803b091c811401582fe4f3a006c00d04b6089c006c00d020e005c00e8211041e46747ba80271146055c1b588ad0a8214cc2ec80c5001a07dc2a2853b002a008c28486e5116a50349ca83eb1e2e414c22b904c82af007401388ad0a8214cc2ec82110a8a14ec00a81570dca22d49ca83eb20d6419478f4157820e0032013c01d001a085c2998541004e09642ec8107041e2ce43f64027804e00740068211041e46747ba85330a82176448385c3020e1fb413f82851dfd009e006810712aa0074062800d03ee46742a082d50a16008e0df81bd225647343f8401d801a00740ab810b004e467406280231e6a25f4106850b291639d4275896a804f0314060810b233a008c107829f058614cc1068015004e142ca458e750b7a247c372845508b616348704027842e17942dc802682af0074062800d0182083c14f85b9058603bc10b880712aa1794013c157114d008e00b919d018a151429985410a7644aca0685090319007600682c30422083c8ce8f75003a240449780232916042c2d3891e8047) (ReplayFast.packedGroup 6 0x2ac4541834d14bd10661a38c1a882f215c43c845f08ba218a070c417083214d48a040ab907623ea051c0e1014602aa42ac8551fd12c4e23881e896030e8451448bb918e22ea579c5ad213d03a60b180e895e31684578488d88ba3ada046c08d111903a607493d091632f8c45892ea9247248c713417d82fa2bcc50b83471625038684880e11d252bf62d08d7894272bf4509845b08ba42aa509cf2f08b23caa4f1d25907064c2a428c851074227bc1c389e2924b284c58084591249284e84990ab089a4272466c0350082394a459c8b314262332587ca971f56291a584cf4311692c1e8488e9304963f4a582cd7d223d0cae06180bd06552c06847845321112bf6849908f08be3c9257dcb2919020e2462d4af18aaa2dbc10e4aef9dda2a0c1ad8c9495d3183ca30492d95d20d544964ae993320d5c4d44a7d8282098244ec06706550fbe1f7889d15160e2453e4ad98b3222aa0c8c01b03212b5e2c68bb695872e8c4158b9e94eb1a1c2ed49b994ea02b405489b894eb2ca405289fa94df0d145344a5791d62432522d0ad1e5915f6a24857c946304841754a2190ae0a3442043518ab64e4a1a4c34918f60d445f949bd9c4e3cb41258ef08f133f6472790908b2b16542bb8788925313740f448f3a61e089a3c4c789203d15f67858417260a15f419843438be20d0a477c44f220d22ae47988ab049226f245cc8ef11720a34141904491df23bc805434381d60aea13ac343187109ce1558373058e00a413a892904e50dce15583728c8b1ad42988644832300640c89122865b219c1964a13850e0a347df4843820e210a4f0ca910b162a4a4ecca9f0b822a8a459c8b31fb51e1e083878682070a147df40fb81f6040c8a349d5859e2754163482b80e207c441549d581fa0aea4dec2471da526ce2af87350c5126c697d86b48a5f14bc92549af81220abc9d748ef9f8e0a1c7f1478991de1e224c9d12323d912e606585d6896f455c1e684b7097215fc99b498b8b8217f24c4c58d1d391e263c48e5c85db048417649858706427a4bfcb03130a162c4bf8c51072e327a3f1c7e30c3e35c2252c4a521b9216642c90b2930f3f9c867494f98f6162c63c482398c2322c1c48b328acf159c4a78c4d192d20862df91f08baf20842eb8822930b2c0c2c58b4e8fc7157c16a86230ba225f22b3c567129d1c7ea4a858b0e3e1f8c44845d78522175a36ccb390db1260e09b81351435260649b8fe492ff2d3c589497d8d0619fc440497b86064232090c12126a121769c3885d282525e68a3814892cb1b0c19c44c9a25a13244b2844d1e4d23465cd858b173121be437887190e2115c22e8f8a888716b422144dd89ba4cfa174d2a10c260496092812111a20ba24bbc1110b1e162c601494ba7fa252a4bac5ad089125ce5478c01025e2c6a481c6c5120516c69c7860e8b5b16b42d8497183ee471215cd47724ae0ae24b7c359271525ae2958d7292cf17642ed4965a25a3c924b1d02b205a115478349618b1e163464d495fa212114487548fb91f62e0a4aec46d15b24c52440c3c11101256e7aa81991f41224e907889292b319c40cf941a92af4ce4a474955a53251b45e2415f897a12dc0af944c92a70e8c6234951a166393c7f1494f96022d041c58b0e929b16342c78b4a929732ac2c58ca892932cbc2c58b30928f1aa446545d98abe1a0c2d285d8928314aca2d493f8a7a4b8a49ec013235124e68d0858b16f524de49b830305f23dea49bd06305fa3e1a243d109090e43aa01bd3cb006e3bea2f4c39f0bd1101622e8404894f07ac25347a18aaa1e8231bc6130c6d086635e8218852b0eac14a49358d82464230dc61325c90bbe30d82ee9267003411348eb843e23aa498c57f0d690ece0f683b28c071aec30144058b421012253c155094d24be35e91808b2f154c2cb4625873e1892496c35b13d91d463a88c27068a32523fdc71f0ff50cbe197933d02b924ae1a48ae906a22c4a494c535003245c230ec61d2692200a195d33d0655249e1a98c9486970d341a58ab0924b113c84d49239d26117474f449385ca0df2173c2e709260ba2490d0c71fc6092c754491f9df6115c7fe491d871231623dfc4570f7d246e48d8e2f089e38da48dc45d08a23b2248ccbd1044230c248bc09904f524565b08a4127162e2a0f3c1e7097d21d643a86b492272e149928b6492232e045af490f81361112486d12322e123f647e8a3091eb23d45d740bb82c602ea485c1ef079d24261cb8b78920f183c5fd434986920d5c08849058712368a481c65f0d6924060f5920091ff05040a1802a87af0f5ca1b48fd94860e8c50743e782aa0f9a47dcb9d07462b221f3c17307ce1bca120ce551c9e3a8211dc23b048e09047d8423b9caa08ec73548df91be23e647b8fe5048e3ab247bc249049a39521e4c6bf079123d6520813115a923ce7ea90a504963a62478c8f117160d5452048f186ae0d6c51848ef848e08ec73948ed843e08cc475c00b234923a69b58eef229d22d645a8a7f06ae2a4a473c00d037a06fc02283dc8313062427048e3850239f2470c387073e2bfa1bcd41128090bbe1bc812505dd237e7488fd10496420a46ecf231fa20a0481d48db81b24a9246cce9b2152092c7eb48d784423dfa469c3591e39135604984d48a5f14f4297489f913e2f2a1a7c34f11a60d241a88a8891a7)) (q (ReplayFast.packedGroup 6 0x16841334e05807646548cb4509a91651142ac8fed0a12519a6efd173239d36e60408ad89b5b126c2ab4c6d82465132592c50724f10b5616a857b059516ae7a88ddf1e410976372855f08fa176c4a085d92706097423c42d598da146c2bd855f1b5a187c33f800d059e0b241ae82d5098221d42d585a9164936b62bd85da98db15ec63682ce9b470c8c1194c5390aa150a471ce2518a60a2c4714da183da029c0d1483fa24620fa6cacb1901b22b6a464c8c9219d325e1448c969237246c125931a9b23163468545b382a607ac35e927684ef16cc13b42398d6a0c8c11c495b9b2249ac4ad4d919f0a3cc40cd90c49af3114c86e4b3b89e2340c59d4d738cee1a4c9c04531a91a4cc218ed11b0a623d5a176c31d05d933ce9b5816505db0bb40f449d9977633cc2e08cf090db21b44ec4b8d95a613e45d644af895e467a484c909171933266c58bfa993746bc9c794a88f7f3b5c7598ece8a631efc804441d8a6210723dfc7bf2211196632c931a9237246c64d4b6b9992162c66344cb96d64f1c26548278492091c75c41d5813207542d98826929b2534591858b164134c62c4864c95af3ddc819849f205d254ea10895294bf52648b6437b83aa0dec4584981a11e0d047c048d98522395243bca5f11b11ea66518b930b8632f22eec52b0f510dd6159887685db02641ba85dd05d91ab659984be8d4f1a9c35648d184fe0a3482940bf88b202fa43cc8d10b1e2b5a00fce59003e0a0443c42fb926e0bec4c0490f89ae243a457c8af1e823d7c22c8f5a915f22bc879845b223922be22f845d21dd207e1458840804b22bc0128423103d34667ad900d223a1efc88649618b123fc24a7c961129d20e61488efc86e71b641b988389a1b0a0c821444589b6111264bcc971e6532fe2278f969183113c4604c9f88b2113c7cc4c9b9d763ac422b8e2a85970ef4165496392c6113422d8f088193032c02480c8992f38a41228f04991742d450b4c77893a422a40ec6b70ce50df61be8e05103924c6718824b1df519a61198ff70cd224c2636cd710d0e4bc252fca5f1dae092472f4c6b8ee244cc0a3932897031afc9d0436b801a0daa4bec20d12f9278e2e789e28f7f0a3c3df4acb95962e02618c05f186110462f6841092070ef448149718d7650ea433c29d1b8d213606089709003083442643e5868e0f92107c6bd041d169e2ad88008ad3024c2b4446388c6169a301c1f30c0514e6171886706620b5429c417186b605c2630c8e1033e067476f4c53a82a395226ec3bd07a60af426e4b4787ba06f2565c399071a0e9c62948e19efa42040cd8f2291bb2384565410391ba0a2c08149c7814e271a1e1c5ab168e487a165c3c3059531769808360892b04a424a849926d60ac40914a318b56487c9ba8a31168d316e0248ded029101a6894912f00d206f229bc5370c7a4e22130c21f0016098262ccc5911b12cce3518b3298b32c1c22d89bc989f2214053817c8bf31af42fc4c4d847e39c2624cf6b1f46092c7234c4787021d7a620c4ef19dd30c615a82308c97192c1b04929895e12b44944c2b8c66054c9a34c2980ba11ca613c1fb036d254e65e858b197d251e16f894706fd096e33f868327cd06ae0a1825b03550dae1b5895296373ba40cd819f1f0d13ae2758b17194613bc65344eb89d632ec2798b1a89d713ac27c8b1e983700d401f8e38927f24fc4b5855f22a24f5c23c4b05817a030c015497d8cfe1a0c30f897c94fb087c0058a7c81f7447c07d8b048b6316c4314495383c2076c0db491d812e4a9a32bc657123a306c4a944e78d7a162c273864898370da41cb8656982f31e466683a31641304e11f8e3a8b7b0be483840e581ca16f25facbf516160e3c6244c019e7e3b8424e8f3a91ab4ef423e47e3a3864af22bdcbaf0fc615ec97883668af7157c3f18629067217440068367077a0af441e942b06c6157c986857b09811f8e5d787e325e223525d7c6871ae123566b8800d05321a1c33f861f0d06005c9de88eb175d1f8e006851b0fc60ef416184c11ae2157c2e8867f0c3e300423e47e3801a0d942af930d09824dac2bd87e31ddd104620888d498030c5443a497d91d6005a2bdc55f26d6453c30892b1002e17442bd897c96274bb45894811802220425afd36b16be453a5f9d2bd254e1fa43b84baf975e11f25f7c64b06c908d61e6823511012fa60cc8f5a97c73fc443d4bc5898203a423e47a7a3623ee43d39404975f11ec5cfc343059917267668e8d1d563a0c2e48ec4973b419c82790e50b92437a5a4c4f709f213ac5a4491d923a31f23d6c3ef00ee01c43d64b8b85760b3259ccb3927992de62c58b3893e72a3c03889f28c330e0c094837f06fa18649a44b6f8b1617f25b5d0ef1eb611448864b618b16429a270c18509c10bbe68682ee89bb3bbc11988831fee15fc0ef81e109ba12fa5afc1290706200a177c23311060bbc4754b25964a11f25a2c0a701e52d0e1108f0e967347442fe4b338d521abc3588874824b04941754b2586860f348a2481b90364a5a58ace21049a3bf2580c357144d03260d780c8904b08cc4758661043e002c1198231110623ac00c801b10492ac68c78ebb08be38aa52fc247049a4032470c8e116862c2a47dc06103d21fb4072802a90c715d48b24617823a185a42ac8551e95217e42f8b01142d217e1cf885e9077) (ReplayFast.packedGroup 6 0x20ac63f83c1066e208c63780dd0be21b0c1a586b4890715ec46e43bfa34210541c28afb27be0efc60e44158d7a2dea1dfc385234207ac1df932b16f50efe6388385066e208c1bc8afb026218848d081eb16f624e435e8d59190645b478592d123723e0a1c2cb3114362c2c1ac81f316f61b041e7875b0fbe0e1434c88910b122c5a1c2cb0b16f6286c1ac81f3162e162414d437b80ee07cc360858d16fa16c21bccbf506f22bfc1c28aec86f30e241cd8bec86970cdc411865f190a2c2c3408afb09de24e423d89e718de166403a80811dad0cde19b93c116150cde1d1948086633afc1239096865f13cc241432b80861512173c09323790b4e39182648597200c8a782e684bf070435a425da3ae19ea117c32b225e0cc20f3c8ef2231078e41d81e30696249a0f1c11106b22fda08cc297171500ae34286810c1e23ca009c0130a1600ac0df40e99532328c67089fb06f2320206ec9e7178e32246438541150100ae06e800d0056004c95c851d0d86142c08c80e922c24e4406181bb0ad207841ee84790826130208cc02b0a161a9a074c50b0056476c06e801328f21b0c2b492b90a3a06ec0f0847908f64354893876f0d12196c917837b030637b490a849903c60d0c97d86210ab64b2c07481191742337c604936119c104660bf80cd017204641818b6681d303a40668119138621e43df40e99ed2252c49b80e916c9078e06e847b059106062ae91b882ff3e4c64f8f8f08a63e2a08cc0b911a23f2413f828d089a416207fc5110a1e339206ec0dd08f903a6467923b04fe417a06ec0130a16041c0df402b8a16004c0df810708fa007e009850b037e0a7400992b90a3a142c0dd81e303c206fc23d825d00264ae428e850b0b5244ac0dd40138026007c2d4912b25721474285802b1b2d01a625781e88057004c00f847b020e2fca00fd2b900261474285801f08f645e408381bc803f004c95c851d0d86142ca5786a70d1248bc579865d225606f2009c01300d20a7495c801300d202f40d480490056007c28e86c30a164e443538689245e1774483860f0cc24b5419780dd048609849b882b1228d03760098069018200ac96e40698056004c00f92b90a3a1b0c2859239037a078c0c0817f00d24e44602890726260a7c13d80c98556090a034c01325723cd4285851d253600ac00f80691a7644bc47384c10a12090a034c0130ba6174479a850b257214740de929b03c644bc00686c300d2003c2608b33097e11cc4d84069a572142c28e81bd02fe0524015c013001a3cd495c851d0a16050c94d802b225e2d1c06485d10ba603744be806881bb4ae402e86ad098101a62e985d10a164ae428e81bd03c600345a386c300d213040748b33082a11f415f825e8193004c28592b90a3a00ac0de8181001a050c5a39239003e1b0c34486210cba033c14f827b045e45f4047c599048500ae00992b90a3a142c9998143001a03040d480bd14fa00ac14e86a705a62f12034c00d00d1007e18592b90a3a142c00f81bd009215ec353922f0bba052489d8119228e0d8c19982b11219007e361850b03be078c0c081a9030615ec9c8922f0c2e301414f836304f60aac1994013803e023c06481070a16004c1b340c98192077c00f92b90a3a142c62d81bc8193007c4d992b9011e007c40880c9180a09e462d91cd066a04aca4186d9171e28d44e28ba527ba1bec5d187e51a6103261df80c92471023e047801f136502ee08c8834811f532c00f92b9239a3cd4361850b0d12476c353929b0cc2197430b84c122da204419b827901fe24944598912803f007c26092b8803f0c2c95c8f350a3a142c999929b001a050c8e694cb059611ec06e84c30bb21acc4a08fed003e1ac40f3401f8176496c0f4808f0302042c96c84c90b8e007c61144c981fe028c2648b8f18aa0e1c63740bb801a02ea359c00d25721474285922f0d4e12fc05dc0bb225d176695c851d0a164ccc00680dd0d8612c425985d90d121a9c31081e9019e10541ee45d99aea1762165c50b0ca24ae400681430a3a4ccc23e80e508f212cc2098b4705960322328c6af0d6617648ed44c38afa453a092c3d102490f0e4e38ba0836f28c417683c2809f050c02740ffa0f641f484084c320f101360ef81f9077a01340db80ff0ca101360ef81f9077a013460a481789a24cfa38fc9610cf5106e20d8a0e8b630d541e7441b95a616c4560841b15a22b2440b8ad48a8303542f285408b6316c456381f308362b44569835510f61d6c37b8ac90b7b0554a1145b18b622b4c56a841b259a2b422d8c2c11359106e56a8ac9083616c44d68379158e080456983bd135a01cc34c85890e0617942f18ac515822b3407580810b320d6c38f8e9d043e0d7467983428b632b4c2c485e5158216c41608ac68b630d645f1441b95a64efc3e887df101a2b4a1bcc1f100e61afc1ac943524f90c162d4940a8027004c0fe83bd060a25e2026c013298e07f41de804c860b44a4041404d81fa451a009c2c100260f4c00783bd08f6106c295830b0b61004e23d85990586011402482c1009a0044007801319360d7418285bd0a8650141bc829124aa3eba2dec2c300920b04008800f253e45c44a086d8860b21e41eb90c720123d0c18285bd16c5326e11883d6802713041e980490582004c1de8e2306ba453c04187e91935388e185836284cf))))) (q (q (q (ReplayFast.packedGroup 6 0x10a20a8d1cf085605445d28a4100ee38d49a784510ac23ae20a8cfab07fe118406c892f27921f443e6821f044245d48e582570efa28bc51d949f16bd03f606d858d00dd036e07e847b00de036c217894b058621e40a882c10b1627845e881eb03fa044410983a5025e471c39787310e561bdc380879322ea06947bf81c9048a05aa0fec0db00de0b0c43c81070216252c2e1815108f610bc05682c10b162f441978b6b01fa1b1c0fe85db282e141432f835d11da246418292af12c63c320fec6cd1e5d03f60a882c301b621e4083810b129602b403785c3066a505c2ed824d1c6d036e03786c7020e042c2cc847b05820b0c07e80db066a17ea07ec0fd19422e3c5e58cab125e0a1c3e640fd8236170c2158b9b17222d446ef892e81b70544037810701fa166423d82c1058607f41de85fd0fa21f5c3e687470fbe1e4c8ba80db052a2e6c5c88b510d7a50cc3ff91ef1f563dfc5ca8b71172e0ffc10f8165229e1244a4f936b03d24d241654295815a3d7c1628f331e3609fc77e40db9942036c5c78bcb1ebe48c48e54151820e1664161829512962c5c06d8b8f0026202c0a8429580de11ec16082c3052a004c58c841b1646253456d8a191b2a170c35e8b6f06b623949e187d10fae2bd410f87df0f2650cc8f791cf1f562c7458f842b07fe453ca4f936b0c3a139214ac06f020e042c2cc847b05820b0c2ed880b0b8e0a5420d894d15b636542da93c3047a404214ac06f0b8e0b0c083880b0bb6166423d82c103fa0a5421785e30bfe1f5c3c9847f0b162f4223fd1ef239e2dac2158507030a412c3f8442f8b1632da14ac5fd0fae1e4c3f4815117224dbc5a84151a19e03c67af828b202101be083810b0b3211ec16082c30f7e124c6548b99196a01bc0a88b210026176c4058f5f0fd203c4867415185862e6436382c103fa064c0568f33074a0eac6018ccd28de30bc4128b4280df0b0c160810b020e16643df847b092632d406c85e70a26332c5488b99128a250c65483bb092e01bc12582450552499439c873d0e6e1cec215842f085a1e8c3a387930e5a331c9368fab185e138459081eb052a333428284e5255a05dc23f870924ea054429b44e18d8e07f40098507164a061427084010bb6520c29d81b8892f2e6465484971642004c2ed880b1c6e1fa475780f1998e0a14078449385860b0408581070b32124c5db8abb19e201dc2d8880f129a125e056895309f2125a407c2c30582042c083859909262aec03b85b119e2004c2ed8bbb1a16254c27b928e8b6333c45db85b51c6a176c05680131695124e16181070b32124c2c78a9f147e203c0568a250026176c2d882a507d64abc879480f953e200c0098a25054a13e49288f569007176c2d88f5e89271664083810b058603bc2c780771c6a3b4c28a8ed71d5a124c0cf8edb058a176c7428013050a106a3dfcb59179e2f545278bdf0b1e01dc71a85b5015a176c0098ae28e6b01dc71a87351db61e2675682c5050a3a123bec7df10191cd61488eac850f45d47bf91cb043e0a1c64b45b59db64d3c71a85b505222322391c58d0b863b6a366c35d0b320dca359c5e50551180635e86008d171a2c40a45a5844e033c2d286888cfb025c07284468237046c22b86b10cfa14547ab46b18236113c90a867d0a2a43aa05dc0bb26f1017e083805e8cfb046c22b844f08a643bc90a8f5a8237046c7a6845f221a1454884411ba212485487084590a2a443205dc11b017635f22ecc1070cf916c643692608a7307cc2d844958d6220fa249c45f0bb10cae080832a830f061c2494445813611121e0c1af18ca203a108c2110a7108d61e08494841b083411a46ada91224fa353c347112d03ee63280fa8c2f217c47e45d9852225620c7c507031d171e35e86b9199d14f60f581ed03de26621c6cc6111c23cac0cc8f80858b0a642af92a8843715ec1c682c501b631bc13e829d0532252c655859906ae40fc3c48fd91e5a4244043839b043638121c6c0db18de32a43608013162e07bc19d875d0fa616e44a585fc858b174c1fc40db81b602040db88930bb62e3c06d85c7058a004c62942c5836e2e3c06d85c705920aac29e41b78af6462a06dc2c303fa0ef45c785db0e6a2504a0b82c1112617645ff82c524aa036c0db42c5858a0e941c68b17246631522eccca905822f2c2f29417066a2a341ae8cab129630b444f82330c66054c7dd902704fe4f8a162c2c50b8f09f42a2453da882238a162c27d1126252c59b4105858a133c29e94a5093204140914569853a151200fc5db08fa007c42a455d8026176a2a2c5db0026219a29bc0530d9a2ef2284c4571f2d13264ed843b00ae0164425405f843e002c1d7805f00c6212a25fc30b010612be009833889071844257441590a227321dfd0750a2a41ca12dc55f04b50de649e89db26f2016402b877c86972b2c1a58bfd16da0e1c5f8434b8cd624441ca83a117d50a06140828f051a3c12140d02905163c4201cc0390502307a171c2e30a6d059e0b393ac866f1aa435188eb1b4503761c2833707120374540433794ee03761df8365070a03741c483bf23420cd462a841500ee52440988afa81bb0de41df91a1082a0f048be8335070a07ac19b88231272120c06e810d18de166403b91551906190c36182230d6a321457d84ef0d023b5a06ed1a116f6279c9668c830c86) (q (ReplayFast.packedGroup 6 0x9d613a851308f631fa13acc6f038e074c91a89e683ef07dc1ad8a6e83ef09d455040af821600943ed8025015d0606867907720bd02be1a780131ae207dc0838181057e1e8c14f80af08fe060ca228916815f041c0c0829f066a0afc1718013015e060c48b852d0c4502be19a81f7020e1e8c0c082bf001a0a7c46f82f11dde03bc0c9873b106a4c5c47f852b07f6021404e8ff30cb202bc72c9400815f091c12480af1c6906063d1810707c20cd400985db0f52060445188f08f530cd456c85150b32255c63888b50b1a22ba3d1c335011d1c8e54a835518f91c7e085855925261b0c8ae8fed2652197c385471da13e14d484f8865103d04e601e813904391bb60fa86ec8cc7462c1664539917e169c3d18f42878f0e942da438797b62f345ee8387179214e48c581c5139e0d741e34539979a16645ee8589095e2f340e289cf00ea2b840408ed31d5a020c28a8e4b033a3b5a1e3cbc10e06292a1c3c1c5139e2f345ee83570e3d071639181c514962f6c1aa887b0eba1f4c5e6893508f62f620e2c2bf0a721c8c776847b070e0f1c0f981ef0cc6287c3ec80130ec2071455943c7878e4f343ae87d3126a16344368cd08cc72a3c49a8aa4878f32bc2f187a9114d0e1e5578cbd03e60f1c3ad86f7070e16f467f4387955e07cc1e3875b0e3a1bdc65e8077078a198c0b98c3f029e190c4a9859904a6087c465917d070d0f1e1e38971073e341c0098b3c870f318c1c38eac8a731c8c5d686c1147214e43ae87d3172624d423d8ba690e7180459444438d6a197c221486d8b8617f2391c86d004a2f246498c730b122a0c63980770b322bbc06f8c9303fe11ec0858e9d1da6320428a8365098205940f48723057e2e1a391c723109e15842b484ca90db32541608bdc90d71afc6d882948f7f14743df4583a45e160c2d248678026020a42fc14f03d1212e23e829923162e7a0feca35174a2b0c4e2400b801607f22d2c00b0b49041600581048907002c241483f801625e20b3c00b02cd0de6005837884b7002c12d44c98016132212fc00b04bd205e00588168057002c015483d80162ba220ec00b08390bb600582ec9077002c6794837801631b211cc00b04710dd60058374906b002c4864669801619a2415c00b125106ae00581aa904b002c58948238016526a40fc00b15e52056005884a901f002c47d48038016295a322c00b0c89064600581909003002c4ba4121801604822d6c00b0b59110e00584428fff002c4b347ed801621d23dfc00b106d1e8e00588868f23002c435478d801621fa3c4c00b11051df6005883c8e77002c89147398016200239bc00b0fd9018600580608e6b002c9b4472f80164f9a395c00b224d183e005860e8e17002c98741238016048a384c00b0e151ad600586b483d3002c0f446cd801621ca106c00b10f9068697d820c80d3002c03440f5834203d230ac00b271e185213dc00b275a09ea345c1f1242d19e644d86788cc707cc33146798836241448440bb801602ea33ac1eb26b118760f78a808b27187c2c946018326180454c898314b518060978131181117ee22c92c881c311b40704023801612ac01145b58bf63d942cc85b48bff28d403b8b8e8bf745f471f45b584963e1a2d8c2c7004a0b222cec68b0ce915be1a992668a7b07c48cc9248878726e41e1841a8a6f2f9414f44e5930a0a7a270d23f1dde2282266c11b21e5125e60892fc827b14f481b8c8a801745f42cc800b043e04f412144938b5252d2248c61116b911fe2ce8992885f1a0434288ea88571b0448541a5834a4fd21ded44100ea01dc4ce432f88ae1e6a165c2cb033a066c79942cb97d2432a14ac1ef1b490a1e7d489b4850b0f6c2b74259804a02020fec321110506960d2828d1a1906967ee8fc282a3246c08d40fd8f9a036e8ba87450ffd01be71088d91cc5009623d810702160b04161859900de036c07e815103fa069412c85c30bfa1f5c3e6879322ea0a1403b8aa901b247bc230802521462ae455a85db284a29c43218902850b38d43c4872284b3041c085873515410696037847b0b32036c07e815103fa1794083810b058218043e887d70f9a1de438e87470f2645d40d287ff050a2a5c5878a69276a472c1ff8a9b04ae09648a7861914ed0a16037847b0b32036c07e815103fa179430087cd22ea1f443a387ff0216041c3bc871d034a1f3c3e587d70f261f7c35e86c70586170c14385db10061c8c142802514d62aac2008a5d074e433a012c7cd22ea1f5c3c98fab23960ffc12b8024850b02b450e8a29239e472c7bf8455050a19e4556428780de05442e1810b020e166406d80fd08f607f42f286010fa21de438e81a50f9a45d43eb878b0f260a1c056935b05490a1e0098a1d239e47bc8e5842b14460964282868f142907f6083810b05820b0c14381fd17a6292403b8e350e4602b42ed801315bd0a1e5288bd700ee38d439180ad0bb6004c57241fd820e042c160892f0fa21f5c3bc871d0f16069452385c303fa2844056935b149507f60098a53099a1fa452641a580ee0d6c21484271c6a09541f483ff103d054607e80db00de11ec16082c302a22d4c5ad8a2b16aa24bc03b87d10ef24d8c5ab415181b601bc23d82c302a22eac51b835b27a9054607e80db00de041c0858599058605443c8878d0ef21f348f8892f174a290403b8e3508ba) (ReplayFast.packedGroup 6 0x1a5c28981cd0a2233d459a8c8f154e180c67d443f8106004c5f38811088d089ea24914e81ff16a40af855f016a03fc30890072536136426d800d0fda11bc9d993d70022004c635415f8abe1a0c2ea40ff816a057c23780fe843700343f6415f8b52157c3f185d481ff16a42af847b28e60c142bd800d0d8619fc3be822711d6212a05ac0451bf603fc237846d016a124c0af40b58a2e183c28a80691c16361c6fb8dc1062202d43ce8e150e3252cc5fd415f8a2a385a07fc12b064a086c2e780ff0a26071c348851502be183468a86d9053e2dcc5d58af9146d0c9648794a30a32145c030879081ff37ec07f844b043701fc289851119ea334c1f58cb081ff37ec03f83e90a1e1444236914f04360c9407f83eb19f90c966fd846d229e145421f84d70a32141423d882502c2490c29c421b9bf611b48a7807f00d2143c2888cc3194a10fc28a845d296a385a022d1310612011410d8dfb0a2614441928cb1089714548ab43259bf6143c288846d229e330c2838082843744c496880450612143c288863b002212f4271844b0436330a070c07f00d2117422d8e1a808b038403f83e90c76003c02283090c261c6c5fd85dd0abe527442b40e180fe0fa4070806908ba0c92225cc0508950c969689131064a12f625e80110c7512f61848613023a44c4803864302ca13fc237846d0e6a146c25e44ff888e25942d643258a26143c27180ff19aa086e236914e81c30c2430991311bf644ec0228bfb043614548ab80e0843714547a140b580d201fc01d841f11b102266b78e1b0112382203fd2af00fe01a44328deb043637bc2ad91b91b3a02d46f383250efe1b3c4728de50aea164205acdeb0d3a071c0e986911ba6067c04d8df108be02d222ac5771fd9086e4328deb00fe01a434e81c703a61a4422a8df108be374c0cf80b58ce20a4410d87b50f661b743e280b5246a172a22acde910ca37ac03f80690abe45f4692802f084637942478de708aa51543c287830dba1ecc27f92851b6a4b846e944ff8a1e19ac44d8502891f11b448e884f0f7d10e624e94508167144c21c913f0f821e1436e869d038e074c3488555051e02cc91a879a837322cc6f740978a0e06140fd81b880ff01fc9578d6100d2144c2878511091e13fc6f5819b16322c7c4448b1708f6115422f8de71be210fc2af92930d06197c04b44ffa55e2192247d2af10ca123c9578deb00fe01a4289850f03f606e40c28cb308da329c22a8de6891f4abc6f5807f00d2144c287801303f606e40f081851966329c356845f1be105a6a2a86d702d11236145830325a511160cc8dd8864b1154a2a421b8a1e067c338850280ff01fc8e6821b22fa349210dd1cd1afe08f49888d9c812f11f4009846f0fda2c7203fd1cd012e37bc6bf823f00fe367204bd1cd119101661d680591a6501a604b8d3700d247346a340699a9e01a46aa821b08b2227a188c60b022e123a10dc21b22fa343a10dcd4f0436169c6a980691aaa4b6c12287651a7a44f489f847f07f63524a568d4a843701a404b8d3710ce19ac6aa80971a6e0c2c6a18d391a8a0a342a3870f0e2644fc36583fb0f42352c69f8223253101a604b8d370abe01a41888d710d0e19fc3418d51001a126c6a683250c222d742568d490b4a1ad43858d53083e086c9c143119ae201a42af80971a6e1a1c33f86831aa20034226849b1a9635342d494b7064a1fb42f6844700261dc2034c55f012e34dc18883250c2212b495886870cfe1a0c2468d510d6a003422683151a962474222851d00d1123618880971a6e0c942558d490a1e19ac34380131aa251a427f8d0f11f61eba188c55f012e34dc2878d4d062221b43b28797091a1c6c6a043118abe025c69b8511121a352c2d48515122219fc34187e3001a11bc44087ed0efa1ad412f8c3d226245442bf830b1a8234f41888d429223157c949490d889a227a436c5571a711ec62af945f2131026e2d4825b2605025e4368d51012e354c2d3866b04b63554486850f094200fc2a984590f61025e4368d51012e35249578d470942242a04bcd4f10da354404b849d094235346a38611095644841fe4097812e343c4368d51013624369578d468137109448640979a9e21b46a88511008e351c250809707ee1d943cb94511a9a12ac66d4097808e351c2268d4b12ba11b404b809b0f7d24362898ca3195e11342368d4a9217107c43a91c89213145c35a43c18326140a02cc5130a22512a02bc05900ae0f02483cd2f08b234d2482c6cf11c923f614b8dc6836b06d405d48fba27a11fa264c101099123ce0828e0091e30fec8b3934a91df145470548e78a2a3622472c5130a22277a471c4211c9d022604485130a1e1154a27889291c3385469688dd8496361a46cc8750ae123462898cd0919337bc69288b3849635fa453cdef08463492451d1b91b39227e28a8d509137067c6e948978a2a3802449c50f08aa514a443c51d08e2136c03448838a2a37aa43fc45128aa459c962487d8956038243acf29075921b628a8d4e90cb14546f44835906a344c1268d8c906b09241238d328f53107c1d647a38cce47a232cc03b0ae3154c8ac447f8a261444029842108110fee227945685c70404040402ba88a362c00694610ab62fec2b8802a817f02fc6bc90ec83cf079c87442758d3a1a4413a8c8682db01cc345921102d9))) (q (q (ReplayFast.packedGroup 6 0x1424d849f00120c443cc86cf00890026004806900fe092c6ab407f800e01240da863b1b8501a60038069036a38646e1855b0e3501a628a8d6a801345f40038d11036a34ba002c0050eca44f43cb945100890016287851100125144188848b07be0014293860507ea107c210917d1a22346c699830917f500263cc86cf001201163d488e5000e0114034931102160de46ad4069800e35b46d7805d820219ba022c8e508fe345c9888d33083e0162004c7990d9e239423f890b001234cc9888d16801300fc48587990d9e239400380090047016c6d7400991ca001c02d81c31b66367c2648168800f01a403f8045000e1454044805d001235a424f945112161e643688e150d9e1da447283d91b4e115470b40098046001c28c800911dd0226011846d064a001a02ec0070a2a37da004c4cf294a20da003c0450012001c6b4400980d201fc004845d011211ec02e40898112234202ec06900fe002422e800725e202240744009800e00247098007004616a40af9279011201fc034845b03362ca2004ce17000f0224011806900fe143c05a845b000e00240cd85010f5e1ecc3cb876908720f641fb805d091e026c6fe405d804637fc43e8e108013008c0228d63295a01746ad8d11048a218c6b6400780d201fc22d8023008a02cc0038d6d013635bc1ec80e10ec9001e034807f08b600ec34e86970a26143c0e681c703a2074c288819b0a021ebc3da87b3227244f437886dd0ed211fc47283d90aae482c1f885250a46103c0038009232e02c409f813b01ee1b8c36f86e10dee45d43a7872d24920aa417b830106e209a414940b58112008c022807f00d235ac05a805d1bf2242c70c8169227a1c7c3b283d91c35017628d802308da01742398dcd0f22183c67b865f0c4502d66978d89016a01146b58089004601fc387913d0f2e11fca288df910fa383205ac0b50b32386205ac0451ad601a42468dda811301fc04484a11c26127c70680b51bf203fc70c841f075a1ddc38c804507d201a46c4848d1abd03fe03f80890942384c24f8e0d016a37e430880690ab6169c314825b05e203fc0b487770e321f0c6c4416991ca4c446d54089808a01fc0348d6b1ad2116c24d8d67016a358c0598d6d01121ebc070d13d11ca4c446ad40b590fa008a059c07f0a9e01a401d841f10ea0fca044c04500fe35ac034845b07d2143c2d3866b0a060cfc6af402381660384022806900fe143c0118e031aca066c25085010f661da41fb83d91c0e070c704402381660384022806900fe00eca2a87830f6605a401188f1011202d40e1c25b0b4d02d603f806910fe153c0228e19112635b2011c51d00d202cc0709455227e1d94022807f052235ac24d8d67016a35b42a792db0386344420f80231ac502d605980e10b4e09d412d80b5087d0a4605980e100fe143c250849f1c1a0a4470c85a704ea004c9f58b2c8523147405980e100fe153c96d94b91a5e107c6fc802389564aec23a802284eb146c2ad85a70cbe1cba0b4c04500fe01a47098d690942224a059c04500fe01a428a81691ad2380422894550f061b440598e0b0333127ca2840b380d201fc2289455227e1d9428a85050a2e06640598e14833313442698515008a35a428b851900fe153c96d94b91a5a107c3848df7083a30a41f740b380d201fc2289455227e1d9401d855b107a4f5c70b85710166361a0b4c07f00d205a40cc845108ba2ebc70441998a1e33720b4c51500d201fc01d850f03323804228816904fa33ac5968a750a1609d46774199832614340228515088a16d4034866b0d0e06646b7829107d91116222806887db0114034807f0076144c6b292951add0666022807f00d2144c28780a5014e329c1f68447033235943f58d6e888f144c6f187eb1bad10fe022807f00d235946b7855303850fbe26884b512110cfe02280690332067c6b5427580d201fc01d8e171c0217040b4416d883e387207fc04500fe35bc2508e1a81c301fc034845108b6380a022c04500fe01a4070845108b6225c70140e18d2e143c0e680e11946329c546816d0a0e14140418b1701fe32b20b6c0e10a26328423d89f10a1e329c022807f00d21a3c3f48083162e0bc418580a5231603747278d7a81c3011409585130a2202d4070847b152e334c0b6868f0fd24b44041830b231645b406e827508de30d20b6c51308f6334454b8697039a141c2828b2719b20094301827481c31a740e381d30d2203844ce9235153d038609580b50d2e07340e381d103a605b44fd80e10a0e141404189b7140a03fe1858603231609d2070c51113fa011409581d10d221a3c96887e901060c2c8b6918b13ba09d419f8496816b144c28781c703a2074c66a8a9d08f605b44ff40458256143c0e381d103a602d407f80e107de11ec02289ff153a05b465340458fd202d407f80e107de11b423d804500fe01a4041874d24860bc4185918b28da03746ea8d7b1bc6348c14788e287df03fc21f87e907dd10fe289850f25321b6414f8ba887df03fc21f830b23160114289822328da111c8b683ef154a32342b38c3b08df0cfc6e443ef808a10fca3680ff04460c2c8c5812b0d2e144c0e681c70d220fbc2378b0d1922312c3fc43ef8d2e144c0e681c70d22287455583ef0ff111be05a80ff01c2088c2898cd9016a03fc07086970a2607343018b26888f) (ReplayFast.packedGroup 6 0x3a44e1807514b2084c00f8efc81d3162c76940e18b72162c07780810a8a17f43e8877901c238d416486ef003e109c1ff83052289038607780e100ea14542c58545077a007c2ed8f5b00260b3c50c84f90549038607780810b1601c47308ead0b7215a428a85fd1c6a3b5c3e8828b033e1bdc20d8171025606fa063c019113902fe53e80ba816b23047d940b39c6e38841468e288163247c805403380664fba04dc66106fe0abc35a409382521522044c39b0b6901fe18382ed05d101a636a87a080bb46cc14f405b8962191202cc8eb22e1000600083b880af00042cd40538002450a022c0010e0d010e000869e805b00043dd402b8c3e188418a4023817205fc18180cc80131cec11b400786ea0d92002c5e903961892001c0bf03cd00060008863000500060008d810002000c002802b1bf10016000800700061c946f28041038637fc2ad80051bea184402e94610c5237cc33582f106da0a346ea40058002000c0e18dff000e1c946f284590ab636b43b2879703320c446b1871b1b7d000e00080031bfa008c1258d808007000c011806b1156000c011806b008a00141258022800b145401680050046001c289850f0a2236346c28d89084a002424d8d57009232bc49d8cb91976104c2368188805b000c011802d1b1a09346bb402d8046000c03588ab07c60072002c0050045000e0118003000b4abc0dc40038046001428a84bf000638646b68043005a383a021c4a11b1a008c01a800703321b443b48dad1b3e113470e82e71c0d000e25f8515004600b402180091ad6126c00140438046092c6c2402d89561302011c50f004600b40298d2d1a26010c28a84bf1a5e344425085570ed21ecc280819d1a45014e1718006805b0004003802d1a3e07746e5402d805a20d2021cd2d0002349c28a8d2f000e241c22682e71a5100b60168001008609246c0404383ba001a016c001000e37f40ee8d32804700040038023008e07746f24023800e48546924009893e457c3b140038a1e14443b187650f2e122c188810f1aba186c18d806880030024000800311c1001646e8e148003000400380430012000c0028e0b1c2a35a46c39227061609246e74001804600240018005000e382c70a841f0f52242c3b984a10f0200b400085a31c2e0cac6db400980a61844004800d06263fb429a857312d6057c33f86b4801300240018e1680a7002400280528013000c0028e0b0012042c003843b0216015c49e82f280af042c8ae800d000e010c2ad800307fe20640098d9a8013008c0018d2d001200042a9847f227a1d943d58459000600147058003005b001c4798e128047000c9578de88013000c9578de9000610846964003801202240018023084200b402c8d2907f64c443bf89051a2d00b600380430202457401680c6804702249578de70006070c6f8855b0a2a37ac22994570efe1b3c47288a28007002400380030ad24abc02b400381124abc0118de700b61ddc3b987190f02000ca2b4023800e002403f8089083e1ac470394570efe1b3c4728022811300248be80590b72017403fc07f083e1084699407fa55e229a02ec0070b4e5114111909e80b3002495780591be234940e184231bdd0166004841f084234cc0e18d3480af05b46f840018a2614442a9844f07f610dc89f84090eca0002029c0070ad23842004c0050012014c8be8d2a80a700140048d85049616647074009a55e002402b8d251afe092c2cc8dee8007001c289850f0b3e114c21e8deb000606d46e98d611afe0c0c02e805280af001c080915d00861844063851d13b624f49bb8708805b004c2d34009a2fa166400482f1005a001c02c87770e3236346f0908d051a15a470e4009801218443144045906a3742016c0090c2245f4314802d008a344c18582491a3d00b63d4913d0eca1d8c125802d1aae1284473402d849600b400380a1036a362422c844d1b1e1ec46c140459a22242c25085151a5d00b6016854f0f52003402b402d800a01fc3ba8773227a1ecc3c08765207a3634022903d0a1e169c0e1866b1b1e154c1fd802d07820222016d03d07e600b46c180070a26024c650847b018d0226651869b0d22128c3cf87e50c8e32aa022c5130a1e00fca5c83f10a4a154c2508435008a070c0038e09020a386a022c007008a381a03fc0070a261444204805122de144c28884070aca459402c4009800e144c288854b0a66156c004805700b21024028916e80af001c89e8765207a1eaca5c8d131aae456ca34805705b1002603f87a9226a002203fc55b0abe001c70e86b108b201160828e188013157c3d487770e3201146c7807f0012382203fc007089a168c70d8dbb036a02446f18d6f12f609f4125876f1a6901163d487770e32001c22784590012380c6c181b51bae3594146897a801314b43088007213e221c8b54005800e48540028009008a3582004c009000a51443cc86cf11ca3674988805b91ca367400385131bde15ac02d8d24801300146f4804500121274441405380a6087202ec5550aa237c40e18dee80a7374c13e828d14ea37c2022c005000e011418887990d9e23946ce805300ba3492029c5130a22014c5de840f1bde15948b24045825636f408e804480d309146ad4045800e00240248149061247346de4009800e48546b04005800e001424f849b001235a40da8e128013)) (q (ReplayFast.packedGroup 6 0xb445c48ba3171a08845ac82c1013627241a08b7e825f1b0c5db8301025e2da420d81eb031651bc5c4829110ba0adc19d84ef0eb62ed437b8356856f4e1c37f418b8cc24d7c9ae88470d6a062c15b4357976e106c09886c3060204bc5b4865f0d6a04341ab4341883605e41a093e086af05c44e4434d868e19d2180c41b0c862dd45db8153068e0c045c482950eb61bdc4808bac8603190c5ba8bb7068e054c20d81eb17462eb45c6813112021a9c37a86f904421bf43138b5905822724038834123e63682097c2f103860bc4041841b025e0c045c4841b004a2e644e480cb010201cc70f834184a602945d141e78a62079a11dcbbb0475079e5d68531176216fc5d040ed81da079a19fc88f070d0cae8c581f9030a12fc0dd43258fde4d048f143199b22333a189cab106250c5603880f2862738cc4468ed8862322fc11b430187360e6420d42b9892a0ae2142c6651061026e362809a8017077c0054207840e0a12179c6a105e506de1aa837a806b199401a40c78d8206da007c00f018d00ce02080328233046416740298052251a17bc3d109b90ae615c880285e71aac40b42ed801a0df214ec82b0d9907960f2848285370a6c7d38f9109363e7a14dd3bb0942403a145c253139602b44dd423b93b22e920c6d3a9028b211c320863d08c5043ea0e89e081a7511c4e940c196922cec5a040af82020a746208ce2813f030c53e81af107d007e546810f1502034c00f8aa310b6051415f8a47015e0e741c583a314b629dc080836f03062134060818d08f62a5c4f1828b013e1f5c0d5879308c22a6a057ca9f01a6051415f8a470bca043c54080af08f62a5a057c58d126a47543ec81010ec202bc9604145821e2a04069814501020b343a4833d0476007c551838b074629dc08081cb83060b7c3fe4145821e034c4ce8a9f150219ec3ab874f028a2a5c0fa801f15461ae41de82cd0b1a49f441480eb0be20a6c0e5821f05761a5412b826b26f629da087c0d3153e007c55186b923160cd415e8a470b1a429c3e887df004e2a82069c01f15462a7c51a858d1542043c06987d10fbe51c4013410f9542007c5518a9f0b822a0463883a1021d034e54f858d003e262c551406d80da034c93e42938526040200fca9f1542162c00f8c711502004c080861d10d61a641c840b38202020c059401f953e007c2c68a8c803f2a8400f82ed057a291c8c58335273e2a7c0d3c6bd16c1007e54f86bd23160cd41ae8a690c66007c1608a4701b61f74324401f80262a7c4ce801f23160d74534810104462a7454c817b09de0404a218a9f133a007c31986bd23160cd436286490fca1f7438080db148e0af451a80cb014a069c1c980f114ee198441142ed94b628d40098101074a064c149c08305250a2e54f847b151a24d454b40b38c0205b2037c0b300de0a3c1458eae85d311b419242e7a67625bc530834d15750b8e0fa81f1150d0b6628a84751e850ad628a8416853b13ec27a8cdc84df0c8415a81e8806b09bc1bf402f806a302c72b802f1de900de9e5803d006d0a4e30085b483cf185424c40ed81da048a0cfc19f0201040e08181e685231afc35e8b88850f18842d24283930e03c6078828d107109d621788be82d319fc0b4423b84760cd498888de84d31454754425b855616c212ac1bf23620402129c0a70152106a10cc5fd14ce2d12070c0e112e5079e7918f1304fe3bc20eec51500d5074e041816c8213020c516891502d901ae035917d1d3101ae03581d3214a04242ca41d38b0a01ac45541d193020d0463b41cda2fa2b620e3c041183500c601f803d0061070e56781b9810616d20dbc6bf0d76342a099c58f026506d608d911c824f049c9bb419b85062bc209fc00f114904ee09f813a8323064411b41998f12061433441898f92364a0b6c16d1ec6092c11e8f8326223dca0b6d17d1c7905a634186b482bf07e491b40ff84421f8434c8318806b00ec01a80411c41038607080ff1431019e2c080670e7105261c68100827f29941ac841882773084628413582aa4d9a08ec6810d0a1ad2080cb31165e04745958101136e4b3450d4101965e0404598811d165618c44a488910fce1d8409a8025161504d6080887b143504060808b30823b2cc458b8b2f0b1204d45858a1b06b2047457b864302ca166403b837b043e232c8be83851d5904d608e8af7162e2cc409a89b7165e040450d85891a621f9c390807704aa094c10f82c3293e106c1098aec826b2cc40808b171662286c59781299a621f9437d86e72492073c5df411d94362cc43198b17068e2cbc2c48703112226dc3f3876110f62c2c08e8b1716620d1c59786330b12224406d87dc823b0b0456e410f8d72043c3ef859d0c921fd434c931e821f1ae43e887f324dd04061ad8a1a81ff04c409b8a5881d3391c8d18eca81c304c409a8aea803f162c2dc80e1003e03a407f8335116a0d5c1ad87db23e21f443ef855f04322a14977916c81ff03bc04085991d3a0b541b340e9803e16e40388075116a29fc0fa8b792799007e0db801e81c303bc00f80e1036e0b32070c01f002603bc2dc858b01c201c403a82870bfa1f643b082bd116a10ac53f40e1803e004c07780810b32162c14e82bd1c6a15ec74e835706b631c40538a16803f1664070858b01de020400f80711da5007e07780e11b7202042c5854505aa) (ReplayFast.packedGroup 6 0xd9c0844087820e042c1a882bf0d5e1ffc15782b3054203bc2a182031f5e021c132880b255e1c9c7a182b523b9089628d8367053a0d9426083070c86089c1994117897e462a060c11705b902be06080ae83a302440e842158aaa08720e8c297135e0b1c13b83d30d69072618d83d107a60bba0e2c0a500f5070e31186850d0210720adc06b0a2a05320aac4870a2a132a0a7c5b510de03720a6ca1322fa31640a68559237212a422d8fd71d3608f4810414d9d26407422a8b068137026c4de414984fa12e20a3c1d102d900c60188f668267284c0a44115864e0c32086c1f100f1020623487d724e501f616a8222808b0114682807d155e222c0418cc922fa04cc65e4045955e011450380711a0a04341a280811a0e1adc03e8b3d03da254c8a9410d808a30fc557829506f102060228aaf052a324c0408c3f02a60114682835b140e01c403e8b3d03da0d049098b4481030d74040407d955e043408a807d00f5045665e8aaf008a281c8c582bd066a0e1c06a868b0dc61f7c68289530c99043664980450529022653682d507a901f6009807d181e011450383410152341c29883a727f21cc43738045140e0c54557407d84fa004c2ed8045140e0d04054853100fa45f455780711c6d01f6022827d00fa14c450380891cc601c45574089842a011413e8ded0a620bc416483410326281c4b4896d231651bc55784bf187e01c4a3c8e4d117634047fa929905563b447648e79022a10c411286ea808b0114683802519261aec55781f3011232f40e283cf00ee1d6c3ab86f70fbe1d3c2de8cff1a0a254c0a681731052193c61f814f0392087c31788cb26d6318c16881c281132abc1ad8d04808b022465e80251926004c59e8aaf03e607141dd86c308f633e406c837b11aa043467f815508c2056c3ca8c3f06de0112086c1c501b2179c361810d155e07cc1dd8d050d7e0df4680865f0d6a12b43218147255a30fc0bb862a86fb071406c85e7021a2abc0f98341077613cc0bd842d247a10cc6128c63175a054c3308c3f028a1ad21bdc1c508f633e406c85e706820eec1508aaf09d2141428a8d0102f610b491e8c2518c6054c0aa8c3f09c233fa044c0251926004c59e8c0f0106222c04443718106222c0b64295852a2cf4503807106aa07d40098d070d760f3c3af86e706e203ca14ac341140e029c14a4371940e0dec1b88cf906aa07d459e80131a0e1aec1e7875b0dee07ec0508071001a0d043f48d0106fa0e2c1ce8c63181e47140c180150256050c072885f0a7d0df60fa86bb079e1d7c3aa84f10caa497422b927f0d910dee50380a706810dc603881f510090a561aa83710c4e1d7414a8d0486e30c54503407981aa01e2040c37105420714040946f059d0dc61b88379a8de324a1b8c3c5155e0b1c009818d167a318c649838906aa16644a990828103020415e8c92810306346318aaf06aa0a840e28a0700262cf4557838900e20204748436f82ee05e49af8c6286db1794369435f853e0b220e0c6ab08ee45043c84169838205a21abcb910e0a2e0a16ac57b06ae0b544d9435986360bba1abc57b058a00941ab89d5058e0d94116822b24d216648be835906da24821acc025058a0d5c4ea855d06b20d941af832302d219e21b6c02506ae0d9416380df03fe13048a7851b05390d7e16288470bb50d66162802506ae27541af832302d214ba1abc6af0ffd0d4e8c5884b059d0d36041883302d90d061a0833506a6462c6404341803e0d4c6408341004a27ea1a0c34d194601dc077808106820d642ae80a106ad0d660778341194601dc07986e70fae0d345d08359002614c21accca323e2337a1abc34d00de2e821a0c081194601dc1a68ba101960f0c1a08e2718120b540374353869a0f1416382a1038a0b3a1a6c353069a320400f835519460afc66f89fb0d8214f40e7846a86a70d34640801f06aa07cc651838719be01962c68064869b007c16189fb057a0e1c6518cdf0a8233821a0c2f1020221cc04183c6865727cc03b807513410c061838338858350141468fae856f2c0450b4291897e057a0e1c38b24f505be8d58ad8827f0afc95583f907fa011c295813e8183340c060409b962a09241238e3480f728fc5d6809b17662edc318807b02de2da41a984a713660ce42408223176905be51f8bad01362ecc4698b890c6201ec09881eb02aa070c253816f09021bec5da87e527022ee48c58223004a0b520e1c35b147d01ee5db809b176628fc0e1841b00f61b1c242407b883601ec09ac507065501ee5da841b026a1b1c2008b7500262ee435b809b1766499c3f287a500f62eb209ac01317721adc04d8bb3147e18c45b4856f0fca1e9409a8bac8387234c5c4418b89fa0e0204dc09b147d04be35b81f100e2062a04dc09b025e1b1c00981c3004a27220e1cbb9176e1adc5cc81f100e6062c5ba84010671062e1a38c2a825f2e240f9809b00262ee45d6812f073a0e2c5b48b7f176e0d646d4863316ea0b7c45083e10b7504be097809b00262ee435d81f306761d643e5875b0fbe2edc1ac8d72825f026c0098bb909ee2e8a04dcbb701362ee420d812f17121f545d6412f8836026c5dc812f16d20ea40e1412fa316026c5dc841b06ba2dd45db93991759026e5d68bb70602106c0f58131025e2dd41a386a7069a1bcc37a86f70e8a1bf43ad9001052a)))) (q (q (q (ReplayFast.packedGroup 6 0x507a028c00705aa3abc72a812f1cfa168445d82051dde0b2429b8ea303920f4c744811106ba08c447680510ca605143878215007a06e20a2c3db227a14a4206840b0c0e056446d8bc2825f002c0884103814216e473e835f05421eda005c2ab066e0b341ae83d107a630c47fb800a81eb0c4c12a40598d020162068c36706ca46342c940cb83f6061428380cb248a06ea065c1bd03764ccc130822e818b11ac1e781cf2411020e0418102804b332c0628c790d7e00945908001008a2a4445a813111a60dc424b816d198a054c617936d25a245b2062c001231500966658a9106b6332c0008a910026333403584c1231631e40f98da9004a18cc1c5839d185e315c9b68c02804b011454883c903e636a43ac86930f9619dc27b8ca880030b5400080c5199a004c11180d118f200948be835d01ea16645cc80cb06e503465488ccb018a33340098b2105aa088c663817b008a13bc09881eb0d86000419a93b91b4a2e041e584970ebe01ec62b81530e02198461781a306164abc8d38ca9028a200443840c5818a04bc63c40c5808a32a427b8a9100020cd40f986bb079e1d6c3ab875922ea1f2c0df81fb1996234c1f280c5198a30bc62b82df02ca060c45085bb24b6087c12b826f01a20a8c5e7412f95220004012835d199627d40978c2e800300042578b20837312fc2da4001980606e41cd8c79074a000403d41b9808a300c09b8193037107060f782a7064a0e8c22b921c837f2c840f986bb0cd60f1460b833b0ebe001c4fa818b195106de003847c832b0b54003835282f3001c16a937282ef0d743c4416782a618d40168609062d05460a8845d014201bc10f8ba3053e095c1558bd5000e280406a82a30e7a1b9c07b81f1003d054622e803f0a9a109496d84050eca1d9c89e86cb04963f04a3182ab1fbe15ac23385cf1fc20cbc06cc27d0b6100fe0b3908322fa3ab401f82d5219e4abc85b845d0117001c1de403fa18e3ccc0b39083242a42dc16a90cf007e116428a90ca807f059c841803f097e16d40459215020a42dc861849f0681022e8658167210612fc2da9215216e014e2508340807f00fc90a90b6807f00fc14b80910ede054201fc0530b6a00fc28a90c680a7059c25f9082807f432c823816721060b54867811b217e377401f84a10f721d943b3913f0d962b9c10584c7098a233c89c808b0aa6167c95a8dc504ce08242f1866d01b21d0c02987d70f9a1e4c8ba874f1f560aa493d8607040d05cea56884082cf45f447c415b8b6a04dc1a040f98e7603e20aac2ab066e07420a8c297000e1b9407c940480d301a43dc40d783ea035a086c8b7056d000607a8151000103d616189f5198e05546668013164232a415e80f509e6029c5e78a9100262c8408686e10dfa4f84022415599960b0c4fa866b057a462c5488bcf066a0554617835d0671055603881f102a60884936874b0df605ca0a8c2c313ea029c654400b801607540f440f584021b1c0bb817902f6315c66386670002462c0ca82b90b3245f4a02400184021b1c0aa800102ee05e462b86670706462c14b82b90b320b5a000c151058627d406a804502aa07b40008c03026e03d2000c2c313ea07b4a378a91185e04c4038800082ab0804363918b057a0b541118ccd072e315c1c1917d28da166414b83590a85054615e8bce802f005c91786c3050d04fe053892a8217001c1664107807631d2081c0e10b6903be1748f4281bf0d0400f8131020101fe2df801e80cb12cc0b3401b84fa0dca003c01b000e16c200dc02500ca31c42cc801b027e019403f801b020e07fc012847b0216255c3ed857d1e860ad42c68155123a213c0f4816509810196032801b020e04fc0ad406580fe006c003802508f6042c00f8065190e01dc2c685991d3901960f9806517aa335c03b80d907ce339c06f91750eae369467840df9efe235c10f8f0b186d01960f9887b0eba1f4c032893517a501fe003802501be252c03f40df81be006c0838025116a056a06fc01b000e009409f82c6810f246c08d911080ff007c5e58c6f06da32a200dc2d5004a0d9c178801b255e2d3428a8599000e041c23d80ef037e16c414f85cf2906252c0808d1905962c6a00dc025020e001c163836705e2166416a847b01de0a7c2e7831d12964abc424400783fe042c08380df0b32001c00d802508f601fc56c85150a360a7426084c30fb6040c16292af029a252c522407f803607fc06f802508f60d9403f84c102ca089203fc10705aa175c003402f8f4e106a003c107057e01ec00d80250b32001c162830513aa4abc10f887902aa021a003d2af08f6006c083810b057e0094003859900fe1454017824280ff07fc15f80df13aa173c56c807f0b3203bc43c8b4d05f60c72003c10b004a4abc0db815115b21a8c354800682a30094083810b057e01ec10f808708f651242cc801b036e2b647a18335170628cc0f98357101605443618442836f0094083810b057e01ec10f80870b3214540178109829a22bc1268312810f007c5c281b7171d00be25f81bf10f2106c45785ff2375006e0ff810b020e0afc012847b0d5e178435286ab06a20acc2f785eb055e1ffc95785f3005e1e440e087370036021c29088130975021e03d948310f2007c3698b84805f0094083810b057e17bc2f58109010e3b748e6802e82130a8410b80130b26) (ReplayFast.packedGroup 6 0x29635e858b06b605c437c86fb0fa61f9453c407d83ee462c03e80130682029461b8c39025230b2052c101026207c4038815302d61bcc8ba874501fe029414c8ceb17aa05ec27782bd038a0a9a052c101026233b45eb817b09de0af405282a6853304c414c42d7849640ba168d2ed104a51d40f442cd8d820eca06bc01f190e322463880d7025231ba15fc6e30dbe1d1c8ba80fe854f30340b542998b160a6214dc6010201070627981c0809f030c02741e585aa07720ecc1d903c90a2633f922c83130a240c4405b80b61ad214cc3470b65084610882a685172a1c53f8a83003e0fac14c8013151616fc27b828b1512162428a829b1ae243c214dd2ab0ac2447214cc28b14fe2a0c00f83eb142e13e428a8a890b124abc2cc90ee8517007c5418a7f07d62a242c492af0b3243aa11cc299068508c60e1810a83c3082c16641dba2fa22aa0e3c2d50399070e16a918a82b708b408540a5851604045d280a50309052e15d810a828f3da40a38249053504ce638813282332a5407dc0710391020e00986c304461a2432e80832532427c224801100421b6414f84eb02960a5420d8b63172604dc7734083a55e004c0ad808301f61fc2041d22b00260464041415ba456004c0e1810117fe04640ad41c3802605fc066859900462bac0ce8977036904660808bff071e3152018c0131b32485468e911f040e1b0c01886810b32145420e8f4301c23122081cc05213d02361ae82bd0461016601884c1000500ce8ed82be8007004c6cc8013040e1b0c16a8223242a187c310830b006201640db8003011a040c400871d08e200ca081c2d5002606dc90a859900620c2c310861f040e000c02c86c308f245140ed85210d0208e41eb4003802611b40e1922b25e2000c1a080dd10b1016601581b680670c8c1ae81188063004c006cd990d86081c2cc800d0d0200c41eb8515001900c602c83750f19005e0e3803300610036081861f05aa1b0c6e388fd0b32005c3448535001a0d7417b8411036d0036183800d0215040e081866105aa0b4400986131a3a371c17582972336078418d82d723b6462408c42d782060b440098d1d0c260bac6e3829707063fd422542d18cc20dfc92988fc8207040c085810300263474963820705a103a6074900505a7092c11e8ad685a352ec1b1936b11d250244818ff48207040c0098d1d258e0af462e41038026371a068c11b2235001e00381028017001c005400d801a034200bc00d002d0526003814881a7001c06942cf800e0d7a166c007069903b600380ec859300342c9416f800e05ba145c00705150b1e00386628587003458241fd800e07f215fc00d0b0500ae006802a8573001c19542b7800e0f0a106c00d041904f6003813c856b003447f42b3801a19f2154c007082904660038118854f003419642a3800e313a0d5c00d0355039600680e4853b001c3d64295800e2152143c007076d09de006880e84df001c3724269800e27da133c007125909560038844849b001c4194241800e2142119c00d0af108be00391fc844f001c4e14225801a0f7210bc0071bd9085600394428417001c4e84209800e2212103c007075d081600390b4819f0034067415d801a0572101c0071341080600389a683ff001c4c741ef800e27020f5c007137d075e003899683ab001c4cf41d1800e26aa0e7c00713c9072600389f8837f001c4cd41bd800e28220ddc00713d106e600389ea8347001c4ee4185800e280a0bbc00713f905ce003899082cf001c4d14159800e26520aac007135105460038a0c828b001c4c64125800e282a083c0071331035e00389e680a7001c4f74051800e2692016d2eb0b5e22c2000c0011d4200b42b08eae805b014471482691d56117c0008ea1239a0952000ce5500a238a42cc88df280a0b5475781510b32237c16a8eaf000250140288e29007e001c0168e7d05560b340e48e8905fa06e2028cea900a21454755405180a616d490a8ea10ad2014475740538b3212fc46f405188b2014a021c007059d00b62a68289014216e412b858d0b0e001c016835f053e0a844548728805b17d469080d70c1217dc30380430e7e182c753858505123954016823f05e20bf402885b50a763a8206bc605000e161405085b904ae3a2446f9405005a0d7c14f831b05e20ac409282ce80a311742a6858d0bea196408387e105a5000672a88df280a0b54757802d00a2000406b82a1055639f40a282d51d5e1edc90a8e28828b0b5475787b71c5200fc2a88ea1008242342cb819b0e2e3a9422c876b097e05cc75583f50b6a127c0828ea681af001c06b8102825f0f440bb410385aa002c1af40d79dde0b547578051000e035c16683d306ba08cc476852b23663a841208459089e3aac26a8ea481af3a8c90a81d680a30b540378155118d000601688df05aa00fc72a940511ee001c0288eef1d4600040eb858f025e48541af40519d5e0a841558e7d0f6e001c03d89d7057a03cc06b8bf8805b00fc2c5811111be00fc47b94051caa154411f858d05aa3abc2fa85f70b0e162c0288007025e22ec00382d51d5e04bc0818e7d0b4234840a28365061e0c6c744815902ce1824303802c82cf12fc2da803d02260b6c10e4159800e1b7c3ab80f3258227b20a2c205000e0af41ae89cb117a2ddc52080f302a61b8c36f86f70e8e059c29f870d007a)) (q (ReplayFast.packedGroup 6 0x860088005001a145400182d5053e002c00dc599008e0f5a00cc0df1891005e0228a39025a080a002c0110c420fe400b80110c3e1884006868102061a1c8c585150d86004c0db872f0056047406f80190c8618fc10d80cf000a23f40d840058026003406f84e9105a1d440be8c2304120a8c09883eb0516133436093ed0b12001409d828511e9006603582f5040e132420e8b08802f003428a85b502da040c34380170032485407f401982da00342da80170a2a040c3438fa5197e3e3200bc0112316004c08080d701ba0e7c19e818d290900462cc92af0026005c070800d0536145400880310032071c17a4019801a14548be80ee802f003428a81c7002200c400b92af0d19005e006851512963e8a008c01102da005c8c58748802f00440b6800d09d2004c00b81112316078449582e700321b041cd8c4727a50066006851500260d240f1892b011e2a249ab92151dc9005e008816d255e462c1a481e326fa0b9a008c00d0a2a004c14d801123164be2008c88b02ee03842c483c500d6078c04783eb21d648547ab400d805e006c00c86c30d120084008865b0c52158c044801300ca366400b8223245e207c10380a10a9617742cc833504fa19ac006802302fe033405c8111043a222c126833f0e2a1af406a87530dda0ec40ce91711ce90036017922b004201940088223002634747fa800d01120cd40808341042a037c00f8293033602946ac92f50d7a33aa010c02f0d861a2432d80110c52158c04480650b32197491582230032006c0098289053e008404e8ff50fe204041a08f6912b614748be827b01ea0d8c19082d28023022401780650b321b0c344865b0cba48ac00c801b00261884164805905120a7c008809d0132025400583fd0fe200cc080895b0f7e1044260408980ca020e185886680cb462c00c810a805f08c400cc01b0032088c2e981b70be208e44be8168803300bc00d81b70be208e42e985d10d8606848a28449003219fc106402f805e1b0c00986890cba019431082c90106022468e80bb061a470411682108113020c14f801a810748ac017918b0036004c94c8297255e1fc4041834101ba31c494d85de81071fc4099406580ca4a6436186890cb618a42b1802f2316006c00982970fe231c405940658d861a2432d86290ac648bc017918b0036004c14f881f069e2494059402f85aa006c15e802f053e01641b3402f80360af436182d5245e4a6414b82ab06ce0c1c185802f0a4220241b2402f85aa16649158013255e520c0a7810112960b2a00dc02f003616c2017d2f10085006e36180130a3a166400d802f02f21a24310861f0cba010ca37918b22fa371c95784bf01ea089c36c8273055a225413c803300ca07a2017c51d0112010a00dc6c3003619840ab922a8037010c32880131b8e166428e86c323160b54433917d04461774957860f01ea034c04182b7003608d47b48213044d006e0c8801b005d020e8c5836323160b548be80131b8e219c95780f50d86194430782230a3a08d404182b901160fac60040d3a3160b548be80131b8e219c95780d301e905de59f8110814b33a467380a502ed066e088838f18bd06261a08189003d064e00f81310d7a4f7c05281a280fb01f40c24189820204c406b80dd0dfe33c40c28c67059905ee8c5804282af157c0db85f104bd052e0e885c10401045607d858f063103ee54a80c50e4651c4062c0fb022a03140ab80250b8e052a0abccc1180e03ec0128157199d052e0e481f1004a0d746678c330b164532062c0fb0392009463e86c10189045607d803a818b07cc06241038d0e295408a85052532529415d82cf0296141402c81028297462c52a81150a0a529494c814a822b142c342868111d605ec16481b7088229543078687023a18848da8189053e081c1178059022a08da0c4c6870d0a1a044758a550c1e05ec31091b51b8e1b6428a91b9255e45f40778b8f052a24c49a1417b980a295408e86850d0223ac28c82d106524cda067c0cf0b6e24ca090c1b3024105c68be800082d70d7400d414d80ea01dc083413f80ee01d40aa40b5816a046c125823f1cde113c736413794423962093c2a9048207ac1c581ee823f0004125803e81ff3b942848fa4811f04fc1054069838609f4021403ba2fa00e601c92af1d2500e601c8e9f0ad201a4093803b00723a7c2af849b25623a5a034ce2700723a7c1f4801303ca3a6c0a6819f000100ee01d8e9b0072079474f403b807600e42b48e9e807700e474f82c50b323a742a78e2724161db436e803b07d213a40a6800125c239ea01cc3e900d2394c01c808e80d3077474d84591ca62334000867101fe01a473d8787011d03fe09b8e5300020a3402481dd1d3611641f4849b01fe01ac74b808f0b32124408f80a304c244dc727413787d2394c09b828d000104de7298e9302da077474d84a1026e17ea07fce930b32090c09384a1093605b40358e9700924e8c30881d9035e489c39580fe826f0c0c000412783ba3a6a01cc5b91246389c0938599043e3a4c01d855313120fcc3b2876d22721b7401c8e7b05560b1a01cc28f04ca00e43c780d50d6607b490641278b72248c71388ad1d26394c0938e7b28c604dc2e5866b0b32028c4618e4e826f3a4c3e3876b207a166405141278076154c0c48afd0336064c178813703a503fe093873b0569) (ReplayFast.packedGroup 6 0x35c01180270b1a10a43bd87790dd21f44410800d0006014c079845f23e1009e00180fb09ee31ca011c0d7001a000c28a8eb70ac24aac43b8ed91dae0cd42df858d018a2a52006c003037232740128075001a3264643804507d613dc8be8a870046145464381b91d6e48548e680971c66029c5884023a55e4a02006c0450372009403a8003193a13b48be8599129e003200cc8af04960c4a00bc0d9006e011c03485990b1e45f400c8017050648540134019808e00dc2c7917d0b3200fc034801922360a344304019806e011c2cc858f242a00fc03480f0802f45f4156804b002e0f4400c80230981006600b8069003245f40b5804a8047001413e883b06c5005e0348019050645f4037804b04fa000c011802d0066005c03985150a3a095487d81268067000c156827d113202ac4628271184e07ec87d81ab0981008e001827d00460d2c016c2450059008e1b0803300461302019c361000a0c7c325402d80d200141408fb080470abc156800504fa317441d83770a3e1ad200cd215012245f402582af04fa010c1e98019005a09e4354802306ba3012011c27d00860f4c307805b004600cc001880680970014121404784fa010c12c918b0b3200dc034827d027e0004019806f051a0064730858d18d200c41ca8059022900de001880722fa00ce03480050b323eba002c005006601a436c403384fa096a002c00504fa010c018835d000609bc188402b861a00c2013c8bb034a1094467803f20be09fc99a4019822e00646e3851502bd008e8c582d50b3204da00cc0190306371a00cc1cd1b8e00c400c81f901f245f425f80030386085c421830728da16647fa80e903ce3eba00cc29103f2070c2dd925922921aac2d8803106ba061c8be802305761cec1798018804722e407580e322d6012c0fe82270911006640a82bb096e20ba00bc01f002a005c03d80a90006176c55e85c5003228946e392248033005c55d807b00062af42e280150152006409a8ab709e21954152881d0fee1e2c23280248033005c55d807b00062af42e2801505c62a1c4b883a10eb21f2c9a98044802f006400b83c5008500662df85c30006290a00bc0170006176c00a801904a6371c1528023145213e47ae4023854a000c2ed80150032094c6e384f71eb9005e00c8015142e000c545861703161fdc20180168033010c01180190b86009c0018b6f0fa21f7c018946f005629ca013c6c7003207e40119169066a043c4c587d10fbe009a011c0190b86005402185b103f200bc33585db0d8e45a409a8ab900460e5453d818300662aa407581e9009a043c2cc8a9300ea3b6a019c6b90b860202011c01500462a4a017c003157d00665208003148616fc5b787cf0f96010c35c8135005e28f432a8672802b000c0e88015006607fc01882bd006e05ca00ac01f0032014400a81450382041a019c00303a2052c10086b9002a05141d5801900a213d492387f50fa62dbc0aa4019800600540a2801f0032371c0ff814b0bb602b410081550b32162c7af40198402000c0e8801902e600540a28031006e041c1d18032806f08040aa946f034e03f40ac403380fe47e200cc0190006074200cc019037e00540a2801f09fa08042df83970e661fd43e991f10401006698481d6802b00c400c801f0402000c0e885bf002a0804a3782bd02aa05640b9858b0bca036c3e685f88033007c10081ff0b86010ca37918b02aa056419a863309cd00560aa82030402007c2df801526a61fcc3fa87df0fa6083c0df4015820e0e2c0eb83a103fe00c4335820103f6007c2df803302e6006401b91c50fd200540a1805101ca01540ea4037803e060c60c8201018600dc07282b303aa01543d18050806f030c01885d9030d0066100866b00620e840ff838b03ae00cc0b985e5003e16fc0fd83b50d72496c00c80c3017a08cc0ae8167031e056431c80510caa015a00cc1fb0716075c92d82010bca0e840ff801f0b7e00c41da86b90cd61fa40288655006e058c0b081670032056201bc1fb238a0ad49e2826d053e25ac11b8194806707ec0c187fd249e072c13582e50d5600cc92d82bb00c64cdc161896b053d00ce07382c306d500c60018338805f162c8c58599066a00fc338939f16dd00ae31983450b162242011c07502e1008622e8e4e8037028406a85e51db60b3c73082570f86461c38a873d22ea1d4c37387cd01ee1d0c0cb83b0803318e402b400d9da6145476b40038006020c00680030a2a004c0b740118d0e0032002c27d02f5000e009800d0a2a0044002801b0a0a024c00c8369060e000c2cc810305aa0bc42748149006e03440588551043a1c3c3a0802100460efc06091128047419422b80c1220500862d58f308033000c2cc810305aa0bc43358341029200dc0108047003100867f9900528fe087438986cb0b9a167c252401ba55e003401083410026040400d80050b32004416a82f10a2a052403d8ba500460374a378192804700fc2c4895080430044002800d0a2a000c08182d5255e0bd200dc011000a003428a800302060b5414f800b00420d0400d82d505e900860088005001a145400182d50206008417a917d001a004c08080210022001428a800305aa0a7c00583070b32141428c84e90d86008c9ce8ff526d6048c0c4801f055a01f4076819305b20092011c00305aa0a7c005859901d1))) (q (q (ReplayFast.packedGroup 5 0x45f4016824b0045004e0bd803106120bc401782bd22fa004c064801d0562206c00f881b22fa00740138a63028e2ebc14f805f046e10bc01e8121058500f62868d1d0c6d007e8be801d079a009c02288690146092400f8750802700bc8be801d04560324170803d00260b0c6b8829e807b45f401788df001e0b7c15e80030cad00de01b823d05ad00de8be940e805f00bc018401b8036092c609402f860e0b1a016ce2b1d76099473f4027a2fa00da011d0f3004e3d0200fc49f1d9d006e7b78f77047a392a00ac58b04d1003e022800f231616648be803d001e005400182d51db6006c15e823a803745f400780150b320b5476d8031002e00f400f8003003605442df8184803745f40078001002a166416a8edb00620d7400b803d003e0f141788003004638d400d802e80473b6c050802d0dbe45d401780d52146008c538402f97c216fc5eb402383e24fdc31686b91889007e092807b157607c415e918b28de2f7c19a8c4302a6088415f8e7700f202840034015801e00f4018801710f2163408782bd23162f7c092946f066a03546218153057e1a2a007c03d006245f4001810b00860034007835500720d9400a858d022a00041d1838b1696072c6344015a2fa00f4006800f06aa00e41b2830f00620b540f98003018e042c15082f10b3220a476d8e61043e007c1aa81f3079e1d6c37b85bd037a0054684401f860e4daa00ac1f306aa20a4369806d04ba15b43e187110451003e006810f002a00bc55d81f5003e008c2df8a27001e2ce201ed17d000600f419a918b0002003400794bd0746043201ec58f00620bc48be8599002e00e416a830b060e3b6c73080011c963a3c2aa803d0226087438a87531da6145476b8671033a0ec426f8138808b01d403b8014806f209c5834033801a2c0c4bf8ff1169d003e021800f12ae099c45a858d22fa1664a55400f801e00c419a917d0fb613040fd94791e1646dc52f92af28f6013c033400f80620cd40a081430fb600cc26081fb0196190c785816514be003c2c0822504ed00ce8e68599006205048be88b500661f6c19a859922fa22d47a1857d08da214c4ab858d12be31c2019c1a9242a06bc16180611e8500b603a80f2801b00340a681cf00e229fa006c00d18f6035c01683eb192900368be800c804716fc10c400d801a1af44a78023025600cc53f88b502e900ce016800d00662a0c5778129037500ce1f580d68047253c2cc8ed3004600341ad803900060c044068bef0fce087c39094948047253c2cc8e4b0066008c4a785990a2a3b5c2508a828067253c2cc8ed2805b45f42cc894f1da6008e8be8022804f1edc8284023801a) (ReplayFast.packedGroup 4 0x76c28a80bf22fa002443b803904863bbc1988023239a009c84687170db6010446f801301360a7c08480b712aa393c2108ec68033004c15087bd05560ac415e8049013e0a1c117820705da021406e811b0302098c82f400b8012004c0154009801601142cc8023001e0024957801a8013010c018835d07a216c415092af001209bc02c8310801300c4007917d003a021c00c810304ea366c97680088037006c010400b808a09f4007800b003e48542cc801ba2fa3ebc01b8e4f14c602d422c84bf1cea006c082849f05a63134767401f801e166413e92af0041002e2cc803100160a7c90a801322fa007c02785bb00b20134016c0bd0095007e00f80450062002c14f9215001e09f419a801322fa081c0468059001a04f4016803328da00d42728619015e00f45ce85c91c9e092c0da404d857a0f441e9835d0331012e085804b06ca0ac40ad81fb0e7100868be8faf0a86008401b404b9f7a042a023c00b07ad01161788030803345f400c401d85e245f46058ff300460874727870f006e44e4005801c805f091c0174039a2fa09241258038807b000c2864011802235c2000d17d00020bfc01c402f85f24182009d2af002500b606383ce80271664009802380d200148be82c08027004c018401fa2fa047a00dd17d0035004e1838012803b)) (q (ReplayFast.packedGroup 3 0x81c046400980160024021810b001a00c4007836503960094a028faf000603ec2df838b18a9002e0188009280a010c085836500160b7c135802903be1ff2004c10b00861ef400480c30059002610f800d066a0814007800927721fea004c001004a093c00a8250800b45f400483d7000a00460008879044e3982004d17d0011002e001800a801300c402380088017000414e897f1cc1002600080310012397414f805900022184012808b023216fc80540098ac60172000c0110b32002c004801300720004017803e801716640058019022e010a00cc0310016008c00491cd004e4234387913922fa237c12180390032) (ReplayFast.packedGroup 2 0xc0078001231622d2000c0250b3200ec00a800080070b542cc8002800300047ec4003806200148be8009001e002c00b801100060af4003812f035a0a441ae83d307a20af402c8198801700c4002917d0012003c00b80110016000e28a8003299a03ea005c2bd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26546 : (runProg 6 (evenMask 217) (s26546,get4 s26546 0) p26546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h112 h120 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R Z7269 u82 82),(R u1 Z3 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4873 u102 102) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1770,(R (R Z5544 u100 100) u106 106),Z1770,Z1770⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6611 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4142,(R Z7639 u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1082,(R (R Z5003 u76 76) u102 102),Z1082,Z1082⟩,⟨Z2084,(R (R Z5718 u102 102) u106 106),Z2084,Z2084⟩,⟨(R u122 Z3209 122),Z6784,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u104 Z392 104),Z4470,Z7794,(R u104 Z392 104)⟩,⟨Z1300,(R Z5131 u106 106),Z1300,Z1300⟩,⟨(R Z2370 u48 48),(R (R Z5844 u106 106) u120 120),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3456,Z6917,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4702 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u94 94),Z5362,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6199 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,Z7114,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,Z7339,(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R Z4915 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1822,(R Z5596 u124 124),Z1822,Z1822⟩,⟨(R u122 Z3009 122),(R Z6714 u82 82),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨Z247,Z4258,Z7674,Z247⟩,⟨Z1129,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1129,Z1129⟩,⟨Z2154,(R (R Z5753 u100 100) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3248 127),(R Z6829 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4516 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5154 u100 100) u120 120),Z1375,Z1375⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5985 u94 94),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3515,(R Z6966 u44 44),Z3515,Z3515⟩⟩,⟨⟨Z692,(R (R Z4744 u76 76) u106 106),Z692,Z692⟩,⟨Z1515,(R (R Z5383 u102 102) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2707 49),Z6262,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3716,(R Z7163 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u76 76),Z7432,(R u1 Z45 1)⟩,⟨(R u20 Z978 20),(R (R Z4950 u76 76) u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1913,(R (R Z5636 u106 106) u124 124),Z1913,Z1913⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z287,Z4314,(R Z7710 u94 94),Z287⟩,⟨(R u88 Z1216 88),Z5073,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R Z5773 u100 100) u106 106),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3273 63),Z6854,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z491,(R Z4572 u100 100),Z491,Z491⟩,⟨Z1401,(R Z5177 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6051,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3553,Z6998,Z3553,Z3553⟩⟩,⟨⟨(R Z723 u94 94),Z4788,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R Z6431 u44 44),Z2768,Z2768⟩,⟨Z3810,(R (R Z7191 u82 82) u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),Z7575,(R u65 Z127 65)⟩,⟨Z1038,(R (R Z4976 u76 76) u120 120),Z1038,Z1038⟩,⟨(R Z1945 u40 40),(R Z5679 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z3154 127),(R Z6761 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4410 u120 120),Z7745,(R u79 Z335 79)⟩,⟨Z1264,(R Z5095 u106 106),Z1264,Z1264⟩,⟨(R Z2343 u111 111),(R (R (R Z5800 u102 102) u106 106) u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3393,Z6891,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z555 79),(R Z4644 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5329,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2573 113),Z6131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,(R Z7037 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),Z4838,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,(R Z6523 u94 94),Z2806,Z2806⟩,⟨Z3861,(R (R Z7240 u82 82) u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R (R Z7284 u44 44) u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4892 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1787,(R (R Z5552 u102 102) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2930 49),Z6623,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4150 u100 100),Z7644,(R u1 Z201 1)⟩,⟨Z1086,(R (R Z5010 u76 76) u124 124),Z1086,Z1086⟩,⟨Z2104,(R (R Z5723 u102 102) u124 124),Z2104,Z2104⟩,⟨(R Z3227 u94 94),(R Z6807 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4480 u102 102),(R Z7809 u44 44),(R u104 Z397 104)⟩,⟨(R u122 Z1324 122),(R Z5138 u100 100),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2384,(R (R Z5860 u120 120) u124 124),Z2384,Z2384⟩,⟨Z3464,Z6924,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),(R Z4728 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5370 u120 120),Z1503,Z1503⟩,⟨Z2664,(R Z6219 u82 82),Z2664,Z2664⟩,⟨Z3675,Z7128,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u102 102),(R Z7351 u94 94),(R u65 Z32 65)⟩,⟨Z943,(R Z4920 u76 76),Z943,Z943⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5605 u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R u122 (R Z3015 u106 106) 122) u124 124),(R Z6720 u94 94),(R (R u122 (R Z3015 u106 106) 122) u124 124),(R (R u122 (R Z3015 u106 106) 122) u124 124)⟩⟩,⟨⟨Z263,(R Z4275 u100 100),Z7682,Z263⟩,⟨(R Z1154 u24 24),(R (R Z5034 u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),(R (R (R Z5758 u100 100) u102 102) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4528 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R (R Z5158 u102 102) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z5999,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3525,(R Z6977 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z702,(R (R Z4749 u76 76) u124 124),Z702,Z702⟩,⟨Z1519,Z5392,Z1519,Z1519⟩,⟨(R u113 Z2732 113),Z6278,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3738,Z7168,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u76 76),(R Z7442 u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z985 20),(R Z4958 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1922 u102 102),(R Z5654 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3093 u58 58),Z6744,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z296 u102 102),Z4326,(R (R Z7725 u44 44) u94 94),(R Z296 u102 102)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5078 u100 100),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2312,(R (R Z5781 u100 100) u124 124),Z2312,Z2312⟩,⟨Z3317,Z6861,Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4584 u100 100) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),Z5186,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2540 113),Z6067,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3577,(R Z7011 u44 44),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R Z5457 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2776,(R Z6451 u94 94),Z2776,Z2776⟩,⟨Z3817,(R Z7198 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4110 u76 76) u120 120),Z7594,Z139⟩,⟨Z1049,(R (R Z4982 u76 76) u102 102),Z1049,Z1049⟩,⟨(R Z2001 u40 40),(R (R Z5705 u120 120) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3175,Z6767,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),Z4424,(R Z7759 u44 44),(R u79 Z344 79)⟩,⟨Z1283,Z5104,Z1283,Z1283⟩,⟨Z2348,(R (R Z5805 u102 102) u124 124),Z2348,Z2348⟩,⟨Z3399,Z6898,Z3399,Z3399⟩⟩,⟨⟨Z579,(R (R Z4661 u106 106) u120 120),Z579,Z579⟩,⟨Z1447,(R Z5337 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6151 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3637,(R Z7047 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4852 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1712,(R Z5519 u124 124),Z1712,Z1712⟩,⟨(R u127 Z2846 127),(R Z6551 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3866,(R Z7248 u82 82),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R Z7290 u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R (R Z5570 u106 106) u124 124),Z1808,Z1808⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6667,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4164 u106 106),Z7649,(R u65 Z226 65)⟩,⟨Z1096,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1096,Z1096⟩,⟨Z2121,Z5731,Z2121,Z2121⟩,⟨(R u63 Z3235 63),(R Z6818 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4490,Z7815,(R u1 Z408 1)⟩,⟨Z1343,(R Z5145 u120 120),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5959,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3489,Z6930,Z3489,Z3489⟩⟩,⟨⟨Z669,(R Z4736 u76 76),Z669,Z669⟩,⟨Z1507,(R Z5374 u100 100),Z1507,Z1507⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),Z6234,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,⟨Z3683,Z7134,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,Z7375,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4941 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1880,(R (R Z5615 u100 100) u124 124),Z1880,Z1880⟩,⟨(R u63 Z3024 63),(R Z6726 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z269,Z4282,(R Z7689 u94 94),Z269⟩,⟨(R u88 Z1161 88),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2223,(R Z5762 u100 100),Z2223,Z2223⟩,⟨(R u127 Z3259 127),Z6840,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z472,(R Z4544 u120 120),Z472,Z472⟩,⟨Z1392,(R (R Z5163 u102 102) u124 124),Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z6018,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3533,(R (R Z6987 u44 44) u94 94),Z3533,Z3533⟩⟩,⟨⟨Z710,Z4756,Z710,Z710⟩,⟨Z1526,(R Z5402 u106 106),Z1526,Z1526⟩,⟨(R u113 Z2743 113),Z6286,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3745,(R (R Z7177 u82 82) u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,(R Z4074 u76 76),Z7450,Z88⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4964 u76 76) u124 124),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1931,(R Z5661 u124 124),Z1931,Z1931⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6749 u82 82),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z300,(R Z4342 u106 106),Z7733,Z300⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨Z2327,(R (R Z5789 u102 102) u106 106),Z2327,Z2327⟩,⟨Z3324,Z6872,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z513 15),(R Z4600 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u20 Z1409 20),(R Z5317 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2545 49),Z6087,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3598,(R Z7022 u44 44),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z737 15),Z4815,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1649 88),(R (R Z5471 u100 100) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2788,Z6483,Z2788,Z2788⟩,⟨Z3828,(R (R Z7227 u82 82) u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4120 u76 76),(R Z7624 u44 44),(R u20 Z158 20)⟩,⟨Z1063,(R (R Z4989 u76 76) u124 124),Z1063,Z1063⟩,⟨(R u104 Z2007 104),(R Z5709 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3197,Z6773,Z3197,Z3197⟩⟩,⟨⟨(R Z374 u24 24),Z4440,Z7764,(R Z374 u24 24)⟩,⟨Z1288,(R Z5113 u124 124),Z1288,Z1288⟩,⟨Z2356,(R (R (R Z5814 u102 102) u120 120) u124 124),Z2356,Z2356⟩,⟨Z3420,(R Z6905 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4668 u106 106) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,(R Z5342 u100 100),Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z6170 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4859 u100 100) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨(R u127 Z2852 127),Z6563,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3875,(R Z7253 u82 82),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,Z7324,(R u65 Z24 65)⟩,⟨(R u20 Z878 20),(R (R Z4911 u76 76) u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1813 u100 100),(R Z5586 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2955 113),Z6691,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4180 u120 120),(R Z7662 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1106 88),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2134 u106 106),(R Z5744 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6824 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4504 u120 120),(R Z7844 u44 44),(R u65 Z434 65)⟩,⟨Z1366,(R Z5149 u100 100),Z1366,Z1366⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5978,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3496,Z6937,Z3496,Z3496⟩⟩,⟨⟨Z688,(R Z4740 u76 76),Z688,Z688⟩,⟨Z1511,(R (R Z5379 u100 100) u120 120),Z1511,Z1511⟩,⟨(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124),(R Z6250 u94 94),(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2698 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3699,Z7148,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4040 u120 120),Z7395,(R u1 Z41 1)⟩,⟨Z969,(R (R Z4945 u76 76) u106 106),Z969,Z969⟩,⟨Z1894,(R (R Z5623 u102 102) u124 124),Z1894,Z1894⟩,⟨(R u63 Z3037 63),(R Z6731 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z273,Z4296,(R Z7695 u94 94),Z273⟩,⟨Z1174,(R (R Z5049 u76 76) u124 124),Z1174,Z1174⟩,⟨(R Z2237 u111 111),(R (R Z5768 u100 100) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3266 63),Z6845,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z480,(R Z4560 u100 100),Z480,Z480⟩,⟨Z1397,(R Z5170 u124 124),Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R Z6035 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,Z6993,Z3539,Z3539⟩⟩,⟨⟨Z719,(R Z4761 u106 106),Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z6338,Z2753,Z2753⟩,⟨Z3763,(R Z7184 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4084 u76 76) u100 100),Z7466,(R u65 Z116 65)⟩,⟨Z1025,(R (R Z4969 u76 76) u100 100),Z1025,Z1025⟩,⟨Z1941,(R Z5671 u100 100),Z1941,Z1941⟩,⟨(R u63 Z3140 63),(R Z6755 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4362 u124 124),Z7739,(R u15 Z320 15)⟩,⟨Z1256,Z5091,Z1256,Z1256⟩,⟨Z2338,(R Z5795 u102 102),Z2338,Z2338⟩,⟨Z3375,Z6879,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4616 u102 102) u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1413,(R Z5324 u120 120),Z1413,Z1413⟩,⟨(R u113 Z2568 113),Z6106,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3615,(R Z7029 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),(R Z4824 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6515 u44 44) u94 94),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3832,(R Z7235 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4134,(R Z7633 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R (R Z4995 u76 76) u106 106),Z1074,Z1074⟩,⟨(R Z2029 u111 111),(R (R Z5714 u100 100) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3201,Z6777,Z3201,Z3201⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4460 u120 120),Z7784,(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,(R Z5125 u124 124),Z1293,Z1293⟩,⟨Z2366,(R (R Z5820 u106 106) u120 120),Z2366,Z2366⟩,⟨Z3436,(R Z6909 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z621 15),(R Z4684 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z5352,Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3654,(R Z7102 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z787 79),(R Z4867 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5539 u120 120),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2880 u40 40),Z6587,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3879,(R Z7262 u82 82),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7270 u82 82),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4874 u102 102) u124 124),Z811,Z811⟩,⟨Z1771,(R (R Z5548 u100 100) u120 120),Z1771,Z1771⟩,⟨(R (R Z2885 u24 24) u40 40),Z6615,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4146,(R Z7640 u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1083,(R (R Z5005 u76 76) u106 106),Z1083,Z1083⟩,⟨Z2089,(R Z5719 u102 102),Z2089,Z2089⟩,⟨(R u122 Z3214 122),Z6789,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u88 Z393 88),Z4472,(R Z7803 u44 44),(R u88 Z393 88)⟩,⟨Z1305,(R Z5135 u120 120),Z1305,Z1305⟩,⟨(R Z2372 u48 48),(R Z5846 u106 106),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3458,Z6920,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),(R Z4704 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u94 94),(R Z5363 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,(R Z6203 u82 82),Z2645,Z2645⟩,⟨Z3666,Z7115,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4008,Z7340,(R u65 Z29 65)⟩,⟨(R u20 Z923 20),(R Z4916 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1828,(R Z5598 u100 100),Z1828,Z1828⟩,⟨(R (R u122 (R Z3012 u106 106) 122) u124 124),Z6715,(R (R u122 (R Z3012 u106 106) 122) u124 124),(R (R u122 (R Z3012 u106 106) 122) u124 124)⟩⟩,⟨⟨Z256,Z4266,(R Z7678 u44 44),Z256⟩,⟨(R Z1150 u24 24),(R (R Z5028 u76 76) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R (R Z5754 u100 100) u102 102) u106 106),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3249 127),(R Z6830 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4518 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z5155 u100 100) u124 124),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z5987 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,(R Z6971 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z693,(R Z4745 u76 76),Z693,Z693⟩,⟨Z1516,(R (R Z5387 u102 102) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2719 49),Z6270,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3719,(R Z7164 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u76 76),(R Z7434 u94 94),(R u65 Z62 65)⟩,⟨(R u20 Z979 20),(R Z4951 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1918 u102 102),(R (R Z5650 u120 120) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3063 127),Z6739,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z290,Z4318,(R Z7720 u94 94),Z290⟩,⟨(R u88 Z1222 88),Z5074,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2300,(R Z5774 u100 100),Z2300,Z2300⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6858 u44 44),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z502,(R (R Z4577 u100 100) u120 120),Z502,Z502⟩,⟨(R u20 Z1402 20),(R Z5180 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2537 113),Z6055,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3557,Z6999,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z727 15),(R Z4789 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5441 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2769,Z6435,Z2769,Z2769⟩,⟨Z3813,(R Z7192 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4096 u76 76) u106 106),(R Z7585 u94 94),(R u65 Z128 65)⟩,⟨Z1044,(R (R Z4977 u76 76) u124 124),Z1044,Z1044⟩,⟨(R Z1948 u40 40),(R (R Z5690 u106 106) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3163 127),(R Z6762 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4413 u124 124),Z7746,(R u79 Z340 79)⟩,⟨Z1265,(R Z5099 u120 120),Z1265,Z1265⟩,⟨(R Z2344 u111 111),(R (R Z5801 u102 102) u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3394,Z6893,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5330 u100 100),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6135,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3620,(R Z7041 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),Z4848,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6527 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3862,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3934 u100 100),(R (R Z7285 u44 44) u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4901 u120 120) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,(R (R Z5557 u102 102) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2932 49),(R Z6655 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4152 u100 100),Z7646,(R u1 Z213 1)⟩,⟨Z1093,(R Z5011 u76 76),Z1093,Z1093⟩,⟨Z2105,(R Z5724 u102 102),Z2105,Z2105⟩,⟨(R u63 Z3232 63),(R Z6813 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4484,(R Z7810 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u122 Z1330 122),(R Z5139 u102 102),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u112 Z2390 112),(R (R Z5872 u120 120) u124 124),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3465,(R Z6927 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R Z4732 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5371 u124 124),Z1504,Z1504⟩,⟨(R u20 Z2665 20),(R Z6222 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3677,Z7129,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,Z7354,(R u65 Z34 65)⟩,⟨Z960,(R Z4937 u76 76),Z960,Z960⟩,⟨Z1871,(R Z5606 u124 124),Z1871,Z1871⟩,⟨(R u122 (R Z3016 u106 106) 122),Z6721,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z265,(R Z4276 u100 100),Z7683,Z265⟩,⟨(R u88 Z1156 88),(R Z5035 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,(R (R (R Z5759 u100 100) u102 102) u124 124),Z2217,Z2217⟩,⟨(R u127 Z3254 127),(R Z6835 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨Z1388,(R Z5159 u102 102),Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z6007,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3527,Z6978,Z3527,Z3527⟩⟩,⟨⟨Z704,(R Z4750 u76 76),Z704,Z704⟩,⟨Z1520,(R Z5395 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2733 113),Z6279,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3739,(R Z7173 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4066 u76 76),Z7444,(R u65 Z68 65)⟩,⟨(R u20 Z986 20),(R (R Z4959 u76 76) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1923,Z5655,Z1923,Z1923⟩,⟨(R (R Z3094 u44 44) u58 58),Z6745,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z297 u102 102),Z4328,(R Z7727 u94 94),(R Z297 u102 102)⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z5079 u102 102),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2318,(R (R (R Z5786 u100 100) u120 120) u124 124),Z2318,Z2318⟩,⟨Z3318,(R Z6869 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u106 106),(R Z4588 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,(R (R Z5190 u120 120) u124 124),Z1406,Z1406⟩,⟨Z2541,Z6071,Z2541,Z2541⟩,⟨Z3578,Z7012,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R Z4797 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5464 u100 100) u102 102),Z1629,Z1629⟩,⟨Z2777,Z6459,Z2777,Z2777⟩,⟨Z3823,(R Z7199 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u76 76) u120 120),Z7595,Z141⟩,⟨Z1051,(R Z4983 u76 76),Z1051,Z1051⟩,⟨(R Z2002 u40 40),(R Z5706 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3177,(R Z6768 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),Z4428,(R Z7760 u44 44),(R u79 Z346 79)⟩,⟨Z1285,(R Z5105 u100 100),Z1285,Z1285⟩,⟨Z2353,(R (R Z5808 u102 102) u120 120),Z2353,Z2353⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩,⟨⟨Z586,(R (R Z4662 u106 106) u120 120),Z586,Z586⟩,⟨Z1452,(R Z5338 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6155,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R (R Z7048 u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z759 15),(R Z4856 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1723,Z5521,Z1723,Z1723⟩,⟨(R u127 Z2847 127),Z6555,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3868,(R Z7249 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,Z7294,(R u65 Z21 65)⟩,⟨(R u20 Z875 20),(R Z4908 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1809,(R Z5575 u124 124),Z1809,Z1809⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6675 u44 44),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z227 65),Z4168,Z7650,(R u65 Z227 65)⟩,⟨(R Z1098 u24 24),(R (R (R Z5019 u76 76) u100 100) u124 124),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2125,(R (R Z5735 u106 106) u120 120),Z2125,Z2125⟩,⟨(R u63 Z3237 63),Z6819,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4492,(R Z7835 u44 44),(R u1 Z414 1)⟩,⟨Z1362,(R Z5146 u124 124),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,Z6934,Z3491,Z3491⟩⟩,⟨⟨Z671,(R Z4737 u76 76),Z671,Z671⟩,⟨Z1508,(R (R Z5375 u100 100) u106 106),Z1508,Z1508⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),Z6242,(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨Z3686,Z7135,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,Z7385,(R u1 Z38 1)⟩,⟨(R Z965 u84 84),(R (R Z4942 u76 76) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1886,(R Z5616 u100 100),Z1886,Z1886⟩,⟨(R u63 Z3025 63),Z6727,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z270,Z4284,(R (R Z7692 u44 44) u94 94),Z270⟩,⟨(R u88 Z1162 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R Z5763 u100 100),Z2224,Z2224⟩,⟨(R u127 Z3261 127),Z6842,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z474,(R Z4548 u124 124),Z474,Z474⟩,⟨Z1393,(R Z5164 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6019,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3534,(R Z6989 u94 94),Z3534,Z3534⟩⟩,⟨⟨Z712,Z4757,Z712,Z712⟩,⟨Z1553,(R Z5405 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2744 113),Z6287,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3746,(R Z7178 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4076 u76 76),Z7451,(R u1 Z92 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4965 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1932,Z5662,Z1932,Z1932⟩,⟨Z3124,(R Z6752 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z305 15),(R Z4344 u106 106),(R Z7736 u44 44),(R u15 Z305 15)⟩,⟨Z1236,(R Z5085 u120 120),Z1236,Z1236⟩,⟨Z2328,(R Z5790 u102 102),Z2328,Z2328⟩,⟨Z3325,(R Z6875 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z518 15),(R Z4604 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,(R Z5318 u102 102),Z1410,Z1410⟩,⟨(R u49 Z2547 49),Z6091,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3602,Z7023,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z739 15),(R Z4816 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1650 88),(R Z5473 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2797,(R Z6495 u94 94),Z2797,Z2797⟩,⟨Z3829,(R Z7228 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z159,Z4126,(R Z7625 u44 44),Z159⟩,⟨Z1070,(R Z4990 u76 76),Z1070,Z1070⟩,⟨(R u104 Z2009 104),(R (R Z5710 u100 100) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3198 u58 58),(R Z6774 u44 44),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4444 u106 106),Z7766,(R (R Z376 u24 24) u40 40)⟩,⟨Z1289,Z5116,Z1289,Z1289⟩,⟨Z2357,(R (R Z5816 u102 102) u124 124),Z2357,Z2357⟩,⟨Z3432,(R (R Z6906 u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z590 u44 44),(R Z4672 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1471,Z5344,Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z6182 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4861 u100 100) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1735,(R Z5532 u100 100),Z1735,Z1735⟩,⟨(R Z2855 u120 120),Z6571,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3876,(R Z7254 u82 82),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,Z7329,(R u65 Z25 65)⟩,⟨(R u20 Z879 20),(R (R Z4912 u76 76) u102 102),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1814 u100 100),Z5587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2956 113),Z6695,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4182 u124 124),Z7663,(R u65 Z238 65)⟩,⟨Z1112,(R (R Z5023 u76 76) u102 102),Z1112,Z1112⟩,⟨Z2141,(R (R Z5750 u120 120) u124 124),Z2141,Z2141⟩,⟨(R u63 Z3242 63),Z6825,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4506 u124 124),(R Z7846 u44 44),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5150 u100 100) u106 106),Z1369,Z1369⟩,⟨(R u112 (R u104 Z2497 104) 112),Z5979,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3500,Z6943,Z3500,Z3500⟩⟩,⟨⟨Z689,(R (R Z4741 u76 76) u100 100),Z689,Z689⟩,⟨Z1512,(R (R Z5380 u100 100) u124 124),Z1512,Z1512⟩,⟨(R (R (R (R Z2699 u84 84) u100 100) u120 120) u124 124),Z6254,(R (R (R (R Z2699 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2699 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z3703,Z7150,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u124 124),(R Z7423 u94 94),(R u1 Z42 1)⟩,⟨(R u20 Z972 20),(R Z4946 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1896,(R Z5625 u106 106),Z1896,Z1896⟩,⟨(R u127 Z3056 127),Z6732,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,(R Z4304 u120 120),(R Z7702 u94 94),Z275⟩,⟨Z1181,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1181,Z1181⟩,⟨(R Z2238 u111 111),(R (R Z5769 u100 100) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3268 63),Z6846,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z481,(R (R Z4562 u100 100) u106 106),Z481,Z481⟩,⟨Z1398,(R Z5173 u106 106),Z1398,Z1398⟩,⟨(R u113 Z2533 113),Z6038,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3540,Z6995,Z3540,Z3540⟩⟩,⟨⟨(R Z720 u94 94),(R Z4766 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5417 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,Z6343,Z2756,Z2756⟩,⟨Z3765,(R Z7185 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4086 u76 76) u102 102),(R Z7481 u44 44),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4970 u76 76) u102 102),Z1031,Z1031⟩,⟨Z1942,(R (R Z5673 u102 102) u106 106),Z1942,Z1942⟩,⟨(R u127 Z3151 127),(R Z6756 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4366,Z7742,(R u79 Z328 79)⟩,⟨Z1259,(R Z5092 u100 100),Z1259,Z1259⟩,⟨Z2339,(R (R Z5796 u102 102) u106 106),Z2339,Z2339⟩,⟨Z3378,Z6881,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),(R Z4620 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),(R Z5325 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6107,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3616,Z7031,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),Z4827,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5491 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6519 u94 94),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3854,(R Z7236 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4136,(R Z7635 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R Z5000 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z5715 u100 100) u124 124),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R Z3202 u58 58),Z6781,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4462 u124 124),(R Z7788 u44 44),(R u88 Z382 88)⟩,⟨Z1294,Z5127,Z1294,Z1294⟩,⟨Z2367,Z5827,Z2367,Z2367⟩,⟨Z3437,(R (R Z6912 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z622 15),(R Z4686 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z5353 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3660,Z7104,Z3660,Z3660⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4869 u102 102) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5540 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2881 u24 24),Z6590,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3880,(R Z7263 u82 82),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R (R Z7278 u44 44) u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1772,(R (R Z5549 u100 100) u124 124),Z1772,Z1772⟩,⟨Z2912,Z6618,Z2912,Z2912⟩⟩,⟨⟨Z194,Z4147,(R Z7641 u94 94),Z194⟩,⟨Z1084,(R Z5006 u76 76),Z1084,Z1084⟩,⟨Z2090,(R Z5720 u102 102),Z2090,Z2090⟩,⟨(R u122 Z3215 122),Z6790,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4476 u100 100),Z7804,(R u104 Z394 104)⟩,⟨Z1317,(R Z5136 u124 124),Z1317,Z1317⟩,⟨(R u112 Z2377 112),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,(R Z6921 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,(R Z5364 u102 102),Z1501,Z1501⟩,⟨Z2647,(R Z6211 u82 82),Z2647,Z2647⟩,⟨Z3670,(R (R Z7123 u44 44) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u100 100),(R (R Z7348 u44 44) u94 94),(R u65 Z30 65)⟩,⟨(R u20 Z925 20),(R (R Z4918 u76 76) u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1834,(R Z5599 u102 102),Z1834,Z1834⟩,⟨(R (R u122 Z3013 122) u124 124),Z6716,(R (R u122 Z3013 122) u124 124),(R (R u122 Z3013 122) u124 124)⟩⟩,⟨⟨Z261,Z4272,(R Z7679 u44 44),Z261⟩,⟨(R Z1151 u24 24),(R (R Z5029 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2204,(R (R Z5755 u100 100) u102 102),Z2204,Z2204⟩,⟨(R u127 Z3250 127),(R Z6831 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4520 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5156 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z5991,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,Z6972,Z3521,Z3521⟩⟩,⟨⟨Z694,(R Z4746 u76 76),Z694,Z694⟩,⟨Z1517,(R (R Z5388 u102 102) u124 124),Z1517,Z1517⟩,⟨(R u113 Z2727 113),(R Z6274 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3722,(R Z7165 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4058 u76 76),(R (R Z7439 u44 44) u94 94),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R Z4952 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1919 u102 102),(R Z5652 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3068 u124 124),Z6742,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z294,Z4322,(R (R Z7723 u44 44) u94 94),Z294⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5075,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2303,(R (R Z5776 u100 100) u120 120),Z2303,Z2303⟩,⟨(R u127 Z3294 127),Z6859,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4579 u100 100) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5184 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2538 113),(R Z6059 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7006,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z728 15),(R Z4790 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R Z5447 u106 106),Z1606,Z1606⟩,⟨Z2773,Z6438,Z2773,Z2773⟩,⟨Z3814,(R Z7193 u82 82),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u76 76),(R Z7592 u44 44),(R u65 Z129 65)⟩,⟨Z1046,(R Z4979 u76 76),Z1046,Z1046⟩,⟨(R Z1950 u40 40),(R Z5692 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3165 127),Z6764,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4415 u124 124),Z7755,(R u79 Z341 79)⟩,⟨Z1267,(R Z5100 u124 124),Z1267,Z1267⟩,⟨(R Z2345 u111 111),(R Z5802 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3395,(R Z6896 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5331 u102 102),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2594,Z6139,Z2594,Z2594⟩,⟨Z3632,(R (R Z7042 u82 82) u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z751 79),(R Z4849 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3863,(R (R Z7245 u82 82) u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3974 u76 76),(R Z7287 u82 82),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4903 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,(R Z5564 u124 124),Z1789,Z1789⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6659,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4156 u102 102),(R Z7647 u44 44),(R u65 Z221 65)⟩,⟨Z1094,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1094,Z1094⟩,⟨Z2108,(R Z5725 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3233 63),Z6814,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4486 u106 106),Z7812,(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5140,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5891,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3467,Z6928,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),(R Z4733 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,⟨(R u20 Z2666 20),(R Z6223 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3680,(R Z7132 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z4024 u106 106),Z7358,Z35⟩,⟨Z961,(R Z4938 u76 76),Z961,Z961⟩,⟨Z1873,(R (R Z5608 u100 100) u102 102),Z1873,Z1873⟩,⟨(R (R u122 (R Z3017 u106 106) 122) u124 124),Z6722,(R (R u122 (R Z3017 u106 106) 122) u124 124),(R (R u122 (R Z3017 u106 106) 122) u124 124)⟩⟩,⟨⟨Z267,(R Z4278 u102 102),Z7685,Z267⟩,⟨(R u88 Z1158 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R (R Z5760 u100 100) u102 102),Z2218,Z2218⟩,⟨(R u127 Z3256 127),(R Z6836 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z470,Z4536,Z470,Z470⟩,⟨Z1389,(R Z5160 u102 102),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z6011 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,Z6979,Z3528,Z3528⟩⟩,⟨⟨Z706,Z4752,Z706,Z706⟩,⟨Z1521,(R (R Z5400 u106 106) u120 120),Z1521,Z1521⟩,⟨(R u113 Z2738 113),Z6282,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3741,(R Z7175 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4070 u76 76),Z7445,(R u65 Z70 65)⟩,⟨(R u20 Z990 20),(R Z4961 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1929,(R Z5656 u106 106),Z1929,Z1929⟩,⟨(R (R Z3095 u44 44) u58 58),Z6746,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4332 u100 100),(R Z7728 u94 94),(R Z298 u102 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z5080,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2319,(R (R Z5787 u100 100) u120 120),Z2319,Z2319⟩,⟨Z3319,Z6870,Z3319,Z3319⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4592 u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,(R Z5191 u120 120),Z1407,Z1407⟩,⟨(R u49 Z2542 49),Z6079,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3579,Z7013,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z734 15),Z4798,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R (R Z5466 u100 100) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2778,(R Z6474 u44 44),Z2778,Z2778⟩,⟨Z3826,(R Z7200 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4114 u76 76) u124 124),Z7608,Z148⟩,⟨Z1057,(R (R Z4984 u76 76) u106 106),Z1057,Z1057⟩,⟨(R u104 Z2004 104),(R Z5707 u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3191,Z6769,Z3191,Z3191⟩⟩,⟨⟨Z349,(R Z4432 u100 100),(R Z7761 u44 44),Z349⟩,⟨Z1286,(R Z5106 u102 102),Z1286,Z1286⟩,⟨Z2354,(R (R Z5809 u102 102) u124 124),Z2354,Z2354⟩,⟨Z3417,(R Z6901 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4663 u106 106) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1454,Z5339,Z1454,Z1454⟩,⟨(R u49 Z2607 49),Z6159,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3641,(R Z7049 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),(R Z4857 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1726,(R Z5523 u102 102),Z1726,Z1726⟩,⟨(R u127 Z2849 127),Z6558,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3873,(R Z7251 u82 82),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R Z7296 u94 94),(R u65 Z22 65)⟩,⟨(R u20 Z876 20),(R Z4909 u76 76),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1811,(R Z5579 u124 124),Z1811,Z1811⟩,⟨(R u113 Z2952 113),(R Z6679 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R Z7655 u44 44),(R u65 Z232 65)⟩,⟨(R Z1102 u24 24),(R (R Z5020 u76 76) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5736 u106 106) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3238 63),Z6820,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4496,Z7837,(R u1 Z415 1)⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨(R u112 (R u104 Z2491 104) 112),Z5966,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3493,(R Z6935 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z679,(R Z4738 u76 76),Z679,Z679⟩,⟨Z1509,(R Z5376 u100 100),Z1509,Z1509⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6243,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3688,Z7142,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R Z7389 u44 44),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z4943 u76 76) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1892,(R Z5617 u102 102),Z1892,Z1892⟩,⟨(R u63 Z3031 63),Z6728,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z271,(R Z4286 u106 106),(R Z7693 u94 94),Z271⟩,⟨Z1167,(R (R Z5045 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2229,(R (R Z5765 u100 100) u120 120),Z2229,Z2229⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6843 u44 44),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z475,Z4552,Z475,Z475⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z6990 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z715,(R Z4758 u100 100),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5409 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z6311,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3749,(R Z7180 u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),Z7458,(R u1 Z104 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4966 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1933,(R (R Z5663 u100 100) u102 102),Z1933,Z1933⟩,⟨(R u63 Z3127 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4346,Z7737,(R u15 Z308 15)⟩,⟨Z1247,(R Z5086 u124 124),Z1247,Z1247⟩,⟨Z2329,(R Z5791 u102 102),Z2329,Z2329⟩,⟨Z3326,(R Z6876 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4610 u102 102) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1411 20),Z5319,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2548 49),Z6095,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3613,(R Z7027 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R Z4819 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1655 u94 94),(R (R Z5478 u102 102) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6499 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3830,(R (R Z7233 u44 44) u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4130,Z7628,(R u20 Z160 20)⟩,⟨Z1071,(R Z4991 u76 76),Z1071,Z1071⟩,⟨(R u104 Z2010 104),(R Z5711 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3199 u58 58),Z6775,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4452,Z7772,(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,(R Z5117 u100 100),Z1290,Z1290⟩,⟨Z2358,(R Z5817 u106 106),Z2358,Z2358⟩,⟨Z3433,(R Z6907 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R Z591 u44 44),Z4674,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1490,(R Z5349 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R Z6186 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3647,(R Z7063 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4865 u100 100) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1736,(R Z5533 u102 102),Z1736,Z1736⟩,⟨Z2860,Z6579,Z2860,Z2860⟩,⟨Z3877,(R Z7255 u82 82),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,Z7333,(R u65 Z26 65)⟩,⟨Z889,(R Z4913 u76 76),Z889,Z889⟩,⟨(R Z1815 u100 100),(R Z5589 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4184 u124 124),Z7665,(R u65 Z239 65)⟩,⟨(R u88 Z1118 88),(R (R Z5024 u76 76) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2143,(R Z5751 u120 120),Z2143,Z2143⟩,⟨(R u63 Z3244 63),Z6826,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4512,Z7849,(R u65 Z440 65)⟩,⟨Z1370,(R Z5151 u100 100),Z1370,Z1370⟩,⟨(R u112 (R u104 Z2498 104) 112),Z5982,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3510,Z6944,Z3510,Z3510⟩⟩,⟨⟨Z690,(R (R Z4742 u76 76) u102 102),Z690,Z690⟩,⟨Z1513,(R Z5381 u100 100),Z1513,Z1513⟩,⟨Z2700,Z6255,Z2700,Z2700⟩,⟨Z3706,Z7159,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4044 u124 124),(R Z7429 u44 44),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z4947 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,(R Z5632 u106 106),Z1897,Z1897⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z281,(R Z4307 u124 124),(R Z7708 u94 94),Z281⟩,⟨(R u88 Z1210 88),(R (R Z5055 u76 76) u120 120),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2240 u111 111),(R (R (R Z5771 u100 100) u106 106) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3269 63),(R Z6851 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z483,(R (R Z4564 u100 100) u106 106),Z483,Z483⟩,⟨(R u20 Z1399 20),(R (R Z5175 u106 106) u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2534 113),Z6039,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R Z6996 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R Z721 u94 94),Z4767,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5418,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2765,Z6411,Z2765,Z2765⟩,⟨Z3773,(R Z7186 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4088 u76 76) u102 102),Z7484,(R u65 Z118 65)⟩,⟨Z1032,(R Z4971 u76 76),Z1032,Z1032⟩,⟨Z1943,(R (R Z5677 u102 102) u120 120),Z1943,Z1943⟩,⟨(R u127 Z3152 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4374,(R Z7743 u44 44),(R u79 Z331 79)⟩,⟨Z1260,(R Z5093 u102 102),Z1260,Z1260⟩,⟨Z2340,(R (R Z5797 u102 102) u106 106),Z2340,Z2340⟩,⟨Z3380,(R Z6884 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,Z5327,Z1421,Z1421⟩,⟨(R u113 Z2570 113),Z6119,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3617,Z7032,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z745 79),(R Z4829 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5492 u106 106) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2804 u102 102),(R Z6521 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3858,(R (R Z7238 u82 82) u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4138,(R Z7637 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z5001 u76 76),Z1076,Z1076⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z5716 u100 100),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3203 u58 58),(R Z6782 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4464 u124 124),Z7791,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R Z5128 u100 100),Z1296,Z1296⟩,⟨Z2368,(R Z5838 u106 106),Z2368,Z2368⟩,⟨Z3452,(R Z6914 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R Z4698 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u94 94),(R Z5354 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,(R Z7107 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z792 79),(R Z4870 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5541,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6591,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3881,(R (R Z7267 u44 44) u82 82),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3915,(R Z7279 u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4886 u106 106) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1786,(R Z5550 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2927 49),Z6619,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4148,Z7643,(R u1 Z200 1)⟩,⟨Z1085,(R (R Z5009 u76 76) u120 120),Z1085,Z1085⟩,⟨Z2096,(R (R Z5722 u102 102) u120 120),Z2096,Z2096⟩,⟨(R u122 Z3220 122),Z6791,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4478 u102 102),(R Z7808 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u122 Z1318 122),Z5137,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u112 Z2378 112),(R (R Z5851 u106 106) u120 120),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,Z6922,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4722 u120 120) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R Z5366 u106 106),Z1502,Z1502⟩,⟨(R u20 Z2654 20),(R (R Z6215 u44 44) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3672,(R Z7125 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u102 102),(R Z7350 u94 94),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),(R (R Z4919 u76 76) u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5601 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R u122 (R Z3014 u106 106) 122) u124 124),Z6719,(R (R u122 (R Z3014 u106 106) 122) u124 124),(R (R u122 (R Z3014 u106 106) 122) u124 124)⟩⟩,⟨⟨Z262,(R Z4274 u100 100),(R Z7680 u44 44),Z262⟩,⟨(R Z1153 u24 24),(R Z5030 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z5756 u100 100) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6833 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5157 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z5995,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,Z6974,Z3524,Z3524⟩⟩,⟨⟨Z695,(R (R Z4748 u76 76) u120 120),Z695,Z695⟩,⟨Z1518,(R Z5390 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2731 113),(R Z6275 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3735,Z7167,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4060 u76 76),(R Z7441 u94 94),(R u65 Z65 65)⟩,⟨(R u20 Z984 20),(R (R Z4957 u76 76) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1920 u102 102),(R Z5653 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6743 u44 44),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z295 u102 102),Z4324,(R (R Z7724 u44 44) u94 94),(R Z295 u102 102)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z5077,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2304,(R (R Z5780 u100 100) u120 120),Z2304,Z2304⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6860,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4580 u100 100) u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z5185 u124 124),Z1404,Z1404⟩,⟨(R u113 Z2539 113),Z6063,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,Z7007,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z730 15),(R Z4792 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R Z5455 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2775,(R Z6450 u94 94),Z2775,Z2775⟩,⟨Z3816,(R (R Z7197 u44 44) u82 82),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4102 u76 76),Z7593,(R u65 Z130 65)⟩,⟨Z1048,(R Z4980 u76 76),Z1048,Z1048⟩,⟨Z1977,(R Z5700 u124 124),Z1977,Z1977⟩,⟨(R u127 Z3166 127),Z6766,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4422,Z7756,(R u79 Z343 79)⟩,⟨Z1282,Z5102,Z1282,Z1282⟩,⟨(R Z2347 u111 111),(R (R Z5804 u102 102) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3397,Z6897,Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R Z4656 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5333 u106 106),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2595 49),Z6147,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3635,(R Z7043 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z752 79),(R Z4850 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6539,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3864,(R (R Z7246 u82 82) u94 94),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u76 76),(R Z7288 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4905 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R (R Z5569 u106 106) u120 120),Z1791,Z1791⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6663,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4160,Z7648,(R u65 Z225 65)⟩,⟨Z1095,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1095,Z1095⟩,⟨Z2109,Z5726,Z2109,Z2109⟩,⟨(R u63 Z3234 63),Z6815,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z406,(R Z4488 u106 106),Z7813,Z406⟩,⟨Z1341,(R Z5141 u106 106),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5955,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3488,Z6929,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),(R Z4735 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R Z5373 u100 100) u102 102),Z1506,Z1506⟩,⟨(R u20 Z2667 20),(R Z6227 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3682,Z7133,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4026,Z7359,(R u1 Z36 1)⟩,⟨Z962,(R Z4939 u76 76),Z962,Z962⟩,⟨Z1875,(R (R Z5614 u100 100) u120 120),Z1875,Z1875⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨Z268,(R Z4280 u102 102),(R Z7688 u94 94),Z268⟩,⟨(R u88 Z1159 88),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2219,(R (R Z5761 u100 100) u106 106),Z2219,Z2219⟩,⟨(R u127 Z3257 127),(R Z6837 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R Z4542 u120 120),Z471,Z471⟩,⟨Z1390,(R (R Z5162 u102 102) u120 120),Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z6015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3530,Z6980,Z3530,Z3530⟩⟩,⟨⟨Z708,Z4754,Z708,Z708⟩,⟨Z1522,(R (R Z5401 u106 106) u124 124),Z1522,Z1522⟩,⟨(R u113 Z2739 113),Z6283,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3742,(R Z7176 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4072 u76 76),Z7449,(R Z87 u82 82)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4963 u76 76) u120 120),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1930,(R Z5660 u120 120),Z1930,Z1930⟩,⟨(R Z3096 u44 44),(R Z6748 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4336 u102 102),(R Z7730 u94 94),(R Z299 u102 102)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z5081 u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2326,(R (R Z5788 u100 100) u124 124),Z2326,Z2326⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩,⟨⟨Z512,(R (R Z4596 u102 102) u106 106),Z512,Z512⟩,⟨(R u20 Z1408 20),(R Z5192 u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2544 49),(R Z6083 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,Z7014,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z735 15),(R Z4806 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R (R Z5470 u100 100) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2779,(R Z6475 u44 44),Z2779,Z2779⟩,⟨Z3827,(R Z7224 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4116 u76 76) u124 124),(R Z7618 u44 44),(R u20 Z155 20)⟩,⟨Z1058,(R (R Z4988 u76 76) u120 120),Z1058,Z1058⟩,⟨(R u104 Z2006 104),(R (R Z5708 u100 100) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3192,Z6771,Z3192,Z3192⟩⟩,⟨⟨Z353,(R Z4436 u102 102),Z7763,Z353⟩,⟨Z1287,(R Z5112 u120 120),Z1287,Z1287⟩,⟨Z2355,(R Z5810 u102 102),Z2355,Z2355⟩,⟨Z3418,(R Z6902 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4664 u106 106) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1455,Z5341,Z1455,Z1455⟩,⟨(R u49 Z2610 49),Z6163,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R Z7050 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),Z4858,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1729,(R Z5530 u124 124),Z1729,Z1729⟩,⟨(R u127 Z2850 127),Z6559,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3874,(R (R Z7252 u44 44) u82 82),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,Z7304,(R u65 Z23 65)⟩,⟨(R u20 Z877 20),(R Z4910 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1812 u100 100),(R (R Z5584 u120 120) u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2953 113),(R Z6683 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4178 u120 120),Z7657,(R u65 Z233 65)⟩,⟨(R u88 Z1105 88),(R (R Z5021 u76 76) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2133 u106 106),(R Z5737 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3239 63),Z6823,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4502 u120 120),Z7838,(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5148 u100 100) u102 102),Z1364,Z1364⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5967,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3495,Z6936,Z3495,Z3495⟩⟩,⟨⟨Z685,(R Z4739 u76 76),Z685,Z685⟩,⟨Z1510,(R Z5377 u100 100),Z1510,Z1510⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6246,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3697,(R Z7147 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4038 u120 120),Z7392,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4944 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R (R Z5622 u102 102) u120 120),Z1893,Z1893⟩,⟨(R u63 Z3036 63),Z6729,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z272,Z4294,(R Z7694 u94 94),Z272⟩,⟨Z1168,(R (R Z5048 u76 76) u120 120),Z1168,Z1168⟩,⟨(R Z2236 u111 111),(R (R Z5766 u100 100) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3265 63),Z6844,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z478,(R (R Z4556 u100 100) u102 102),Z478,Z478⟩,⟨Z1395,(R Z5169 u120 120),Z1395,Z1395⟩,⟨(R u113 Z2531 113),Z6031,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,Z6992,Z3538,Z3538⟩⟩,⟨⟨(R Z718 u94 94),(R Z4759 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5415 u120 120) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z6331 u44 44),Z2750,Z2750⟩,⟨Z3756,(R (R Z7183 u44 44) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4080 u76 76),Z7459,(R u65 Z115 65)⟩,⟨Z1023,(R Z4968 u76 76),Z1023,Z1023⟩,⟨Z1934,(R (R Z5669 u100 100) u120 120),Z1934,Z1934⟩,⟨(R u63 Z3128 63),(R Z6754 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4358 u120 120),Z7738,(R u15 Z309 15)⟩,⟨Z1248,Z5088,Z1248,Z1248⟩,⟨Z2330,(R (R Z5793 u102 102) u120 120),Z2330,Z2330⟩,⟨Z3372,Z6878,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4612 u102 102) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1412 20),(R Z5320 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2551 49),(R Z6103 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,(R Z7028 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),(R Z4823 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R (R Z5479 u102 102) u124 124),Z1659,Z1659⟩,⟨(R Z2801 u120 120),(R Z6503 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3831,(R Z7234 u82 82),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4132,Z7630,(R u20 Z161 20)⟩,⟨Z1072,(R (R Z4993 u76 76) u102 102),Z1072,Z1072⟩,⟨Z2015,(R Z5712 u100 100),Z2015,Z2015⟩,⟨(R Z3200 u58 58),Z6776,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4458 u120 120),(R Z7782 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,(R Z5118 u102 102),Z1291,Z1291⟩,⟨Z2365,(R Z5818 u106 106),Z2365,Z2365⟩,⟨Z3434,(R Z6908 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z618,(R Z4682 u120 120),Z618,Z618⟩,⟨Z1491,(R Z5350 u124 124),Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z6187 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3651,Z7065,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4866 u100 100) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1737,(R Z5535 u106 106),Z1737,Z1737⟩,⟨Z2870,(R Z6583 u44 44),Z2870,Z2870⟩,⟨Z3878,(R (R Z7260 u44 44) u82 82),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R Z7338 u44 44),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4914 u76 76) u106 106),Z917,Z917⟩,⟨Z1821,(R Z5591 u106 106),Z1821,Z1821⟩,⟨(R u122 Z2998 122),Z6713,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z244,Z4254,(R Z7673 u44 44),Z244⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2145,(R Z5752 u124 124),Z2145,Z2145⟩,⟨(R u63 Z3247 63),Z6827,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4514 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5152 u100 100),Z1371,Z1371⟩,⟨(R u112 Z2499 112),Z5983,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3512,Z6961,Z3512,Z3512⟩⟩,⟨⟨Z691,(R Z4743 u76 76),Z691,Z691⟩,⟨Z1514,(R Z5382 u102 102),Z1514,Z1514⟩,⟨(R u49 Z2706 49),Z6258,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3713,Z7160,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,Z7431,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R (R Z4949 u76 76) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1911,(R (R Z5635 u106 106) u120 120),Z1911,Z1911⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,Z4312,(R Z7709 u94 94),Z284⟩,⟨(R u88 Z1211 88),(R (R Z5056 u76 76) u124 124),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2241 u111 111),(R (R (R Z5772 u100 100) u106 106) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3271 63),Z6853,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z484,(R Z4568 u100 100),Z484,Z484⟩,⟨Z1400,(R (R Z5176 u106 106) u124 124),Z1400,Z1400⟩,⟨(R u113 Z2535 113),Z6043,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3543,Z6997,Z3543,Z3543⟩⟩,⟨⟨(R Z722 u94 94),Z4787,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5429 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2767,Z6415,Z2767,Z2767⟩,⟨Z3774,(R Z7190 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4090 u76 76),Z7486,(R u65 Z126 65)⟩,⟨Z1037,(R (R Z4972 u76 76) u106 106),Z1037,Z1037⟩,⟨Z1944,(R (R Z5678 u102 102) u124 124),Z1944,Z1944⟩,⟨(R u127 Z3153 127),(R Z6760 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4384 u100 100),Z7744,(R u79 Z334 79)⟩,⟨Z1262,Z5094,Z1262,Z1262⟩,⟨(R Z2342 u111 111),(R (R (R Z5799 u102 102) u106 106) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3392,Z6889,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z551 79),(R Z4640 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5328,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6127 u94 94),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3618,Z7034,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5506 u120 120) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6522 u94 94),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3860,(R (R Z7239 u82 82) u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4140,(R (R Z7638 u44 44) u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1081,(R (R Z5002 u76 76) u100 100),Z1081,Z1081⟩,⟨Z2083,(R Z5717 u102 102),Z2083,Z2083⟩,⟨(R u122 Z3208 122),Z6783,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u88 Z391 88),Z4468,Z7792,(R u88 Z391 88)⟩,⟨Z1299,(R Z5129 u102 102),Z1299,Z1299⟩,⟨(R Z2369 u48 48),(R (R Z5840 u106 106) u120 120),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3455,(R Z6915 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z645 79),(R Z4700 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u94 94),(R Z5360 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3663,(R Z7113 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4871 u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1765,(R (R Z5542 u100 100) u102 102),Z1765,Z1765⟩,⟨(R (R Z2883 u24 24) u40 40),Z6595,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3882,(R Z7268 u82 82),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26546 ok26546)
