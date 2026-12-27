import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s38740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 76972793987084) (lf 57349)) (node (lf 6715398561535624495238) (lf 783712100156669968) (lf 846777892263657528) (lf 6715398561535624495238)) (node (lf 8486466157489772093634) (lf 8855337969871575646252) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 1004418176631062564) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3178861) (lf 891794097328144404) (lf 5033271307)) (node (lf 103365704237220) (lf 963880277192015888) (lf 990895279363031100) (lf 103365704237220)) (node (lf 114912858300615) (lf 7822320307239519846454) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 1004417078461595704) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 878304192388087836) (lf 7453367401470543560740) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1134992876326354972) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 963880277863219272) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 111057922941002) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117414157133615939732) (lf 109962102112320) (lf 990883184466690086) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 1080956277062369320) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 909804096918732812) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 6789149493632830849036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3244363) (lf 6789149498030877360148) (lf 1597575)) (node (lf 101716168335525) (lf 954855485616750608) (lf 909828285704781880) (lf 101716168335525)) (node (lf 12101532535098123534404) (lf 1135001672419639340) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1876133) (lf 909832139229970470) (lf 1876133) (lf 1876133))) (node (node (lf 3020136461) (lf 3539321) (lf 990873289130475540) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 131948912312336) (lf 8117504248913009967172) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 1080966172667019322) (lf 5436465225) (lf 5436465225)) (node (lf 7986896979) (lf 1004423675799896124) (lf 7986896979) (lf 7986896979))) (node (node (lf 1515671) (lf 1080956280485314600) (lf 7748569349845961801764) (lf 1515671)) (node (lf 9076653869361651925142) (lf 1080949679992864796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 963883576398102606) (lf 14295916741) (lf 14295916741)) (node (lf 16846250171) (lf 990907373118521426) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 136352529055808) (lf 7674755355251759988778) (lf 1564833)) (node (lf 139100905906333) (lf 9150539916047970631720) (lf 139100905906333) (lf 139100905906333)) (node (lf 6241869853) (lf 738671709124853780) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 801717706465624076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3391829) (lf 801722104512135188) (lf 1351813)) (node (lf 129205167055019) (lf 1116987273641295888) (lf 990893080339775544) (lf 129205167055019)) (node (lf 1053955576127045770) (lf 981880382318706734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500509225) (lf 122606955724842) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222795) (lf 107213658325008) (lf 7305676355290286866468) (lf 11745222795)) (node (lf 7583670289) (lf 9297915703657241051164) (lf 936857581392625734) (lf 7583670289)) (node (lf 62128917192777) (lf 1117002666804314176) (lf 62128917192777) (lf 62128917192777)) (node (lf 16711983317) (lf 990899676537126980) (lf 16711983317) (lf 16711983317))) (node (node (lf 12550627475) (lf 1080971124496269356) (lf 7674647266661679644710) (lf 12550627475)) (node (lf 16711622839) (lf 9150359772062875484200) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 1080981565830070358) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606779068) (lf 120953527591004) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4362346513) (lf 113262784675918) (lf 828760195219259442) (lf 4362346513)) (node (lf 581699) (lf 9298275998224501112872) (lf 581699) (lf 581699)) (node (lf 138553297944788) (lf 1004413777510744084) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178789) (lf 846753701665669132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3375457) (lf 846758099712180244) (lf 1630343)) (node (lf 59927477723179) (lf 954863182198259728) (lf 7748542341442337062972) (lf 59927477723179)) (node (lf 7315628113) (lf 9298113871936450363438) (lf 7315628113) (lf 7315628113)) (node (lf 15772246187) (lf 105015306551346) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 117660831105040) (lf 7305739405685070168100) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 9297942725255005323292) (lf 990906274479308880) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 131948912312384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 86322065875085) (lf 900827140072210486) (lf 8117450189224807006246) (lf 86322065875085)) (node (lf 138001394393259) (lf 7896026211044618059816) (lf 138001394393259) (lf 138001394393259)) (node (lf 12691900407449987498056) (lf 666609717040283660) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105535) (lf 8117234002149041668108) (lf 2105535) (lf 2105535))) (node (node (lf 125905692598437) (lf 1080981571400237142) (lf 8117504239017405317170) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 9150422824656682041388) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106390194929471084095537184) (lf 860280998322323492) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424565) (lf 891789699013197836) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 76973062553612) (lf 548869)) (node (lf 8486322024707295297670) (lf 954848888546885648) (lf 7748515317645549535288) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8855364991469339918380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925283) (lf 1004423674189283364) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3408241) (lf 909808495837659156) (lf 11476770955)) (node (lf 1433647) (lf 1117002666804314128) (lf 891820484265033796) (lf 1433647)) (node (lf 114912858267791) (lf 8043735279319965663286) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 1004423675531460664) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 882795693897973796) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 981894676372734024) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 114362027802704) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 116559171977280) (lf 7674647268860702900266) (lf 270363)) (node (lf 4362575901) (lf 7896107275837910876200) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 747674510937079820) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3457357) (lf 747678908983590932) (lf 1335443)) (node (lf 101166412513444) (lf 1080956277062172688) (lf 7748569360841078079544) (lf 101166412513444)) (node (lf 13490512069) (lf 819750793988456494) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 122606687289382) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3391869) (lf 7231871364596804927524) (lf 774704907278172292)) (node (lf 7583686701) (lf 1135039055815114768) (lf 945863680867319876) (lf 7583686701)) (node (lf 53331750412361) (lf 900822186498523194) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056435) (lf 891820484734795844) (lf 2056435) (lf 2056435))) (node (node (lf 1515681) (lf 1135014319756378152) (lf 936838889694953508) (lf 1515681)) (node (lf 4362543159) (lf 9298239962830412316700) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1117005965339394126) (lf 121510330671253) (lf 121510330671253)) (node (lf 68726792364093) (lf 122609640243282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 954873085252239432) (lf 936842187961401386) (lf 1564827)) (node (lf 1135011022429847708) (lf 8855401018067335692328) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555767837) (lf 1004393986301149204) (lf 53332555767837) (lf 53332555767837)) (node (lf 3178773) (lf 7453313345080875483148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 7453313349478921994260) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 95661806960656) (lf 7674728343549600366652) (lf 8633859947400709554314)) (node (lf 6241787979) (lf 1135002771931004974) (lf 6241787979) (lf 6241787979)) (node (lf 108807751456828358694338600) (lf 122606955888682) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892968591) (lf 107214061027344) (lf 765702103854563364) (lf 13892968591)) (node (lf 7583834129) (lf 774704902110019612) (lf 936859780147445834) (lf 7583834129)) (node (lf 132505178595529) (lf 1080977167783411776) (lf 132505178595529) (lf 132505178595529)) (node (lf 138555110080724) (lf 122608700686404) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 14698373275) (lf 107214061174830) (lf 7674674288259443916838) (lf 14698373275)) (node (lf 33539064487979) (lf 7379481348182792060968) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106603593) (lf 1117012562409160794) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056863) (lf 14966161512) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 963886874261880867) (lf 846774593460338738) (lf 303139)) (node (lf 1630403) (lf 7379481350381815316524) (lf 1630403) (lf 1630403)) (node (lf 138553297895580) (lf 105013293285396) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326245) (lf 7305793435686459179020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 7305793440084505690132) (lf 13355901063)) (node (lf 7315234853) (lf 900822184887795728) (lf 909830486070214716) (lf 7315234853)) (node (lf 6241689613) (lf 8855419035764380090414) (lf 6241689613) (lf 6241689613)) (node (lf 110016824881924623630630956) (lf 1004423675128807474) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 13087014928) (lf 8117396144929766834212) (lf 14161436819)) (node (lf 4094058533) (lf 7379535384781250838556) (lf 120953527566424) (lf 4094058533)) (node (lf 133605092925651) (lf 1135039055815114816) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 122608834936902) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 981891933365026870) (lf 891803992664358950) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 837761893963087912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398212635) (lf 860278797688422412) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 6272631652368769122316) (lf 2023663) (lf 2023663))) (node (node (lf 1026915284114751620) (lf 119859854442586) (lf 97863514914866) (lf 1026915284114751620)) (node (lf 43435608825863) (lf 954857684640202796) (lf 43435608825863) (lf 43435608825863)) (node (lf 942181) (lf 1004403882979688484) (lf 942181) (lf 942181)) (node (lf 3473719) (lf 909804096448970764) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 6936714443421567451156) (lf 1106053)) (node (lf 57727112241189) (lf 1134992876326060048) (lf 882806689282687032) (lf 57727112241189)) (node (lf 57729259987013) (lf 8855392013067104190508) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3539315) (lf 936830093601931284) (lf 11476885643)) (node (lf 96218744414351) (lf 1080977167783411728) (lf 7674755369545411149892) (lf 96218744414351)) (node (lf 131405532717199) (lf 1116992771199860790) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 882808887433527356) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1761431) (lf 1116999920441557020) (lf 8117459195324550135844) (lf 1761431)) (node (lf 135802102669491) (lf 7896161312436369653788) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 1135017065582428232) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 1004423677142073424) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 119857706909760) (lf 7674692304856976687146) (lf 221207)) (node (lf 68723839311901) (lf 9298059825442386935848) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817045) (lf 990868890211549196) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 7305676342096147333132) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 765693307761541140) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 819749693805658128) (lf 936849884811231288) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 837765192497971246) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 105014501408806) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3539325) (lf 7748380198661611896868) (lf 774704907278172292)) (node (lf 4362461201) (lf 756690503600504860) (lf 107759388000324) (lf 4362461201)) (node (lf 53331750412305) (lf 1135009369001033786) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 1004413780731969604) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 107213926957100) (lf 90166933520420) (lf 6107144219)) (node (lf 66524816023607) (lf 6862963506918730334248) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 9150548947436481200212) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 12818645080) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 109962102308936) (lf 93465736970282) (lf 1826967)) (node (lf 516151) (lf 8855419032465845207080) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 860290892853379092) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 8117396131735627300876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8117396136133673811988) (lf 1105927)) (node (lf 3020251173) (lf 963865983540641808) (lf 882808888037507132) (lf 3020251173)) (node (lf 7315480645) (lf 900815589428756526) (lf 7315480645) (lf 7315480645)) (node (lf 7449976939) (lf 882810542271004722) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 10939269136) (lf 7305712384087305895972) (lf 1204243)) (node (lf 3959873587) (lf 7895981168451274506268) (lf 111057922883658) (lf 3959873587)) (node (lf 16107839694) (lf 1080980466318344256) (lf 16107839694) (lf 16107839694)) (node (lf 2023543) (lf 1004413780866187334) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 981880387217866798) (lf 828753598149492774) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 8043564134837543878696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526426882121) (lf 1135039055815114848) (lf 66526426882121) (lf 66526426882121)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 116561319559252) (lf 7748515314347014651954) (lf 1351843)) (node (lf 5704851525) (lf 8855220876281263800364) (lf 5704851525) (lf 5704851525)) (node (lf 778327) (lf 1004423673115541524) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 882782498684698636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13490266247) (lf 3195235) (lf 882786896731209748) (lf 13490266247)) (node (lf 33538124849165) (lf 116553870213136) (lf 936852083566051388) (lf 33538124849165)) (node (lf 12249124504285802479628) (lf 9150666020136072118318) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194347) (lf 122607492759602) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704491029) (lf 136352529055760) (lf 7305757420083579682852) (lf 5704491029)) (node (lf 4094107669) (lf 8855274910680699322396) (lf 4094107669) (lf 4094107669)) (node (lf 120410953375891) (lf 8855365006862502707272) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440164409) (lf 111063492919370) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 121506840682637) (lf 102265520652346) (lf 7748569350945473429542) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 8855274917277769089064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1004400582834143244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 7305649320498383061004) (lf 1958079) (lf 1958079))) (node (node (lf 88859811120682653817520134) (lf 131952334995552) (lf 97863783481394) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1080958476085624876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 882795693293994020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 7748569336651822268428) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 7748371182666264117268) (lf 1597573)) (node (lf 3825541157) (lf 837761893560287248) (lf 8117459206319666413624) (lf 3825541157)) (node (lf 48933703852101) (lf 981879283209945132) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1004406082137194534) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3424633) (lf 990873288056700948) (lf 1155085)) (node (lf 855780147877691534) (lf 1080981565829988368) (lf 909834883848290372) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 954865381221597242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 1004418178241675324) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642887) (lf 900827139132686376) (lf 909817290588504100) (lf 14429642887)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672429617172) (lf 7896161339924160348238) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980598971) (lf 114356457824336) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 13087014976) (lf 882798992432857130) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 9150512894450206359592) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241869909) (lf 122604942589964) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 6789203536828359393292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 7674647256766074994708) (lf 4630683653)) (node (lf 102815948431499) (lf 954857684640038928) (lf 990893079266000952) (lf 102815948431499)) (node (lf 120410416439435) (lf 900815587818078254) (lf 120410416439435) (lf 120410416439435)) (node (lf 1108016365720617126) (lf 882810541734133802) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5301739535) (lf 3506559) (lf 747687705345048612) (lf 5301739535)) (node (lf 3020234769) (lf 8043537106642709839900) (lf 7674755370644922777670) (lf 3020234769)) (node (lf 5436416017) (lf 963880277192015936) (lf 5436416017) (lf 5436416017)) (node (lf 16712098005) (lf 1004418178778546244) (lf 16712098005) (lf 16712098005))) (node (node (lf 10537361555) (lf 94568939520044) (lf 90167202086948) (lf 10537361555)) (node (lf 8120639529) (lf 7822194198753371848744) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 1135023662652194900) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598973) (lf 7248535640) (lf 16980598973) (lf 16980598973))) (node (node (lf 1318945) (lf 1135017070347386952) (lf 7674674294856513683506) (lf 1318945)) (node (lf 1564847) (lf 1116985074618466344) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 1004410478975811604) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522845) (lf 7305757406889440149516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9666409167489918418951) (lf 3473755) (lf 7305757411287486660628) (lf 9666409167489918418951)) (node (lf 33538124898341) (lf 1116988373152940048) (lf 891816086218522684) (lf 33538124898341)) (node (lf 7315480589) (lf 8855364992568851546158) (lf 7315480589) (lf 7315480589)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 113260637044752) (lf 801730900605157412) (lf 10134659219)) (node (lf 837769598262853778) (lf 9150359765465805717532) (lf 945870278205522000) (lf 837769598262853778)) (node (lf 50033618231379) (lf 1117010363385823296) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 108864469663814) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 7305793449980110340134) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 9297942731852075089960) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769417) (lf 122607492390962) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 1351717) (lf 981902379597906006) (lf 882803390747803698) (lf 1351717)) (node (lf 1026937276696404162) (lf 8855256905078282829868) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1827023) (lf 81371108990996) (lf 1827023) (lf 1827023)) (node (lf 3408175) (lf 7453376395475658784780) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3211625) (lf 7674737328758622568468) (lf 1646761)) (node (lf 103915460059301) (lf 131948912050192) (lf 990895278289256508) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 100062001102902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 1004410481391730744) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670547) (lf 878294296783290396) (lf 8117414159328276348964) (lf 117108525670547)) (node (lf 1387141674337452052) (lf 963856087936139292) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 8043744303020015894674) (lf 8855392028460266979400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259417144) (lf 1004423676739420234) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121508719730837) (lf 963877535123947578) (lf 936839989206581286) (lf 121508719730837)) (node (lf 35738222026781) (lf 954855485616947240) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139083) (lf 882782499154460684) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 738667310608580620) (lf 8658067577) (lf 8658067577))) (node (node (lf 100616656707719) (lf 1135039060579942512) (lf 7748479288848530505784) (lf 100616656707719)) (node (lf 113812943986823) (lf 7822320301741961707564) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 909832139095752740) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 936825695555420172) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 76973062422540) (lf 90117)) (node (lf 8486322024707362447522) (lf 837755296490422288) (lf 7305793459875714990136) (lf 8486322024707362447522)) (node (lf 7896134315035445444742) (lf 9150485875051465343020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 105014367027236) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3244397) (lf 909808494495481876) (lf 5033517067)) (node (lf 95119165653132) (lf 981894675969933328) (lf 103361341620284) (lf 95119165653132)) (node (lf 131405666967755) (lf 900819987475267638) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 1004418177973239864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 89620667170844) (lf 7674728330355460833316) (lf 1237015)) (node (lf 65424633258023) (lf 7822320292945868685340) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133264076883) (lf 8855401035659521736776) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130745) (lf 122609103372362) (lf 16712130745) (lf 16712130745))) (node (node (lf 8117414157133615939724) (lf 109964249595968) (lf 990883184735125542) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 1116985074618204200) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855771) (lf 936825694683004940) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034785) (lf 7231871351402665394188) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3342667) (lf 6936723450620822208532) (lf 1204363)) (node (lf 11342766245) (lf 963862685005709328) (lf 8117477220718175928376) (lf 11342766245)) (node (lf 12101532535098593321030) (lf 9150666019036560490540) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15369543845) (lf 1004413778718703654) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 81371109064724) (lf 80999653353768227677749252)) (node (lf 3154485289) (lf 136347495694352) (lf 936856481612562500) (lf 3154485289)) (node (lf 6510223439) (lf 1116994970222854202) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 105015977771068) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319061) (lf 1080971124227833896) (lf 936838888352776228) (lf 1319061)) (node (lf 9076653869361651826838) (lf 1116978477548699676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 8855401038958056620110) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 1004423677276291154) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 138549404860480) (lf 909820590465564714) (lf 1826977)) (node (lf 103916332482716) (lf 9298113868637915480104) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605853) (lf 1004392886789505044) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375377) (lf 801717706734059532) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1613957) (lf 3424597) (lf 801722104780570644) (lf 1613957)) (node (lf 129204361715851) (lf 1135001672419213328) (lf 101162318364728) (lf 129204361715851)) (node (lf 1053962173196812426) (lf 95663954591790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205487820872) (lf 1004423674591936554) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892706443) (lf 94568939094032) (lf 7674611236765148987428) (lf 13892706443)) (node (lf 4362412049) (lf 6420241642551826022428) (lf 108858631192646) (lf 4362412049)) (node (lf 53331750363153) (lf 1135017065582231616) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980418773) (lf 1004423676336767044) (lf 16980418773) (lf 16980418773))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 7231952430489609371686) (lf 14698111123)) (node (lf 16711622825) (lf 9297933724652820332584) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553853078) (lf 1117010363385905238) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 122610311331932) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 1080977171206242382) (lf 7231970451485188653106) (lf 6509830161)) (node (lf 614467) (lf 6715398563727063498796) (lf 614467) (lf 614467)) (node (lf 121510666338460) (lf 936830092729516052) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195173) (lf 8117414146134136815628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8117414150532183326740) (lf 11208351879)) (node (lf 59926403964941) (lf 1080963973643681808) (lf 909830484728037436) (lf 59926403964941)) (node (lf 6241787917) (lf 963865984212058158) (lf 6241787917) (lf 6241787917)) (node (lf 1126030764498567338) (lf 97862910935090) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161207443) (lf 119857706909712) (lf 7453313358275015016484) (lf 14161207443)) (node (lf 4094107699) (lf 6863008536317934354460) (lf 114356457898064) (lf 4094107699)) (node (lf 102158438020455122562727954) (lf 136347495694400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 108858631249990) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186389) (lf 927848737836482614) (lf 882796793409601574) (lf 103914386186389)) (node (lf 102816351084699) (lf 819747497601056808) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1004384090159480844) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 666609717644263436) (lf 2056439) (lf 2056439))) (node (node (lf 774711505958748292) (lf 1117010368419266646) (lf 936846586007912498) (lf 774711505958748292)) (node (lf 1630279) (lf 9297996777246626889772) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095471648) (lf 860285396368900132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359031) (lf 891789699281633292) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 6125057704176870785044) (lf 90119)) (node (lf 1384489) (lf 85768349646864) (lf 882806687940509752) (lf 1384489)) (node (lf 1646665) (lf 7896161321232462676012) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 105014367158308) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3457393) (lf 936830092259754004) (lf 13624254603)) (node (lf 3154468903) (lf 1135017065582231568) (lf 8117459212916736180292) (lf 3154468903)) (node (lf 131405666967695) (lf 954863183003811894) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194665) (lf 105015709335608) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237139) (lf 963877533110681628) (lf 882795694166409252) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 9150485866255372320796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 8855419050058031251528) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 114355585351760) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 116561319460928) (lf 7231952432688632627242) (lf 270359)) (node (lf 8389140541) (lf 900812290893873192) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029609626) (lf 105012756414476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 747674511205515276) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3359055) (lf 6936741465019331723284) (lf 1597587)) (node (lf 1400875) (lf 1116985074618007568) (lf 936849883469054008) (lf 1400875)) (node (lf 14027399367) (lf 7822239238048180518958) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 990896932522786854) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3416479) (lf 7305658340891777351716) (lf 85771370446980)) (node (lf 4362461225) (lf 6346436651858344083484) (lf 945863681135755332) (lf 4362461225)) (node (lf 62127843434569) (lf 8855337977568157040698) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990867) (lf 1004411581708681284) (lf 1990867) (lf 1990867))) (node (node (lf 101165808402580) (lf 783720904101576748) (lf 8117513238520078680100) (lf 101165808402580)) (node (lf 3825655849) (lf 9298275991627431346204) (lf 3825655849) (lf 3825655849)) (node (lf 14832803989) (lf 9150666037728258162766) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227553884) (lf 120959097602136) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1826971) (lf 963880277192015907) (lf 936842188229836842) (lf 1826971)) (node (lf 138551150084252) (lf 9150548923247225389096) (lf 138551150084252) (lf 138551150084252)) (node (lf 8389402717) (lf 860285395295158292) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 7674674273965792755724) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 7674674278363839266836) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 900815587817930768) (lf 7748515319844572790844) (lf 8633913990596238000266)) (node (lf 7315529803) (lf 7822320302841473335342) (lf 7315529803) (lf 7315529803)) (node (lf 108807751488355205487591464) (lf 1004403883919212594) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 927837190347636870) (lf 100066497314832) (lf 6789203550022498926628) (lf 927837190347636870)) (node (lf 11216124835161132335144) (lf 7379472334386467536924) (lf 936859780415881290) (lf 11216124835161132335144)) (node (lf 131955422773448) (lf 963886874261880896) (lf 131955422773448) (lf 131955422773448)) (node (lf 136355684057300) (lf 107764958199876) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 8043618171440365453450) (lf 900827139535339566) (lf 828753596807315494) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 7600842277067709333544) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 1135026961187078234) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007735) (lf 6051198665889813790732) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 963886881576763476) (lf 7305793456577180106802) (lf 319523)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 81370236518420) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7453367388276404027404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7453367392674450538516) (lf 13356032135)) (node (lf 4094009357) (lf 1080966172666970128) (lf 7748569363040101335100) (lf 4094009357)) (node (lf 7315431437) (lf 9298140893534214635566) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 105015306682418) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 131952334995472) (lf 828752498369429540) (lf 7748434236364146507923)) (node (lf 4094058517) (lf 7822257242551085383708) (lf 7248609368) (lf 4094058517)) (node (lf 118211795902611) (lf 1135043453861691456) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150697582724241866934) (lf 936859779543466058) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730843) (lf 107214598307894) (lf 7674755353052736733222) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 7379535391378320605224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 1004393985764278284) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023647) (lf 6789140486433576091660) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 1080983768276009050) (lf 97863783350322) (lf 1368103)) (node (lf 47834057990151) (lf 963864884029161516) (lf 47834057990151) (lf 47834057990151)) (node (lf 876647) (lf 860290893927120932) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8117477196528920117260) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7231862348601457147924) (lf 1138821)) (node (lf 3825541159) (lf 774711497837576208) (lf 7453376419664914595896) (lf 3825541159)) (node (lf 48933703852103) (lf 963864884700430380) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1004400584578973734) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3252619) (lf 8117513229723985657876) (lf 13624369291)) (node (lf 131403384971431) (lf 1117005965339246608) (lf 7748542345840383574084) (lf 131403384971431)) (node (lf 131405532684431) (lf 9150666024534118629430) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541456) (lf 1004410481660166204) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 891802893152731172) (lf 12282159251)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 9150666034429723279432) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599027) (lf 114362027933776) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 119859854393408) (lf 846770195682263082) (lf 221199)) (node (lf 4094009373) (lf 7896134297435675148328) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1004423672578670604) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 7674611223571009454092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 7231925398996240449556) (lf 2483134469)) (node (lf 102816082665643) (lf 94562295316496) (lf 945857082723811384) (lf 102816082665643)) (node (lf 6107553867) (lf 8043618181331607306286) (lf 6107553867) (lf 6107553867)) (node (lf 16577781959) (lf 122606687453222) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470126724) (lf 3359103) (lf 747687704002871332) (lf 94568470126724)) (node (lf 7583834159) (lf 7379454319987958022172) (lf 990899677141106756) (lf 7583834159)) (node (lf 62127843434513) (lf 9298239979323086733370) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 936856481008582724) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644179) (lf 900814494413422636) (lf 90167201955876) (lf 3959644179)) (node (lf 66524279136297) (lf 774711499179786280) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 981901273442500692) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050138345532) (lf 6980100184) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1564815) (lf 109964249792584) (lf 6936804531906789441586) (lf 1564815)) (node (lf 516143) (lf 9150566937645734903848) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 1004406080929234964) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 828739304229896204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3293529) (lf 828743702276407316) (lf 4764852231)) (node (lf 4094009387) (lf 981880382318559248) (lf 882808888305942588) (lf 4094009387)) (node (lf 5033730061) (lf 8855337970971087274030) (lf 5033730061) (lf 5033730061)) (node (lf 7315742795) (lf 882803389875388466) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 13086752784) (lf 7674647265562168016932) (lf 3422724115)) (node (lf 102816619585683) (lf 8043555121041219354652) (lf 990902975675990090) (lf 102816619585683)) (node (lf 131955422773448) (lf 1117009263874179136) (lf 131955422773448) (lf 131955422773448)) (node (lf 8121147479) (lf 1004417079401119814) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 95668451147822) (lf 7231970444888118886438) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 783718700582027304) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332425) (lf 1135043453861691488) (lf 53332287332425) (lf 53332287332425)) (node (lf 974943) (lf 6936642381429482881036) (lf 974943) (lf 974943))) (node (node (lf 1368227) (lf 1080980471888609364) (lf 882803389405626418) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 9150368781461153497132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 105013293416468) (lf 778319) (lf 778319)) (node (lf 3195179) (lf 8117450174931155845132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1384581) (lf 3260771) (lf 8117450179329202356244) (lf 1384581)) (node (lf 59927477723173) (lf 117653516058640) (lf 936852083834486844) (lf 59927477723173)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1004406083345154104) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 138549404860432) (lf 7453331372673524531236) (lf 10182981046450943836164)) (node (lf 3825508373) (lf 9297996768450533867548) (lf 3825508373) (lf 3825508373)) (node (lf 133605092909203) (lf 7896161336625625464904) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621024345) (lf 111057050468426) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719763613) (lf 107214866481210) (lf 936839987864404006) (lf 121508719763613)) (node (lf 1548349) (lf 9150422822457658785832) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1004403881369075724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1827007) (lf 7453223273088327909388) (lf 1827007) (lf 1827007))) (node (node (lf 100617059377319) (lf 131954482479200) (lf 7231970454783723536440) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 1116987273641459756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 1004410480049553444) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 936825694213242892) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 738671708655091732) (lf 1138823)) (node (lf 7046766629) (lf 92363272028176) (lf 891813888269008952) (lf 7046766629)) (node (lf 57729796874309) (lf 8855419034664868462636) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 882810541465698342) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3449251) (lf 81370840498196) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1117010363385823248) (lf 909834884116725828) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 963872580610555962) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 105015977639996) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429905047) (lf 954870334661230632) (lf 8117477209723059650596) (lf 14429905047)) (node (lf 135801968418967) (lf 963856088607408156) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330785989) (lf 954876377143345230) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315739) (lf 122609506025552) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 131952334995520) (lf 882798992701292586) (lf 1319067)) (node (lf 103916399599773) (lf 7896161319033439420456) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718605909) (lf 76973062479884) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 7748434233061047418900) (lf 4630814725)) (node (lf 129205167038635) (lf 963864884028997648) (lf 101162049798200) (lf 129205167038635)) (node (lf 129207314768011) (lf 927837185984954414) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642313) (lf 882798991828877354) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723147) (lf 3539327) (lf 6789167521225479897124) (lf 5301723147)) (node (lf 7583670313) (lf 756690505747988508) (lf 909835983628353606) (lf 7583670313)) (node (lf 7584096337) (lf 981894675969933376) (lf 7584096337) (lf 7584096337)) (node (lf 16980533461) (lf 107758515585092) (lf 16980533461) (lf 16980533461))) (node (node (lf 10537361547) (lf 107213927219244) (lf 765703203366191142) (lf 10537361547)) (node (lf 66524816023593) (lf 7895981175048344272936) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 9150666041026793046100) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050845) (lf 14966161496) (lf 17249050845) (lf 17249050845))) (node (node (lf 2214830097) (lf 954876383787122766) (lf 7748461271151486107698) (lf 2214830097)) (node (lf 4362575929) (lf 1134999473396383784) (lf 4362575929) (lf 4362575929)) (node (lf 121510733455517) (lf 891794096455729172) (lf 121510733455517) (lf 121510733455517)) (node (lf 3359007) (lf 7453331359479384997900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3490139) (lf 7453331363877431509012) (lf 1171591)) (node (lf 24741897609229) (lf 1135002771930857488) (lf 8117459208518689669180) (lf 24741897609229)) (node (lf 6241787973) (lf 954858784957300782) (lf 6241787973) (lf 6241787973)) (node (lf 16040943787) (lf 1004413779524010034) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 116559171977232) (lf 801730900873592868) (lf 10403094675)) (node (lf 1089973376620322978) (lf 9297933718055750565916) (lf 114356189331536) (lf 1089973376620322978)) (node (lf 50033618214931) (lf 119853210615872) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 108858027212870) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1135002774548742190) (lf 7453367402570055188518) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 819747495453573160) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584173128) (lf 107764958093380) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105591) (lf 7674512144379207122956) (lf 2105591) (lf 2105591))) (node (node (lf 3020234789) (lf 117658683703382) (lf 8117459203021131530290) (lf 3020234789)) (node (lf 954873085387358340) (lf 9150404810258172526636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332555800657) (lf 122605479493652) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 7674737324360576057356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 109962438164612) (lf 3260777) (lf 891794095985967124) (lf 109962438164612)) (node (lf 95119232770189) (lf 136347495432208) (lf 103361073053756) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 1080963973643763766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 1004411580903374904) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312389) (lf 774708756574732316) (lf 846766896878944292) (lf 10537312389)) (node (lf 1387141674337337364) (lf 981870486714056732) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8929188018558074372242) (lf 9150539933640156676168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259286072) (lf 111063493050442) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121508719730829) (lf 107214866743354) (lf 945847188461338662) (lf 121508719730829)) (node (lf 68723839311931) (lf 963862685005905960) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733373595) (lf 1004410478438940684) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 8117306059743079727116) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005875314855) (lf 1135043458626453624) (lf 846777890921480248) (lf 127005875314855)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 1004413778584485924) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 8117513225325939146764) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 990868890815528972) (lf 155653)) (node (lf 8486285992611741450374) (lf 85766202163216) (lf 7453367412465659838520) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 9298059827641410191404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 122606553071652) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3342701) (lf 8117477200926966628372) (lf 9597722763)) (node (lf 103365704237196) (lf 109957605818384) (lf 7453376426261984362564) (lf 103365704237196)) (node (lf 114912858300559) (lf 8855337975369133785142) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 105015709204536) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 107212853215260) (lf 882795692824231972) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 7896107269240841109532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 9150548940839411433544) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018041) (lf 945870277333106768) (lf 17249018041) (lf 17249018041))) (node (node (lf 8117414155484147122316) (lf 113260637044800) (lf 91266713714726) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 1134999473396121640) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 1004417075508805644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 7674593209172499939340) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3375437) (lf 7231871355800711905300) (lf 1335435)) (node (lf 12416524455) (lf 981877083783626768) (lf 909828286778523704) (lf 12416524455)) (node (lf 12101532535098593321028) (lf 9298239971626505338924) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892455) (lf 1004417077253636134) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3219847) (lf 6789149506826970382372) (lf 95118293049483)) (node (lf 4362461229) (lf 138546787385360) (lf 936856481880997956) (lf 4362461229)) (node (lf 7583965263) (lf 1135009369000771642) (lf 7583965263) (lf 7583965263)) (node (lf 13651140118578511626290) (lf 103361341546556) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 12416458901) (lf 1116985077504344104) (lf 8117504231320823922724) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1134992876326617116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 981897974907617358) (lf 14295916693) (lf 14295916693)) (node (lf 9298289549712696230074) (lf 122609640210514) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 138551552344128) (lf 936842186887659562) (lf 1269911)) (node (lf 138551150198956) (lf 8043744278822639026216) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321749) (lf 860278798225293332) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 6936804511016068513804) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 6936804515414115024916) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 819750793317302288) (lf 7305793462074738245692) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1080959575597252654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 105014769811498) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222791) (lf 107213926793232) (lf 765702102512386084) (lf 11745222791)) (node (lf 7583834153) (lf 6715389547731715719196) (lf 936859779073704010) (lf 7583834153)) (node (lf 62127843385361) (lf 954876376337989696) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461781422292) (lf 107764958167108) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 12550627467) (lf 837765199141748782) (lf 7305739406784581795878) (lf 12550627467)) (node (lf 136351858475176) (lf 6862972514117985091624) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798001593970114710) (lf 1135024762163822678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 12818677864) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 1117005970372755534) (lf 7674692309255023198258) (lf 6510092321)) (node (lf 680003) (lf 6862972516317008347180) (lf 680003) (lf 680003)) (node (lf 1135028616763703452) (lf 1004417076045676564) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227941) (lf 846753702739410956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 846758100785922068) (lf 13355835527)) (node (lf 4094009381) (lf 1116992771199516688) (lf 8117477222917199183932) (lf 4094009381)) (node (lf 7315529741) (lf 8855401021365870575662) (lf 7315529741) (lf 7315529741)) (node (lf 8389533805) (lf 122607492595762) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 119859854393360) (lf 7674674287159932289060) (lf 12013756563)) (node (lf 3825623077) (lf 7822239228152575868956) (lf 115455969394770) (lf 3825623077)) (node (lf 102158438020456222074355730) (lf 138546787385408) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 122608834904134) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 954870335600754742) (lf 882796793678037030) (lf 121506572230805)) (node (lf 138001260109995) (lf 8855256902879259574312) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 860277698176778252) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 666609717912698892) (lf 2056431) (lf 2056431))) (node (node (lf 8412490009117514285188) (lf 1135024766928781398) (lf 936846586276347954) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 900814488306450476) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471083827036192) (lf 1004400584444756004) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3408183) (lf 7674755338759085572108) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 6567779561946705330196) (lf 155655)) (node (lf 2751782949) (lf 1080949679992307728) (lf 8117450199120411656248) (lf 2751782949)) (node (lf 44535120453701) (lf 8043735273822407524396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 105014367191076) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3482023) (lf 8117504222524730900500) (lf 11476787339)) (node (lf 7449468967) (lf 963883575726948368) (lf 891820485338775620) (lf 7449468967)) (node (lf 131405532717255) (lf 8855392018564662329398) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194641) (lf 105015709368376) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237127) (lf 981891931620196380) (lf 7674737337554715590692) (lf 1237127)) (node (lf 93696104730988573316399126) (lf 9298059818845317169180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 1080973869248675912) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 122609505861712) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 117658683621440) (lf 7674674290458467172394) (lf 270351)) (node (lf 35738221912093) (lf 8855337967672552390696) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 76972190007308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 6936741460621285212172) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7231889370199221420052) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1134999473395925008) (lf 8117504242315940200504) (lf 32438747504683)) (node (lf 14027399365) (lf 8855256906177794457646) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 1004423674323501094) (lf 6912794663) (lf 6912794663))) (node (node (lf 94567463469188) (lf 3441021) (lf 7453232293481722200100) (lf 94567463469188)) (node (lf 3154452497) (lf 6420223628153316507676) (lf 990899676335767620) (lf 3154452497)) (node (lf 44535523123217) (lf 9298059835337991585850) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990835) (lf 909834889686761540) (lf 1990835) (lf 1990835))) (node (node (lf 1269787) (lf 878297596391964716) (lf 945846088681275428) (lf 1269787)) (node (lf 8120639543) (lf 6420241649148895789096) (lf 8120639543) (lf 8120639543)) (node (lf 14295802005) (lf 963886874932985940) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227553852) (lf 120952655151192) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237135) (lf 963880284506996808) (lf 93465736839210) (lf 1237135)) (node (lf 532543) (lf 9298122875837170237480) (lf 532543) (lf 532543)) (node (lf 6510321693) (lf 828743701672427540) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 7748461250260765179916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 7748461254658811691028) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 927837185984806928) (lf 882808886963765308) (lf 8633913991695749628042)) (node (lf 5436432397) (lf 7896107279136445759534) (lf 5436432397) (lf 5436432397)) (node (lf 108807751488355205353373736) (lf 860290894866645042) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435957261) (lf 107214597963792) (lf 6936777502612443775012) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 7600833263271384809500) (lf 945866979670638666) (lf 11216124825265393434640)) (node (lf 14027440328) (lf 981901273039798336) (lf 14027440328) (lf 14027440328)) (node (lf 138554707312852) (lf 107759388057668) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 1286173) (lf 954870335063883822) (lf 8117396146029278461990) (lf 1286173)) (node (lf 67623924949035) (lf 7822203205952626606120) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287348809) (lf 9298239996915272777818) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007727) (lf 6124985642184786214924) (lf 1007727) (lf 1007727))) (node (node (lf 352291) (lf 981901280086278228) (lf 7453367409167124955186) (lf 352291)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 990896931314827284) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 7674728317161321299980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3539297) (lf 7674728321559367811092) (lf 1384583)) (node (lf 7315365933) (lf 109955995140112) (lf 936852082492309564) (lf 7315365933)) (node (lf 7315628045) (lf 1080959575597514798) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 105015306715186) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 131954482479120) (lf 828752498637864996) (lf 1220629)) (node (lf 3422855189) (lf 7896044218846057807900) (lf 120953527664732) (lf 3422855189)) (node (lf 120410819158163) (lf 7896134315027861192776) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 1004417079669555274) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1080963977066709046) (lf 909818391173873702) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 7896044225443127574568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 1004396184787566604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023615) (lf 6936714439023520940044) (lf 2023615) (lf 2023615))) (node (node (lf 88859811120685952419553314) (lf 1117012567442522202) (lf 990889781536456754) (lf 88859811120685952419553314)) (node (lf 98531217821735768226848834) (lf 981879282807078956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942183) (lf 1004406082002976804) (lf 942183) (lf 942183)) (node (lf 3522871) (lf 909804097522712588) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7305649324896429572116) (lf 1204357)) (node (lf 7046766631) (lf 783718697226534928) (lf 7674737348549831868472) (lf 7046766631)) (node (lf 57729796874311) (lf 8855401020266358947884) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 860288695038050342) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3375481) (lf 945837292588253204) (lf 13624500363)) (node (lf 131403384971407) (lf 1080980466318344208) (lf 909834882774548548) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 9298276005921082507318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181843694) (lf 1004411581171810364) (lf 17181843694) (lf 17181843694))) (node (node (lf 14429642899) (lf 783718705078321192) (lf 891802893421166628) (lf 14429642899)) (node (lf 135802102669479) (lf 954848889352650780) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 9298239987019668127816) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 114356189388880) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 10939531328) (lf 7453367404769078444074) (lf 778267)) (node (lf 8389107757) (lf 927833888658145320) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057755) (lf 105012756545548) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 765688908372852748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 7305712375291212873748) (lf 4630618117)) (node (lf 96218878664843) (lf 900814488306286608) (lf 8117513249515194957880) (lf 96218878664843)) (node (lf 99740291233317385788735498) (lf 837765194645454894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 860285396771553322) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3383707) (lf 8117315080136474017828) (lf 1171471)) (node (lf 7583686673) (lf 7822176177757792567324) (lf 990899677409542212) (lf 7583686673)) (node (lf 6510223433) (lf 927851479636181056) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 1004417079266902084) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644171) (lf 900827139401121836) (lf 990882084955062308) (lf 3959644171)) (node (lf 4362543145) (lf 7379472340983537303592) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 1080980466318442580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498287898684) (lf 14966128728) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1826959) (lf 1080973874818842696) (lf 7231952437086679138354) (lf 1826959)) (node (lf 1564859) (lf 9298140890235679752232) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 882810540257738772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 828739304498331660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 828743702544842772) (lf 4764917767)) (node (lf 3020251149) (lf 95663954444304) (lf 7453376421863937851452) (lf 3020251149)) (node (lf 7315628107) (lf 9150485876150976970798) (lf 7315628107) (lf 7315628107)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 109962102112272) (lf 7748434241857140441124) (lf 5570207763)) (node (lf 133603213631667) (lf 774704904257503260) (lf 990902975944425546) (lf 133603213631667)) (node (lf 16107839688) (lf 117654187327552) (lf 16107839688) (lf 16107839688)) (node (lf 8121147447) (lf 945864779774967878) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 1080959579020197934) (lf 7674692302657953431590) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 8855220874082240544808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 122606552866852) (lf 66526963769429) (lf 66526963769429)) (node (lf 909407) (lf 7231790286609372577804) (lf 909407) (lf 909407))) (node (node (lf 1400995) (lf 1117009268907638868) (lf 8117450195821876772914) (lf 1400995)) (node (lf 125908377215173) (lf 819749694476828716) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827035) (lf 81370840555540) (lf 1827035) (lf 1827035)) (node (lf 3309867) (lf 882782499758440460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1646725) (lf 3342691) (lf 882786897804951572) (lf 1646725)) (node (lf 59926403915789) (lf 119852807749648) (lf 8117513251714218213436) (lf 59926403915789)) (node (lf 44535523139655) (lf 900819985864589366) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 882810542673657912) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 138551552344080) (lf 7674692301558441803812) (lf 10537312403)) (node (lf 4093943829) (lf 900805692213428252) (lf 4093943829) (lf 4093943829)) (node (lf 133605361344659) (lf 8043735289215570313288) (lf 133605361344659) (lf 133605361344659)) (node (lf 66527500640313) (lf 122609103208522) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386137229) (lf 900827140340645946) (lf 8117504232420335550502) (lf 103914386137229)) (node (lf 4362575931) (lf 900812289283194920) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439179) (lf 1004406080392364044) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 7674584201973245181964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 96218610196615) (lf 136352529055840) (lf 7305757431078695960632) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 1135001672419377196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 891817740586237988) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 8117504218126684389388) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 738671709728833556) (lf 1204359)) (node (lf 57728185999397) (lf 900812289282998288) (lf 891813888537444408) (lf 57728185999397)) (node (lf 57730333745221) (lf 1080958476085887020) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1004410480183771174) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946296333) (lf 3473785) (lf 81371108933652) (lf 1946296333)) (node (lf 1071961176664260750) (lf 119853210615824) (lf 7748569367438147846212) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 981886979388473402) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843664) (lf 122608163684412) (lf 17181843664) (lf 17181843664))) (node (node (lf 1237141) (lf 963877533915988008) (lf 909817291662245924) (lf 1237141)) (node (lf 7010591510958326464662) (lf 981870487116922908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804051) (lf 8855392031758801862734) (lf 14832804051) (lf 14832804051)) (node (lf 16846315707) (lf 115455096979538) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 131954482479168) (lf 7674737340853250474026) (lf 1319063)) (node (lf 139100906021037) (lf 954855486422417448) (lf 139100906021037) (lf 139100906021037)) (node (lf 51133398294557) (lf 122604942622732) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 7674647252368028483596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3293523) (lf 801722103438393364) (lf 1155205)) (node (lf 129204227498123) (lf 94564442800144) (lf 101162318233656) (lf 129204227498123)) (node (lf 1053962173398212802) (lf 954858784151830574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642281) (lf 1004410480452206634) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723143) (lf 89620666875920) (lf 6936741473815424745508) (lf 5301723143)) (node (lf 4362444817) (lf 8855193845887406506012) (lf 936857580050448454) (lf 4362444817)) (node (lf 6510223377) (lf 109957605818432) (lf 6510223377) (lf 6510223377)) (node (lf 16980582629) (lf 122608700555332) (lf 16980582629) (lf 16980582629))) (node (node (lf 12550643867) (lf 1080958479508570156) (lf 7231925408891845099558) (lf 12550643867)) (node (lf 12416639145) (lf 774711501327269928) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 9298239993616737894484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050813) (lf 120959097700444) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 8117396152626348228658) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440927) (lf 7674692288364302270476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237127) (lf 3539291) (lf 7674692292762348781588) (lf 1237127)) (node (lf 59926403964965) (lf 100059853537296) (lf 891816087292264508) (lf 59926403964965)) (node (lf 7315529797) (lf 8855392014166615818286) (lf 7315529797) (lf 7315529797)) (node (lf 16846250187) (lf 1004417078058942514) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 116561319460880) (lf 6936804524210208047140) (lf 12013707411)) (node (lf 1089971177395601554) (lf 783712101364776988) (lf 114356457766992) (lf 1089971177395601554)) (node (lf 102158438020456222141603906) (lf 1080983764853276736) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 122608834773062) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 100066497396790) (lf 7674728331454972461094) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 7379517376979811090472) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691792317210438565960) (lf 12818677855) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105583) (lf 7748299120674179547148) (lf 2105583) (lf 2105583))) (node (node (lf 88255274378863047984037892) (lf 117660831187030) (lf 891810590002561074) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 837764092986343468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537232) (lf 860278799299035172) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244337) (lf 891789697939456012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3309929) (lf 8117459186528457113620) (lf 1138699)) (node (lf 103915460059277) (lf 138546787123216) (lf 103361341489212) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1116992771199598646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1004413779926663224) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 878296495806578716) (lf 846766897147379748) (lf 14295474325)) (node (lf 1499191) (lf 85768349941788) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 9298113886230101524552) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543862660726840) (lf 111057654505546) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6936696433977169445004) (lf 1080966176089964602) (lf 91266445148198) (lf 6936696433977169445004)) (node (lf 4094124077) (lf 981877083783823400) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 891789698409218060) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067553) (lf 738667311682322444) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059360903) (lf 756690501989793808) (lf 8117414170323392626744) (lf 100617059360903)) (node (lf 118210990497927) (lf 8043681230626878980140) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 1004417077119418404) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 945832894810177548) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 990868891083964428) (lf 286725)) (node (lf 8486322021408760414342) (lf 900805692213133328) (lf 7674728341350577111096) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 927836087681400876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 990896932388569124) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3285391) (lf 909808495569223700) (lf 10403029131)) (node (lf 103365704188044) (lf 1080973869248479248) (lf 7674737355146901635140) (lf 103365704188044)) (node (lf 131405666967751) (lf 9150485880549023481910) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 122607895248952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175943) (lf 900827138327379996) (lf 8117450188125295378468) (lf 3691175943)) (node (lf 93696104730989123407855654) (lf 900805693824106524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 9298122893429356281928) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754200477880) (lf 1004418179583852624) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414157133615890572) (lf 113262784528448) (lf 7231925411090868355114) (lf 8117414157133615890572)) (node (lf 4362575917) (lf 7600959370658021179432) (lf 4362575917) (lf 4362575917)) (node (lf 8191345281055680184474) (lf 945832893937762316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 747674509863337996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3391821) (lf 7674593213570546450452) (lf 1597579)) (node (lf 12416524453) (lf 92365419511824) (lf 909828287046959160) (lf 12416524453)) (node (lf 114912455614661) (lf 9298276000423524368428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1004418176765280294) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3375485) (lf 6936723459416915230756) (lf 95118293049477)) (node (lf 3154485265) (lf 1117024657037197328) (lf 8117513256112264724548) (lf 3154485265)) (node (lf 5436465169) (lf 7822320309438543102010) (lf 5436465169) (lf 5436465169)) (node (lf 2023667) (lf 122608163848252) (lf 2023667) (lf 2023667))) (node (node (lf 1515669) (lf 1116999921246863400) (lf 936838889426518052) (lf 1515669)) (node (lf 1515577) (lf 9150666010240467468316) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 1080977167783559246) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 115455969452114) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 927851487487967304) (lf 8117504234619358806058) (lf 1269903)) (node (lf 138551150198940) (lf 963862685677174824) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057749) (lf 747678908379611156) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490065) (lf 7231952416195958210572) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7231952420594004721684) (lf 11074117765)) (node (lf 8633913991695816810658) (lf 837765192095219728) (lf 7453367414664683094076) (lf 8633913991695816810658)) (node (lf 5436432453) (lf 1116988373153087534) (lf 5436432453) (lf 5436432453)) (node (lf 108807456308923179341512744) (lf 93465736896554) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706439) (lf 95668450738192) (lf 765702103586127908) (lf 13892706439)) (node (lf 7583637521) (lf 6862963500321660567580) (lf 8117504252211544850506) (lf 7583637521)) (node (lf 62128917192721) (lf 113256140750912) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110080740) (lf 107759119622212) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 14698111115) (lf 95668450885678) (lf 7453313359374526644262) (lf 14698111115)) (node (lf 1531963) (lf 783718698434543656) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1080983764853325914) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056879) (lf 7248609375) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 846774592386596914) (lf 1319069)) (node (lf 1614019) (lf 783720897457799212) (lf 1614019) (lf 1614019)) (node (lf 138553297944732) (lf 945837291984273428) (lf 138553297944732) (lf 138553297944732)) (node (lf 3309861) (lf 846753703007846412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 846758101054357524) (lf 11208417415)) (node (lf 3020201997) (lf 102258876825616) (lf 909830485801779260) (lf 3020201997)) (node (lf 7315628101) (lf 9150548926545760272430) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 990896933328093234) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 10939531280) (lf 828752497295687716) (lf 14161240211)) (node (lf 3825623061) (lf 837755296893321244) (lf 115455969525842) (lf 3825623061)) (node (lf 120410953392339) (lf 1117024657037197376) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 108858899685446) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 7674737338654227218470) (lf 103914386186381)) (node (lf 138001260044443) (lf 9150404808059149271080) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626206978123) (lf 1004392886252634124) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056415) (lf 6125057699778824273932) (lf 2056415) (lf 2056415))) (node (node (lf 1026913085091496068) (lf 119857706958938) (lf 8117513246216660074546) (lf 1026913085091496068)) (node (lf 56630151028807) (lf 927836086473326636) (lf 56630151028807) (lf 56630151028807)) (node (lf 843877) (lf 860288694903832612) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 7748542315054057996300) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 6789140490831622602772) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1116978477548142608) (lf 882806689014251576) (lf 31338833174565)) (node (lf 48933166964805) (lf 954857685445673004) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 122606553235492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3424627) (lf 936830093333495828) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 113256140750864) (lf 891820485607211076) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 981884780768084022) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 122607895412792) (lf 7584161873) (lf 7584161873))) (node (node (lf 1499287) (lf 107212853477404) (lf 891802892078989348) (lf 1499287)) (node (lf 101717107957927) (lf 927827291588378652) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 1117002666804510792) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332443) (lf 990906273606893648) (lf 8255332443) (lf 8255332443))) (node (node (lf 778273) (lf 117660831105088) (lf 7231970447087142141994) (lf 778273)) (node (lf 68723839311917) (lf 9150485872852442087464) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 122604942458892) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 7231889365801174908940) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3440975) (lf 7674611227969055965204) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 783720896249823248) (lf 936849884542795832) (lf 90068884478223274941366282)) (node (lf 114362699792580) (lf 9150404811357684154414) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911047) (lf 122606687420454) (lf 16040911047) (lf 16040911047))) (node (node (lf 94568470126730) (lf 3506557) (lf 7674593222366639472676) (lf 94568470126730)) (node (lf 7583686697) (lf 6862945485923151052828) (lf 107759119564868) (lf 7583686697)) (node (lf 62128917192783) (lf 981886979791339578) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 909834883244310596) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 94568939257900) (lf 945846088949710884) (lf 3959660571)) (node (lf 35737953558569) (lf 6715389554328785485864) (lf 35737953558569) (lf 35737953558569)) (node (lf 990909030104334484) (lf 8855401042256591503444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025499227422780) (lf 122610311200856) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1564823) (lf 981894683016511560) (lf 990885383758381098) (lf 1564823)) (node (lf 516155) (lf 981877084186689576) (lf 516155) (lf 516155)) (node (lf 68725987057693) (lf 1004403881905946644) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293461) (lf 828739303156154380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 828743701202665492) (lf 13221798021)) (node (lf 1417261) (lf 954858784151683088) (lf 8117450201319434911804) (lf 1417261)) (node (lf 6241738821) (lf 8043681231726390607918) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 1004406082942500914) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728588) (lf 102265520603152) (lf 7231925407792333471780) (lf 10035389081661512728588)) (node (lf 1466419) (lf 7822194192156302082076) (lf 990902974870650954) (lf 1466419)) (node (lf 131955422773448) (lf 116554675683392) (lf 131955422773448) (lf 131955422773448)) (node (lf 138555109966036) (lf 122608700719172) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 33537050976269) (lf 963877534318641198) (lf 828753597881057318) (lf 33537050976269)) (node (lf 67623924883483) (lf 7895990182247599030312) (lf 67623924883483) (lf 67623924883483)) (node (lf 66526963769431) (lf 1117024657037197408) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007711) (lf 6567707499954620760076) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 116559172075604) (lf 7674728338052042227762) (lf 417827)) (node (lf 1613893) (lf 783720899605282860) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 990873288258060308) (lf 778331) (lf 778331)) (node (lf 3309863) (lf 7748515293456293724172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3162467) (lf 7748515297854340235284) (lf 1646727)) (node (lf 7315234829) (lf 113254932676624) (lf 8117504244514963456060) (lf 7315234829)) (node (lf 12249052440094292082700) (lf 1116988373153349678) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449731119) (lf 97863783407666) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946329093) (lf 136350381572112) (lf 7231970443788607258660) (lf 1946329093)) (node (lf 4094107685) (lf 837755299040804892) (lf 4094107685) (lf 4094107685)) (node (lf 133604958691475) (lf 927851480844189768) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528440295513) (lf 1004418179181199434) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914654638221) (lf 1135014320695902262) (lf 909818391442309158) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 837761896110571560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104575551798932480008470554) (lf 860285394758287372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958111) (lf 7231862344203410636812) (lf 1958111) (lf 1958111))) (node (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 990889781804892210) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 94564442964012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942187) (lf 882810541331480612) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 909804097791148044) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7674584206371291693076) (lf 1335429)) (node (lf 57728185999399) (lf 819747494782369808) (lf 891813887195267128) (lf 57728185999399)) (node (lf 57730333745223) (lf 9150548925446248644652) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1004403883113906214) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 945837292856688660) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 117654187327504) (lf 8117477227315245695044) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 900822184887844922) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175186128) (lf 1004413780195098684) (lf 16175186128) (lf 16175186128))) (node (node (lf 12282159239) (lf 92369916002344) (lf 7674755351953225105444) (lf 12282159239)) (node (lf 100617327796375) (lf 8855392004271011168284) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200349672429731860) (lf 9298276015816687157320) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599003) (lf 122609505992784) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 6442999872) (lf 7674728333653995716650) (lf 778263)) (node (lf 8389107741) (lf 8855364989270316662824) (lf 8389107741) (lf 8389107741)) (node (lf 53332555816989) (lf 76972794044428) (lf 53332555816989) (lf 53332555816989)) (node (lf 3219847) (lf 765688909715030028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 7453286327881157722132) (lf 2483200005)) (node (lf 129204361732267) (lf 927836086473162768) (lf 945857084065988664) (lf 129204361732267)) (node (lf 129207314800843) (lf 8855274920576303972398) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1004406082405629994) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3408255) (lf 747687705076613156) (lf 3154255887)) (node (lf 4362444841) (lf 7895963154052764991516) (lf 107759388131396) (lf 4362444841)) (node (lf 7583965257) (lf 954873077803057216) (lf 7583965257) (lf 7583965257)) (node (lf 16980582643) (lf 945863680263340100) (lf 16980582643) (lf 16980582643))) (node (node (lf 6107389979) (lf 954870334929666092) (lf 990882085223497764) (lf 6107389979)) (node (lf 8120705081) (lf 7600833269868454576168) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038939215052822) (lf 1117009263874277460) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599005) (lf 12818677848) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627507527822) (lf 1117002671837872200) (lf 7305739413381651562546) (lf 8191210140627507527822)) (node (lf 1564855) (lf 1080956277062631464) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 882786897200971796) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 7231970430594467725324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 7315234859) (lf 1080959575597105168) (lf 7674737350748855124028) (lf 7315234859)) (node (lf 6241738765) (lf 9298059828740921819182) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 891817741525762098) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 109964249595920) (lf 801730899531415588) (lf 5570453523)) (node (lf 133603213598867) (lf 8855211860285916020764) (lf 111057923014730) (lf 133603213598867)) (node (lf 1728595) (lf 1080981565829988416) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 846767995316830246) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 9150368779262130241576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 122606687084582) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457138689183988937637950) (lf 7305577262904345001996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1466531) (lf 1135023667417153620) (lf 882803390479368242) (lf 1466531)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 105013293449236) (lf 1827031) (lf 1827031)) (node (lf 3326251) (lf 882782500026875916) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490266245) (lf 3178857) (lf 882786898073387028) (lf 13490266245)) (node (lf 59927477723149) (lf 6442975248) (lf 945859282820808764) (lf 59927477723149)) (node (lf 61028331806791) (lf 954863182198341686) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 882806688410271800) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 756694358065217564) (lf 846766895805202468) (lf 14295408787)) (node (lf 1387141674337452068) (lf 954848888547180572) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8929206034056162730178) (lf 954873078608461896) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259417176) (lf 990902975072010314) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 121506572181645) (lf 954870335869190202) (lf 936839988938145830) (lf 121506572181645)) (node (lf 35738222026797) (lf 927833887450071080) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139091) (lf 882810539720867852) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 7748371178268217606156) (lf 2105473) (lf 2105473))) (node (node (lf 127005338443943) (lf 138551552344160) (lf 7674692312553558081592) (lf 127005338443943)) (node (lf 118211393167559) (lf 7600959372857044434988) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 936825695286984716) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 738671709997269012) (lf 1335431)) (node (lf 7046897705) (lf 927833887449874448) (lf 7674755362948341383224) (lf 7046897705)) (node (lf 57730333810761) (lf 1116987273641721900) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876165) (lf 1004411579695415334) (lf 1876165) (lf 1876165))) (node (node (lf 3020038157) (lf 3506553) (lf 990873288862040084) (lf 3020038157)) (node (lf 1071961176664227982) (lf 1080983764853276688) (lf 936856480538820676) (lf 1071961176664227982)) (node (lf 1712209) (lf 102261024358458) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 990895278490615868) (lf 1990771) (lf 1990771))) (node (node (lf 12416376981) (lf 107213658783784) (lf 909817291930681380) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785941) (lf 8043744299713359953998) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250203) (lf 122609640079442) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 136350381572160) (lf 891806191956049962) (lf 1319055)) (node (lf 139100906021021) (lf 8855392010868080934952) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369947) (lf 860277698713649172) (lf 8389369947) (lf 8389369947)) (node (lf 3457287) (lf 8117369110137863028748) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1220741) (lf 3342675) (lf 8117369114535909539860) (lf 1220741)) (node (lf 102816082649227) (lf 1080958476085461008) (lf 990893080071340088) (lf 102816082649227)) (node (lf 981897982089117834) (lf 963865983540789294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129453998121) (lf 105014769680426) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301985295) (lf 92369915805712) (lf 7231889378995314442276) (lf 5301985295)) (node (lf 7583834157) (lf 9150341751067296202780) (lf 936857581124190278) (lf 7583834157)) (node (lf 7583965201) (lf 1080973869248479296) (lf 7583965201) (lf 7583965201)) (node (lf 16980582613) (lf 990899682979577924) (lf 16980582613) (lf 16980582613))) (node (node (lf 14698127515) (lf 1080958476085649452) (lf 7305712385186817523750) (lf 14698127515)) (node (lf 136901614297257) (lf 8855211866882985787432) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917328870719638) (lf 981902372954128470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980353213) (lf 122610311299164) (lf 16980353213) (lf 16980353213))) (node (node (lf 6509830173) (lf 113260637192270) (lf 828760194950823986) (lf 6509830173)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 139103053717661) (lf 909808494965243924) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490079) (lf 7748479264659274694668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3318163) (lf 7748479269057321205780) (lf 1368199)) (node (lf 33538124898317) (lf 900819985864507408) (lf 7674755365147364638780) (lf 33538124898317)) (node (lf 5436383245) (lf 9150539919346505515054) (lf 5436383245) (lf 5436383245)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 117658683621392) (lf 7231952429390097743908) (lf 14161191059)) (node (lf 1089973376418857106) (lf 8855220867485170778140) (lf 990906274210873424) (lf 1089973376418857106)) (node (lf 102157552558725185994768402) (lf 1135026961187029056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 990900776048754758) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 107214598045750) (lf 7748515307749944885286) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 7822239234749645635624) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601495457864) (lf 860268902083624972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105567) (lf 666609716570521612) (lf 2105567) (lf 2105567))) (node (node (lf 95119098552453) (lf 1080981569252753494) (lf 8117477217419641045042) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 8855274919476792344620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106389051217826615441096736) (lf 1004393987374891044) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375413) (lf 8117459182130410602508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 891794097059708948) (lf 2885787659)) (node (lf 103915460010125) (lf 954873077803057168) (lf 990895279094595644) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 1135007169977516086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 936849883938816056) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 878301993364799516) (lf 7305793448880598712356) (lf 14295408773)) (node (lf 31339772796967) (lf 1080949679992602652) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 8043744296414825070664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 122609103339594) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117288054694580748428) (lf 1135014320964337722) (lf 91266713583654) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 92365419708456) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 1004411577950584844) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 738667311950757900) (lf 8658067521) (lf 8658067521))) (node (node (lf 127005875364007) (lf 774704900767711248) (lf 846777891995222072) (lf 127005875364007)) (node (lf 127008023109831) (lf 900814489917128748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 945860936114782244) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 990868890010189836) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p38740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x514986542985720aec53c44fb879a13eaa08c1112821509e0de8379025e0562a12c7830aaa16a4a0a9423837e21b40ac87b9900a1ee2a10c1370e2213642b8541f8e320daa2f2c5cd0bc950762aa854b174d506e33986710c1d0c761db810f0639506609c802ca82f219444cc89b113150562e681bf0b52178227dc6b509f5504e09d80a502f950462eb86e507f6150aa07c5d718fa5004372854289f703a427d540d8f1e4e2c9fe860ea8170f2c330860e86db0ed41b654098caa01fc2f8822f10ea1f5e3fc87d6a80f013c1f05405838e06940c0540381be13f2a00c05f040d4ffe2ea85d709ed4ff631a86310ee94fee119836aa7f30ad462353f7879a037c27d52758a1a49d29fac71906d94e2e3c7938aa7e70f3427d53f1821e0c8a1b7c3b506dd4fbe1da871906dd4fb6330809504954fae3bc872e853f0ee414f41e983a218840f453e9a7d23e3412b8fc6a7d309b41298f96a64709ac99153e78c2a19229f2c29b27c719fc33d860ea7c314cc2af53dfa7be4f847e98451200d4f869ef93e1089e3f5a9f0c45527bf3fbc7f584671f95315662a8cc105622a229eec7630eb21c1a9edc77b0e5d4f660888540a7af0ed435486ad06e14f5622b8453256908c60e6808304614f4e0e8827f27954f469e786c90d5614ba406c85f1019079e311804f03cd4f3e31086c68f5f217c3d753cd808e078a9e5c04703d11ec63fc87b0a79317f42ff872498fb18dc63e53c781e205629e2c5550bc1222645488ab11114f0e3bf83bca78317343c384c70bc54bee05292fb00c600b29dfc7d10f814ef69d2878d0ee94eee1e485d90bae10229dcc083045d4ede0e8804b03cd0abe15782c514914ed607484fe86130ec418453b3879201940648408a72f0f242ec93971c494ec61878c7ca75f4a7c2358ff28167011c05953ad811610fa9d5c13f027610fa9d4c5d7265a00b409c81b682af17342f18157274f218c3dac8ab0f694e9638a87130c1d079632c8682816707440f240af815e004c059420583a608129d1c08b088131f60e98c7ca7374e84952939b25214e869d0845308a23fe29d0d2cb08d63f929cfc7170b7a1d029cec1310ae54e6e22c84511f994d1e2ec80c9268d4e66045844289330f2414f8499272f01ac2045395a72a4a942348ff8a72b119c2368fcca72745e42358f84a7233fd4970846b25414e3e400886990d621a29c6c711026e0d529c5c6710ee94e262ea83b50e461dd29c3c6b501d20b720c3c6a70c1e1b6c3654185830a066c0c353858c5a015c1f95383828200b29c0c6770d311e763ce923aa6ff00f4055537d8e321dd29bdc795100d4de610d825103b94dde2fc85f308561012873c21b21cd1eb60e3812a8f33202c3cc87ad01e5220e4498882a6eb11ac7d7537382ce02a29b8c16f01514db634586468f3b48f49b6879d0c42439c30f920b007618449b7862121ce09a491e536d8c3e482c9b6923ca6df086c0ee536d88a211ac910808b1f5d1e7630f920b0f3a413c233846b24723ebc9b5c17726d301140555365824603623cec7c70f3a203430f920b26ca4d9e2289220a6cb187c90585f90bea4d9c9b28442a6cf1884873861f241600ec1df923b0c2217e42f983d308ba102c208922b242e12040308404a6cb143428a92390aea48ca9b1c6e902360c829b0c41b24754d7e043808526bb048c08e81b6a6b71ba408d8540a6b301241ee53578cea1a629aac19f033a0a7c3b48322a6a719dc14f53518e2e16229a7c08901514d361e5934c8d3b049408f81b68d2f1a5c3ae869ca69b198404a8440a69717ac32340d981b603640db534984ae000a9a3c68109314d161dc8681053d4d0e1dc829ca6831764340849ca5f705840b680a5036e03640e980ab005a05840b692faa63b075c98e533f8bb2126240cd32b036d204642f88188f2b1e54408533d83a2079a003c007000218ac0f74829911a20a299ac3c726691f4645187d08007001c0018655045d4cee08881b6a6731954329919490771e6441d40098012000443cc62907e11e5e3cb887890271e5c40953378c464cc241cc821112620e23e6c8a50f994cd630f852d07c10a661dc8298a6671f3445287d28f97228c3e5533183a207a2997c8670f4b22343d2532d822a04640164113822e044c016532b821a042c01653298e2e04fc2c444718cce027c2384c7d80d6081a367c0dd05b91b2636785f70d912d9e63e833706520cd45b34c7da65231f41958b82a6530cb419c8b5aa64f09a413382511f2d4c96899826f1ef14c8e137825523254c8699085030a1e4822990d20b0a1248ca98fc68f0d1a490a98ec0dd0d5a0b7298dc13b027e110a98cd319244e11ac902531988b2114c908531788d6491a98ac1d3004218041045313833e069c0c15311883e49420eec1c903b94c3e0e985ff05aa082297fd2ff261e0b8c17790d2a61f471417290f4a61b1d843ac823906dd4c2e3b08759027a0db24abc957133a4bf646982b51291255e97e8957056223b2984c2b30592291a983c68d0d1e4a0a981c68d0d1e47c2980d30126064c1668684bd150d4c0e25a84b909422a3a980c4b70976129467752ffa372439417491f6a5fb0acc16488c8a5f7019c0db52f985660b2452c52f780920f8297ac04502014bce282850f21254bc6978900308d24ba2978c46b08ce3ffa977c1c50779) (ReplayFast.packedGroup 6 0x200443485e4a95f1c841b754ad89ce16243b18540a9571a9c36554a9846651dc0d393eea94f04bc1bc815aa8fb06eca51838528f952963c79436a94716bc3be85e2a94308cc3ac875d06de069ca3b549f8eca0dba1abc70d06ad4cee2eb933aa93b221c3fe549b903e219aa4cc0fb01ea00b2a4bc8470a6d5256036802ca927139c9ec549180920f6aa47c299053e19ec125548d8f92203aa45c711086615caa44c2370cc5521e0898322a90b02fc23f54838e461632a40c58d0b16139c2e45475a8ea1512a3fc54d07ca1b5c0848536a8fb04bc2d781bf10c61ed404e815aa8f7043c19054798e3a050416b8370a8ef08cc9a15475a70e0dc23dcc7b9116151ce13a8f92a8e33e5413a91aca8df02d40db546d826e15caa35c24d050551a602f8204a85350a42f15467827e162aa32c1930cda11f2a31c637080d51560df9454a8c3071c07e817ea8bf0524391858aa8bb1da42a1545b86ae08ac9a15459837e178aa2bc7a7100151569e093a702b5514e9c785e2a8a3043c095544f82b64e9c2f1544da81201eaa25c1310e1613642b854498cee4d0aa23c68126855116021943580c201ea9e6c27f279950c641d880aa8531cc43ebc88710c51eee3eb87baa84303dc095540f90e22182a06c79b10c1502602d805d036d4fee0cc8872a7e30fdc2a141e38082078a9f2c77d0b5e17829eac0c105314f1633b829aa7871fdc43653b98fde0d529cec0e90d6a0b7a9cbc04126794e46008801d02014e2e4438734a6f3074ca0652fb808a4bea24cc3b909314dc60e69408853b074c14e535583a6503a977c3b727e122ee1dc93e482af06fc0ab48b983a650c245bc783278922d69ca939091670ed4a1a48ab856e50a2454c5cf2841229622c93d491471c549c543e187960f8244dc3b927f50abe16382ae91270eb49e148918bae4e5a447c657277122362e7939c90f306849aa486b878221e242fc03d26e1216e30b9378845f07341174435878610d22f1c5cd0bc50fb61e083ec87e70f041f9430b87620c2a0f8c1cb03e107b60e581ec83df072c0f7430d87620c32183c3b1060d0c161d8830486a70ebc1a9428f87660a3a402c3ad25dd0ef61d683bc89c30f1427043ef87820fba1f8c3c107e10fd61e083f489bb0f1426e44e5878a139226fc3c509bd15be2e7856e8ae7173c2b9447d8ba611f22b6c5cf0ad9200e40288028fef20143fb47ed900a1fb20ccc86b03311ede43587b6906721ac41947f990d6216a3d3c86b0f4d1f263fc87c8801f217c007485390be214a3d0c85f0f4120f642f883c80b3223402c488b911a222a418c88d1061207e446881e90df226c43748439136210a3f0c89b0fc1211e44d8846903b226c40e4887915622a242bc8ab10ad21064558840904f22ac41347f191561fc2438c8b510e11e6e45a879a90ab22d442a4845916a2112415c8b510551fbe45a87ee8fc722d43f14851910e2142410c89310411f7644987dc909f229442747db914a1f6a3dec8a30f791e4e4518792906b228c41a475791761d5a43ac8b70ead21ce45c875690e322cc3ab46a591221a92437c88f0d4917c643985f08f7f21c42f847bd90de17c23ddc8750be106663df81988f3f1ef40cc479b8f76066202cc79f00b1003e3cd800e8f271e4c0075443837e17342f18863115622a4386872e86a30ebc1a84355875e0d521abc3af06ad15c62e785708a6b174429a45378ba214da23dc5d308f511e62e9847888ff174c23f44e3878a138a2f0c5cd0bc117762e685dc8bbf17342ef52f38a264bcaa15c1c52855507e1da941ea6a317549a8540183a6500297bc3c725ed501e1e39406a7b3175c9ec540b83aa502a9fac3b527e9500e1e69402a76318dc9d853cb83a24f2a9e6c1d127994f060e193c08463195c11853ab87964eaa9d6c3cb27594ed635a93b4a7330f2c9cc537780c24dda9c6c3af27194e8e1e593a2a70b0f049c25359878e4d629a9c3b926a54ca62de932885370ee414d42a187720a820f1c1d103c512762ec849c848b0754122424983aa0922123c1d5048d51061e592f687bf0f1c1ef43dd878e0f722c2c5d50b090f6e1e383daa87f0f1c1f043d9878e0f62222c3cb088910fe1e5843e887b0f2c21e46cf83ae1b3a24bc5d9092d12562ec84948937176424d431f876e0c7a191c3b706450c961db832489ef0f3427b4371876a0dc21b5c3b506d50da61da8368840f074c103420383a6080a104c1d30411092e0ea824a85b3075c16c42dd83ae0b7227fc3cd09fd13e61e684f88403074c10044078792101a2a2c5d70a89150e2eb85428a83175c2a04321876e0c82170c1d705c10b6e0eb82da85bf075c16f424d83aa0932204c3c9081110161e4840488030f2420044038792100a220c3cb0881110e1e5844289fb0f3427e453d8bae14f229fc5d70a7d16362ea858c8b1317542c445878baa161a2c5c5d50b154c6e1e5931aa85f0f24a17542d868250b29ffc3cd27fd4fb60ea93eca87b18849db41e783a2079a9adc5d726b54e1e0eb9386a6c70edc9b15335809a4cd214ec201040e18c414e543b80720f4aa1cc5ff0d8d503e088940e8fcf226c3f354378cee1a52a1ac23306d150ce09e817ca863018c3008204a85f01ac31b84088c030314060802c87a70efc1e940218c020084102542d876e1b7c0878320a85717343c585e0a61b)) (q (ReplayFast.packedGroup 6 0x1eee32b87bb0461382e11195a29beb574c6fa8e0b0c2e18546f74e0b9d8a18747054df5aba637d46b455d9965a0ac459955d78a1e380a98ac2c9056a30f279ec7070d8d395e30286c69c6b1aac06f852527e537e601e808b02f602aa6facdf51bf23cf4ae383b5076e0ee472b93152bba378c736803b2bae17f402f8201041657640ee824f04ba38d2aecc20b0c525762aebc3b70772575aaeec3b5076e0ee416d82d90bfe00741044e57876a0edc72b5315876a0edc98a4f3d876a0edc79e9315ab4a394279ed5c7076a0edc2088e57ab4a395a6fcc3b5076e56947354df5859e37d46fc8ec49d1b04041d086cc9ceb02241264dff82f60a026fccf45076e0ee498a81d3035e06a402f82090bfa119c23584511e7a365477d803d01164e6401680ab0aea05dc0754df59bea37e4ad1822505ca39d26fccdf92b4608941728e8c9bf337e410595a29bf300ec6fc95c704d207743e187970d16191c208841d1db137e61db83b90c4a575a6fad5c7076e0ee46f78df51c1a1044ad1805f0c52082c104868b0bfe191c43b8dff08a237e26ffc3bf039e57746f086550f7a1a8c6ff83b70772119c2358e071aca14742ba808b09fa110c00e85fd041157761da83b92bb7198404a824cabb31f0c3cb936caba735a41db83b92ba617ccaebc05f04115756a5a8646aba738546b483b70772574c03c8200aba7017c6b455d184424edaae7c015287d57362fe8440ab9720ec40b4e35848e38d2ae4c6a30f79571e1db83b92b8b18dc0358208ab87006c05555c189024d32ad7c62907d956b62ba93989c6301842034e2b8d1619a2710c61f0a4e4bda70ac04307b938464418668848b0ed41dc82449bbb094c1a48be29b4b05d41d14d699ad23694ad68ddd2b5e38541da83b705ce56947084e15844e385270dc3430e0d35a671895ad1bba012c99a8e1b08d6119c2288d691c5638840bb95bf811602aaadec6130d161932addc17725e909160448244a7cf104431493e6ab731a8c06b84e0ab6f187c021943eab6b1d843b68706ab671aaca0155b1835e068409555afab5a56ac6ee55adab4e384417282ed1c2a049c6d255ab808256a6310933cab4f0ed41db95a58d5a0b6aad1c3b70772017c10055a18716224aacfc3af0e1a21c2acec3810716325aacdc37b02121b5c16883290612224c3f187faa91b52340ee44f38bfe1014279559983aa074c14d44f389e61512acbc7910d2952ee35994baab2b1b54168832d060d1cc63868730a9ff00b430094feab2702740dd815aab23187c9ac558f8d761b0c9f1558da6860a7c11b81f70c1d562e36985510ded52f605f94bc8be320ec2f8558988d641c2ac3d3d92b0b1d6c3b48694ab07010401655818b2a1c2c3be81bf29460e5ca8a5525838602e4a9285e4909302e442488451062218423f87472ae155fe20e93e6aafb05243918588aa2f1df4a8b557b825e55e63868354aaef0e749f755758b2610cc25192c6aae71e2cab8c1c309861792ab7c6d702120c2aab6c7e70fe555ae3f88874aad318741e947d78fae1cd2ab3c21f043244e2ab2d32d0a85558e13782691ef9558689c82672011557e28e858caabb09b41329138aab7054c0aa8f5e95a716542d78ad2a64b4c9413482672005556608d8544aaaf1c2ca1455558da61beaaa9c13902f94b569ef88a5252e11ac96a40e381ce038c0db5551a5a2400c22992b0aa9f18fc2114b1f8b5616b42c98b1eaa9b139c29e52f1a5e24ab2694c42d29d52a4e6948aa309462a4a694c4bd094e34a2aa5c3b5027a06daaa4c13d06dd551e34080c90935542e084950aaa8b1fc43fe54cb873e532a695c4bb094634aa6a7cd4f154612ec5535543827a4fd26a7c4bd097e353a532c32914c955069fa953f8d5a1b2aa9ec1310b3a4f1aa69c13d29a51fae08486d703321fac184553b818a07f414f553981ee03fc01640a9807a02a2a9bc4e70a81549ea93814305b154d604594dcaa1b1a04a865533853206b41925527a70e549c16d55318cbe092aa97c0fd030154b60df84bb294554ae3858730aa53540c0ac4b238b5616dc59155278d661622a92c47d2a4720c44335521827203e40bf551f85a24e32a8ec2d106a9544e0849512aa37037416c55198236150aa8bc5e12a2b1f5c39755138ba20ebc36b82d106121fb43ab54298efa50a2a88c601053d543e1e683cb0b0d5436064829eaa171b5c1845497a68e4fb4a23542180da01cc9959421005920bea4b882eaa13050c0db5507834e4cfaa7bc75b0eba53daa82c7b902b5540e3db87f4aa03011405454438b5e510aa7fc235268553f608893f0a9f7069c2c554f983e60a6c14c876929e953de0f9829f29eb06b419154f389ce4d6aa78c233288f0324a2343f98bb2126c0db83f9283153be01f9409005953b63eb85e0a9d7010c1ed5383828a4e0aa74c5f529cf181436554d584725352a72c84710c9538e42b8862a9c3056c3db8800a9bf0224a6ec03d0159536ea4683d2a9b3071c0be53818f1e4e02a6bc76528ed5356169802c8d5f1abc37554d384664fba1abc12f06ad534609c813b0059533e088854286af0e141ab54cd90ae20b2a65c13d27dd532607e812aa98f1d6c3b18740a98b1e3c34a54c38e321d02a60c6e10ee952fe21994bd8cde11f2a5dc6af0ee952e60e38180a96f1924a5ac7970f8552ce98d849ca963) (q (ReplayFast.packedGroup 6 0x7341318655078a1efc9b88813051210fc21e801b0bfa4eec75584170a664e1470e822304093d262358dc49d6b58fc23596690ece06ac75c86a31caa17141b7965a8f4338ac3d04eb188d63af2715c52d0e8d371622b8ddb0146383cb1f8099266a3b3c2348f430b8a590249fc023020117be2eb85d90c5618a4b2f45298a521d1a1f5d5d503b9028e27c936f0f861e5c10d861708ae1dbc3af85d90d2a028c2f78ddb0d1611943238dc50816132a051c76f0ebe1a5427c80a307d61d1c3d08f4308d23b3a3d0c46b08da3b0a1f5d63f03b20264141936f0f82099c01981c90bae17542ec9645087e10f403e801b0bfa4eec3d0868b182a306c604893f08da3c8c1f58ee08f433d0c234852d1d9d028e3b7875f0d2a13e405185290ede1d7c34a85d50bb210fc21e801b0bfa4eec268876f0ebe1a542ec842f26023c6c2358eb481474dbc3e288830f8e1e8413380330c2e17542ec843f0b86170421e807d029a1c9c32780a3019a13447158f1a88af13e422b95f92ce6185c019936f1d625994781966f1e925952b37c5d52ced599622c966e9d631f1c40685010a52599475884591d9d59e63e4936f8066185c133936eaccb0f4c20e9664a80f188ca03567388ae57e4b398f031c1e012c2298ecf0a5259e2b3acca1056a30c2b39d5f92cea11646fd804b2ce659e6311943eacef05e42e1567588ae57e429484592ce711ac7585671ac9237dab37c5c50a5611ac7a48eb0acdb1764268566b8c2e07722e2c1790baa14ac2e256698a3e5862b33c62b0c52377ca178df6accb3af42298ef4abf33704afc84531b7157e6afc842d2cc53cfe2ea85271e7e3d22b31c5d9099957e62268dc49b531cfc36645ef8bae176431586291b5250bc6de44db8bde17acafc43eb89b60fac3c945698bae176431586291c3a50bc75545678ad2159c9fd56618bae1764714942f1db9597e719942f1dd1587e2eb85d52c3d595e2eb85d90c5618a4716942f1dc1115e22b93352cad100e02885d70bb210ac20144579ba2115c6e0565d8aca138ab2dc6ad2cb3037416f5657acae11ac4528eb0acaf3c0cb2ac4531d9d594e20e8f2eaca30c3c98e564f844e4e5ab26c6212c99500e3569402ac9b010499855cf8baa17649d64f499c42068c0d585d5266a586a79fc73f0b813bfe02b862d07e13b2635184e09b33505c37f44f99b323bfc7a484f908a23b2279ac2232c053c9613f96389dcb01849dd44f989f23b9479244f99e92366477f84f90a36115479f44f98baa175c27c93ff0bee573a78bc5212c393b9679a8f170a663b94b24c5d70bb25922b25d31d024e0c8ab24c0610852100ab23c42d1c29148e29196189b33366479296458bae17542ec843f087a008cb15c60509fd36662ea85d92c564eb46cc4c6b856631aab21c371074d59061429632ac7f17542ec80950cc211122e2c73f0b8958f635682deac573d2478b8f350a663b94b15842908d63b223a3c5d50bb210fc21e80130bea50fa05ec7470bc502ee05d80bd0f2558eea4e872cac7318849e556378bae1754b0b562b8bae17542ec8401080617f400d84449e7b1ab479e4f179e2e1dbc3af96370d2a58aab1bc5d92c6b1a142685633809607a278bca8d1e2d58c62ae884f101158be3b7875f0d292a362eb85d92c5e2a5c2518a8cac5f12f42eb85d92c5b129c690562b8bae17646a08d230946134478b556b8e2255aca8f562985820b245f55627838a1e2c385859507165684b12d49d0e5d588e113943cac43140428296191b11587e06f84feac33175c2ea9618ac3b1aac9ff561b82fa170ab0cc0df09f1585e1e693b4ac2b35fca178d6aac27018420156118efa1cd2b07c72302920dbab06c1d303a208a2a31c06b28c5582e2e685a7116e5826a0b86faac0f14841ec56058f221c1a9bec78f26f9580e19e8322ac031bd410b8648abff015c0f755fd8fe20d52afdc7690d2557e6270800d07e557de38b8584abeb17f410255f38cc2110aaf8c6132bc257bea5a81dcabaf170409f85c8aab304fc2c6540386b20b7a736d35b05b937ae18782069bcf0c3c16e4de3822214fa6ebc093012a0dba6e6c6e92ab136d603084089b57011408080230161367e10681dc9abf15d4a014c2b9856569c6af8dab05d2367a6d5cdab05ea39326b7c78b0bc5357e61595a71b6a35bc1768d5e9b6b30ac6da95a71bc637ac6f38dcd08ce375a6dacdb51855399e01180ac9b6b569c72882ed1b69383671c828b1ad137be13e82449bd7375c1768e6c89c7035c2714de785da119c7334de3876a05ec6d8c73f074d138e35184e29b3f0bb46d84d6590062282615d5a71bc635946158d9f05d637aa615d5a71bde30ac0938de69c0f0e445f14d659bde35941da8e0d074e05ec7034e0d8e7e381e70384671c1956c62ba843e9857359461595ef2b620ed4aeb83a702f6381aaf7d5ef1bc556c66f195b12bdf0b8c6f555b1abae1cfc7034de18bea18143624c2b9bc656c46b28d9f1ad20bfc1da83b707720b8c6f58175074e0e8c13e8de1051630a461583370d7e30baad8c0ed2b6157b63e581eeabd7006c05655e987a650c427055b1864e56c2af3c28b0595579600a80230155578e13a81dcabc318a434495e0abbf18a4aef55e1882a191aaefc4152bbb1a3c32355d3854e0af46224e0b8c52191a6fac6ab27e535a66b48e0b1be9) (ReplayFast.packedGroup 6 0x388c2eb85d51c42187c7168d192c0e389c299856519fd346621684491c49302e112830f06891dce17682f305ea3b4c3b98e1d1d2639e472a82250d5a396a3b9c0ed0362068c095861f00860bb472485ef0ede1d7c2eb85d90ee658741ef842d0e8e390c34985331a5e346469684af1cba389435686cd0bae06ac02f8225061e2e6c16d820103b6302c68fc2332aed1dce2f7841705da0bd42eb85d50bb214842938d1f0d5a1dcc70c8ea11d32017c112830f1bd614cc16e85fd0046111474b821b0aca2e9272dc76f036a017c76847738d5a148430f85ef082e1dbc3af85d70ee6089419e80790686389c16d86c70a660e7434a8a812c52340a68fc0ed0bae068c0d58e691cbe14cc68f8e5b2b9e05fc6b88151160a2c6c21685db1cb9347e2eb85d50bb2159468f8cff08ea10b472e47738a4e1dcc1878e2d1c664bdcae784551c454bde716846d1ad51dce35685d50bb20b74011843f0a4e14842f784170bae17542ec87731c4e38b471185330aca347c67f84751e9310b471247738d5a0b6c1ac82dd003a1dcc0da829c9da70bb417982f50ede06d47438e291d3a3994112805f0d5a3b46187820105b60d649a14e95894a2e52724ce951c921404b0e8eb90a263c7a74ace490a1a141c75e4e499d2a14042fb93ff00861d1c1ed842d1c92141c7214e958a020f6421687471c92141cb0e8e429c933bd4786844b1e75390e7778f0708963ca271bc8110f8d387e257958084634efc1184e1781ba04026b6c61f25ed17be7a48e171da6387cb30842d1d56102c6b68df70bde17f47218e370a523b442288ee89c8700ec30b80a326de144ca6d4e1f9e92385cb318ed29adb3d246b64e179e92390c74a8e1f2bba37dc70b82f508ad385e17482ef1c92594470b4e439e921a3c3af849f0ede1a6c70f85ef0bfa1754aee8df704364dc405184571c6e328c2e285291c863b847688565176207ec112931d1c2e0b9472453719e92387caee8df700be17bc2ff8773036a0bb41798e491c2e0c3c11282db06b20a727a4c5d90bae50bc6b1842b1c4a592470e845d1c6535b670f85ef0be6088c9cb45ef9dca387c6b685ef1c924dc470b8ee51c3e3d2417784571d2a57e42e28eab1dc2119c77455f98ebe1dac30f852d0e0e54faaeac03d1b83022405545ef9dca387c02f81b10ed60b3c2f78e170642081c11182e51bed17be7728e1f0bde35b6aee8df68bdf0bb46e245698c4a18ac3148ee51b82115c2b48e492baa049c70b45698c4a18ac3148ee51b82115c9b88e171ada14b429585692cae119c2f753719dca4dc26e0c62b0c52189470f8f492bba37027a4c2ed05e639247a48e16abbb088cad555d585ca0b9caea4e498bae17647244d6d8c5218ac05183c308ae38dc6e082e505de39646b68e94abab0f0c6e053719c3e3d26112805f1bd53b5e35f83aa9d6b1afc2e34eb182ee170a73dc1b1034603b40954e499cb250bc7094e438bae1764713942f1dad385e2eb85d91cf650bc70b4e378bae1764b0a4e2b844a50026e2c12708ad37062eb85d92ccd36e60e682530516223a6bac089049135b606e817525e9358e2eb85d92c2535360d8876b2c9532ce65982e505de393a659ce7305d2392a651c5252c3131ae10d84f888af115c6ed4c35861e0b6a619c61704365772294c5d50bb2022c22244578146358c6198db91c42115c6e843c38f7e0f0c2948ddb1c4236e4619c5d50bb24eb42288dc08f7f0f0c29481770baa14ac2e147bb90ee190a394c41708223af2294c3c30146358cb1181b10ed635cc3df83230b8a4c746ba82e31ae10f0e05184f90ece1d7c0d5852907861c9c3a08621287a58cc13c93d30416093cabb8d6d1b3a596c32a86130d1635c433488810f96089c6b982ff044635aa17fc62b05160bfc0f643c38a52028c27c876f0ece06d43af81ab0baa0f0c6358cb30f7658cc13d869526860dbc310965b2ba21ca47a18e331d4e3924738828b069230cc2ca8c348e5306ac3b3836f036a1dbc9a187291cd23a847218e2d0d160d241458c368e5306d43b793430baa1ca470c8ca31c6d32ce27c876f036a1d7c2ea8d931b3a1ca46ba86212c6609e4ae893431ada1a546b58ca385161a2c634859518d931ae27c876f036a06c43af876b0f7e0c8c6358d931b3a35cc6b587291aea58cc98e82791ae24d0c6b6869505fe0a2c3458c2c98d71dac3af96330e0e06c43b587bf064613e43b787670ebe06ac13f827b0d2a0dbc98e8c6b1d1e39c479d8ea71c920eec1a486f5194531ae63587291d123cbc1dd868b0dea339a635c1b10ed60c8c7398e4f1c323a7417f868b0dea324a3dfc22328791eee13f817507551a7e16e8370878714a405184f90ede1d9c3af81ab0d2a58cc34f83c31b263d0c13f827b0d163a841b78ce906ea32ca34fc76f036a17546a6868b1b3a09ec9a18c6b19bd0f0e12785d70baa37143458d9d0bde09fc13d95cf1d4e392478187bf039a0f0c1e693b50a46587c7388ecf0d3e0d2430a87ba9b8b164c6a847bf9e06159479445299ba2376c0518d6308af17542ec93ad08aa3702051c0a31b8a115c2948e2b0a4e1efa71ec20b03cd38ae3a387bf88d636e23d0c51d2c3914a62368dd08147371405184570f4214a42368e088a5314a42358df28f4313e46e2861308ae58fc2ea85d91c561e84b348eb11d6a3d2471e85691d72)))) (q (q (ReplayFast.packedGroup 6 0x491a6aac4d90b3a424a695c2d105f1348e33080950b7a110a67fc6790c1d33b63b2933e9947024c2bd8442981702241254b198f0606fc2cb85e110ca22643804b118baa5422546c12d034e516a4e4c5070a26587475c49ab837e05623b9c1bf02b51c3e0de94a68de70afc1648a3c8bdf1e0caaa40bb8b7e05fa02ac4112875014e02980550176363c79f8f2f08da3cea05dc0531e2e02ec2f78f3f1e4517be05d85ef00a614cc30f8f3f2c8e2a3478845f1ac8e3c4205dc5ef00aa014c2eb81a3035617542c780bb0a664cd40bf81990b5a168469f41998bae175458c8593163502ee02a80531e2e187c6c4964708c63c1a02ac0531e2e187c2f795cf1c42015405d81991dde591c2248f068333187c78b8e210176573c299964703323bb422a8f1a83331dbc3af85d70bb2176c69084a50d36350205dd5cf1e463be429996470ede1d7c2eb85d91e2211d469084bb0d36348a02ac0530c3e388479795cf1dea1124b238f0c80a717542ec877300a6028c02a8d8f1e7611449d68ef480ab0154029845719460f0c05187730c2a17bc39480bb1ae236246b396210d46035c299803b2bd102ee02a805308ae328c2f7872907861dcc30a83c10ad2573c05d85f1039200ec0cc8807101e202441a87c90f2e049c379870f043a3a0c73e8e4b1d1e194cae4470f994615a42eb957f283a387437a852b1d0639f4725965d1d111bce10581dd049e369465945f1878237947008e0f1bf6073c29986a301ae141432985f08ddf14ccadc41998baa0f4c2808eb10a0a143c79140bb8ece06ac1b6837102ea022413e950080ab17bc1f1877300a6115c6518477263a0c3c02a842f0ede1d7c2ec869509a101563b5875f0e0e1ca402a8f3b2cc611747864055acc61dbc3af85d70bb21a4c02a86f51a0a343c69585331e0d01563b7875f0d26175c7418e8f1d0214cc3448d0280a71dcc2f7872908ee1bbc02995dd2c6e392430a803907a620243cb880b10a203b423b85ef017606c40d1819880a717bc37780530ee63924394861500720f4c404879708ee1bccaee80548de715a41768c331cb901562f783e30dde014c217847700be1dcc72487290c2a00e41e98807106a379406982e700a91bbe23b86ef1cca0bb4aee8e048ddf11dc02f87731c9217bc394861500720f4c4048797100e1f442ea85d90d5a577470281c905e60bd47438e9d044a302c1878deb0dda080416e82db0bfa4f9c144802306b211140ed8e41111e3bd2029c0532cc506663768c0b025502ee9f393e119d9015602a8de91c32089400a807a80ab0bb470085331d91014e24f87731c9217bc394861500720f4c4058851101e1ec440388350f2a11dc2b485cb0176163c3d0819907e6157c2ae800d00aa014c37980f3037e57742f188610dde33b426f81310f36086c6aa46ef8ee639242f787290c2a00e41e9880b10a2157c2ae880f0f6215a4403879507e6003407986ed01da11dc0d881a3025657742eb85d5044a302c5d286a12b021cfc5d6419981761e843b98e490bde1ca430a803907a620243cb84770ad217642998d6b2c6a191a05dc7731c9217bc394861500720f4c40787b101da11dc0d881a3025601e4aee8d570176386406880f30332086caf28cfe833317bc72487730c2a1ca401c83d310121e5c2b486470d1626aa05dc4771c921dcc01c85ef0e5218541e9880f0f62355caee88090f2e202c4288807106a1e5407683c10ad2175c2e5852f1c3a33b429980d527c20fb41f9855d09be138458889c901761bb437780550e1e1a8c2cb8c0b1ab2066270ec5690bae55fc5cdcb9b0a9e2e726abc14d01e6034406a80d31c32355c72f4e198bae1754709c6ab09fd377e44c86fa9ad757746764d578d5a379a3b9cd5708ee57743b98df29aaf3af42f783c308ae37cc6518eb90a6617bc3948ebd0ebe175c3b581270e0e39e437a821d175601e46824d4d8d5a1b1a68cc2752be133fe6b381511c1133b610d8e00935717bc20885690c2a00e472483d310121e5c32486ed08ee383c17982ed1d1e302c73848738c42088499e46a18d42379417a8e4e8d430bb41758dec89b7088c03d44779c5217bc20b8d1908ee387471285d70baa176405184571ad6148cae78e271c4614cc676843319fd11de2f784170ad2185472184770786115c6ef81c909b6328c71344db878214cc28283d3100e1e5441a84db0f7a1a8c6a68e1288ef390c30a8d190bde105c6ab83c10ad2175c2e585d91c920f4c403880f10161e5441a87b110a238647168e5b0f42389c29984e109be26ac6768d0107e61a8438780bb00aa066620b80f327c21bcc09881bf03321e6c439886108ee178a72dc5d70baa03540698e272c2e384a70cc5ef082e34642eb85d51c3233fc2c98d009c33390c2f784170c2a39241e9880f0f62175c2ea85331c4e0f349da8e1301a6396c74b81531c320bb47928dde9d2f034c0794e5b9ad605440794e43807200ec1e18dde9c6700041e94d199a3238747218e2308a238ca68cce5b1ad634647108e2c9a33390c68c8e229cb738cc72184591c45390e7218e5b0a4e1d1a2f8c5f109c1396e71995cf1ad611ac70e4e439c5a390c70e95cf08d235aa721ce2d2b9e35ac2318f489c4b010c712861f0a4e0f7a712c5ef082e03b42eb81a3035638b430f8e252c0e35ac0bf8e2702a214cc5824e25ab9e) (q (ReplayFast.packedGroup 6 0x44e434791292aee445420b9132acc71a3434584cf224d59863459126acbf37ec51a549ba936179244ec79507e5207e40f889ca91f0d7c048948eacbb200c1de4fb3a41e11ac7d95657865a0cdc5ea565581120a62b28c19f02de4d3c14c564b87ca14dab20cb3f147e0b0c5f85635838a1564a5856218172033c22c847ca71f50ac9c78804a9631e2ca588804ac3f1a04268561997e6585e1648a40ac2b089c0f1560bac160ad41598a32ac172f1c9bbc2c9145d3dce0bd80ae816302c49bb8f72ac0f15646cccd990bc9580e0f99370a6ef188487d826d2c0e2fc431090fb0c3e44243b2875d071630943a08bdf26ee0e2456b8d232c05581e310861f2212581c2358f7cac0f188434691270c3e44242fa95e12c07114488e55f98daa1bfa88dd11b220e1154880511b88a2119c88d55e98592290aaf1c2bd05722e02ac6c4b118115426a848a33058a284aa84c2c705922cca7b9c0b10c4244e25f1c86711161a42058c5f501622f8c3458f7304da095c310826b21ba42f4044821f04920a4c1149508aaaf0a4c1144f738d1617d45f8861f0c42563486e90df2aae08a45ef93770526092404a80891ee557261c58c24aaaf18845f8958d21ba2cfc10a90a52aae4ddc5ef558d8c42087c59f82291f6f0ca45ec81f3147e0ac45e84be3816217d45f1862121fa09ac8768253043e0eec864808904920a4c1148b811b570b0450d4be38eba02c43b4862121fa43b41dd870722661bd45f94be197c20e2c1ba8be297c32f741c08bf481632f840588dab04da095c7db826b29be42f27dbc22717c137767dd84511f6d36ae34585f5044e377430f8dab2a324f54af4952d9ee6440422c8f6e9ee711ac2288f72aa3311742328f6ea7ab440c2358f74a6ef1d94aa48ad707122fc26eec5f50c3e2f7c877846b08a211747b690f32bc243d2058c0b10c4254b487e4c0b88a63f1a058cbe10bea1d94113861f2216302c05891292bd2447c6ee8dab807a5632058c68f0836300422f807701623dfa605c2270c3e442c87e820b0bea1d943ae8bdf0d1e44a4a8c90b927aa447c60587410d8636ac6eec4531efd36aeabb911526ee36ac4039133203e144c02a4c0ba1fa114c7bf94dd1816008c864963d1bba436aa8cc61f221643f42fb85f50be61dc43b2876f0eba54648648c3521b637743a086c305d6407c6d58f7f08a6447c2418ca30d060a5c34e4dab82ee36aa6eec3491bba0e2c5ee4bdfabf22f7aac6c765016302c4ab0c08901594f562fa85f309064fb434193d50881429e07082dc81630dbcaa4814501612f860f18be10d16542410a956104da095c8539557217955862fa85f32ac2187cac6845d0896119485491012b923dbaac6c61f0bea57e45ef958d2bc557e61ba8bf0abc742a485784512bd242b2ab0c5f50be6429ca3486810c3e43bc23584511eda4e8c87955098bea2cfc135826d04ae187c87790bd08a2117460590f32bd243d25f0c1e30bea43f45f095090d1e558413582532192022430f824922161a04223934d223d2f8687e82152172555c864825317c154260f190fd2a1254b6135825329be4322a84c1e3225243f42fa87650c3e442ca84952d1662578caf4911f08a6537c7bf55e98eca120c6eb8440abc742e4864836f0516069c14c8b2caa5b0dd45995509a1fa17dc2fa87652aae4324a96950916620d2486d55e189064e8aae4d4690d024e8aad9c0610809558687e8b3f042a42e45f0d5610d7a2f82ac6c5f70bea1d94aab952daa5a0dbc187957b81ca0b729bbc5f50fa21f2c6dc90c90112092414486811b4a4ddc02b911484d755ec136826b1efd55ee7b6826f21f955de2439376aaaf17d42f99556aac72e141cc8ab097c317d42f9805f28d237ac149952d21b643241a48bdf0c7a2f82ab0c5f50be6017ca348deb052654b486d90c92ac20d241628bdcaac330945ef837b17e1555e149820500360922a96c76506d60db4149952581220922a8cc293048d54262fb85f3061e37ac00e82e0aa0304e407554ffa9fe09b412991aaa9ff49cc12b9190a5f7074c97d4499a7661262a6dd59929fd534e9f1958c8fd717443f554bf8cb2110a17fc21505fd34660198d189d2f1de474b54a78b2a555a424c4ad1091528e2589524a917558cab054438702510a6acc1bf1ab1516e01995e280ab185402a537d876a4df2a25c6132bc150ee05f94bea7ff04dca4553b58b3a512a45bc5cd116d01fe131807e9c3b045c70e49c98a0227229b8c10f2c054ca630f9606a5ef0e14abd5265873a534a447c1bf294507360e6888e900b1e2c40247bf81da1efa8b3c5252b6538be2ea932888ef11dc717503da3520a2c8bb4f498c5218ac8b34f17894e02e4786c1c11126515c0674f078c464f4a03fc07f0caa08ba77ac57508853bbe0258ed382f20402768c0d902013b2637495189d2f1554b054e498b763922744c6d506113a0e1cd8e818466583a72ec089010a4d0a72dc5e31c9f548c23f4e4989ce39023ebc7870cca1f5ca964e43804600540b880aa9c8304fc2c44e2d834a06740bf44f3803a04542794e298cb21112713c62f0809389603281b69c4712d425c84b7154138760fc83229c33386481e82e92035386617a82eb21ad37ee16082c917c9369631581ee9ad752ec16f4d598b2e17822f7c54f0bdd355e6ab846708a249926abd24f08aa) (ReplayFast.packedGroup 6 0x5afe9d3877297c713045f147cf8f9e57fab5ec77d0b4e1782417c82f08fd5ae62d78391271d582eae9960aad6f045427e507ba0e241ec208909aad4f162c2c2814327e55a0e53182bd18f5597e1c39664a83316b4a0c55ed8f165066a298804912f221c44b53bf8f0e17925f1c63b17c54e2eae9960b0c2102c62fd80b0a6e7156498cc4a92cc92f8e2ac8be2a5831dc43b78769064a46a61b181b697c71e1c5f185e4a33b03940db4f49a7161ff2708d03d0d1a461414591b097ef4c647da8fa708a23ea25e8c389271d12ae14581cc87cf05240a084fc8163510c03c80b083df21dc3e595fe816302c4a2184ab07ce1a04ae9868103de184651f8bd105622fc21f3c0b1288612ac0f781d90bea17cc34183e704d24c9c13382931f1617d42f986830512082c308948b2b663f8c9b987cb10ee5a9c705481982360c8a1f3c4cf0162510c255881903de28fc6008c09095a17cc10581d90c221da4ad98bf704523844a2d87c10f861f443e5879707ce3d2432281210a86307460a855907ca4af2708cfdb1fee105c7f94bf78be656cc60085f50d060a241058611052607cc1128bd91c22516c3e087c50f861f443e587dd0f2e01fc1f382cb231a2fdc8ce4e119fb63fdc208861f1f9920660f78a3f1802302425684cf10312fde19886290c8920662f992e32b664b0420b92dc898b40243478ff887cf17d42f986832b660a2495f807f23520a4caff917683df07bcae9868100f2099c13481d90be659ecad98fe32d4e522a0f7c07907ce1a2c2f9960b0d0256cc262965f110a0a24105861117ee2064a2d87c10f96133c8bb81ef257d2066345960b0d02131440c4bf78d16582c34084c50512082c1498bf69033133c7fb43e78c3e0f9a1f4d5ed0f810f9e2f9960b0d0256cc262965f099e20620f7c3e907ce07ba40cc81925c610449604bf7899e3fdc8d4945b277e01fa442cbe7059228da440c2ed23c5217e26187832d7513162628bf7096628d2255d44300f212aa40cd2a50d1e4ada3d1ce110f89000e44088850fa21f2400181dc89571e8cae98681099e17e405894430f4612acae9826504d2094403694190d0259ecb41881889571e8cae986812cf602c4128826904ca510c2fc82bf058229bc255806d2832133c40cc03d0ee21dbc93991ab01120a5442f88188f47026433587692d6e2fc451f8c01056207045e88681181202e425680cf0f4620ac23f83e307ca533c60a56b7a8861da4b0586812d6e580c26796b8a83300f4043941901515aee0e185590bca4cbe99780ceabff18b4aff56b98eba1da4b4d87072ccd5adeb058681099e597cb058681098a1da41a1806d0242586471385430c7658a42a892daad6b20cc23f44c5898a12ac51b56b397aa0b2451856ab8a9e5aaab58d2d72012114c95b567d81ca59f2b57c1bd0722224ab55d2eb200211ac95756a1a3e20bb4851415f90aa4ffa0aec15d0312057ab20c03703b950960789424aaaf0f8c2a155098b5e223c9d3815ea88722aca849640a1771df4a214fb7880a031414c4dabad2a01ac3408e2681633edc85d80b11b561884a4795572ba55a361968a5ca1773edc0588dab2d56574c3ae876904520a4cb4690bb0e0e5a4c37a96a12d5b0afc1608a7aa17743b412b90baad57088cae9803d2d155aa65c0833116c942de10f8213216d0aee16082bb1441574eae982bf05820aa4524569ba63e48c4345922ead1f2e5c2518bb6ad13019c10355e3824206daa47d6892d1d4dce02b8da4816336ac0588fb7291e01e49b95577ad36442a9b9d5772c2a4dccaf1948b2cf65a9e20b9324acf759ec15f82c114d94dce3b8876f007a04a409084cf09164dcc0db548f9b5602c47db8079291d5a9604580acad432a9c15e8ce6ad3b4e74192548f844a17cca475651ad42442aa47d6152cc2574cb3d8681291e522cb4e84152b66578aa47d48f0d0258543b8876f007a594409081b7052a4c04b4256a3a2163dfc229911ead4309bc7b755e39ee209bc88a4dab9f6e22aeaf188ab057e36aab4fc51d0a815a76894826f1ee95a6e12b90bead331e0cb03569782920dc288dd11b223e442c2279136ad1b5a3489c569580d60812189c06706255a4e899825721895a46898868b22655a3e86482551efd5a3612b90c6ad1702b4b2ac0c12ca95a2613782571ed15a1e54884a315415a16894825721855a0eb4184a115215a0e15e84ad19915a06b0485e4acff1b5474b548f834e523c14c567d86b60b7ab3dca87057a32faae9d5d314f20a9452b55e3abc622ac51456778d164a92b31c0f102625092b10d6632c4159a696d868b25b9598e347868d21455886848868b211d3ede05886212cc659a4b20807917e230041b996411f6e308c3c2866b045228fc15881c117a21a040f98c0917b212b419890ed077a20043d388332c413ede114861f0d823edc60883d121bd59be3ae87690e0d59a6b3180b12cd259bab39c7790df559a61b98bf10686308c03c8785064e19ac3b48c01024201b451f82b103822f441de8681100230247138833017212b42a1966908fd59beb319640a16744c410a90b2acd30f9460a5667acae2f6c1948bf2a6674ccc0f747cf8f9e20449c25629ac5228ea189c313040d5986b33868d2cc1599e89c868f2251598e3109662accb0714a585373810e4dcab31d50900f2582c34096632cbe))) (q (ReplayFast.packedGroup 6 0x2f265f38a33095a2f225e5c1bd07120ef25e4cbc717ce2facb7b8bd4965b2f245f24611ac1614d430848fd8a6a2f4c29a8bcb11fa15545e748fd8a6a2f3c47e8bdf179619cc33a86710a6a02c43b48b2d064e0cdcb2b973728f62f1c4988be7059e24ec30782d517ba4ee47178bed0b224ffc25194cca7732f745fa8be10b4e1c349f593b92a2d2cb65618bdf179602c45969525038a1e0c33a85352e8e1b5437d889f10d25c0c2f2574797860ac4518552597be1da4462c10f067a0c8435688c4965b19d45f38b2d17aa1b5425196e69bbf070c25885e4965b24bc33986711262183c3b4810f067a1ab41904ac38a6a28ba47ecbdf179614d40588ac30ce619c43b2876911fa0c9c19b965728f65cdc70e893115924dc43079525261e50940978bdc91fb1e0c47e8b2d158a2b2436a86fb113e21a42d2942a965b1e0c2d48ddf282923f633986710eca1da4087833d06425cdc1678b2d11fa5bf6356860e965b1e0c2d480f1282a2f4443289310fc2183ca9282f895871e0c29a9747165a2b0c2d494152dfa377e5e888651bbe2f52561cac305562b22b7ec7830ce214d405887650b5203c4a0a8bd110ca24bc49887e11132506c37e952504360bea596caab16662cb42d483892df95d1e19c833716652f2e29a8bca97bf582c0588c23183a30445f8974715ae308c6088555066e5ba45ef8c24add3169cb74574797e25d162aa85a917a30cdc5e855419aca59ca496c5ff0c0a1a0a462c6730ce214d405888c5125a0ac4495492d8ce619c429a80b1118a506c158892c97972fa45e582b114712f7e60885a5271e0dcc5ef813d2a815d0e251943aae830e241ba8ac6aa4b0dcc1bf952517b9045e190831f022e0812a92c2d506d654941b64bd397a62fca274c4e90a811ee62da87b8ae771de4b9d56118bc2545c43288630e96226444386f70d165842b9fc1a526a15cf6168886510c21f9c3f7959505160d42b9dc1bf2e095ce6097837f278d5cde0e981d7063d5cc6a0b86fcae0b0e5cb82572da73a4d6ab82c5af2e0a1782b59c8a70e5d21d62e893b50e16215c43a5529a5ee0e140979528ac171a1429a960aac970fdcb8f4cff8cfa33fa4a0c1c52d6514d634086770a6a02c449e894127c65cb43b4964b2c062fc45ec8745182a1ae46118c1d147e0704b6296b38f160cc42b5c54f0bca15ac432564b8a6a5cb470d8677147e30740e186812d8a304460480b90cd61da461187830aaa17944328861105611fc1f19603299e2fc45ec8c15066215aa605d2691816494ab14d0970a0a41dab0cc3971591528e84e868b21354dd634592b0910b0424b2546f3a47a4dd4905456b9132555229ac5350de62fba29ad72d1c365cc4b9686810ed2586444296032d6614d42a796288a6b1b5425787870a6a07141989609277d14d61d884af0f0e17343b2866b14662fac0e180b9294604249df843110ca218442388710f3614d4096856b09ae16345f65735ae5e183ab98c67b0cfe02c43b497312e671aac9ec5731918a0b2449789310c1d5cbe1e683c90a7924ee0eb83cd0d6a183a49cc9391276183ab96c6772885439e873923a983f1c4409b8570982f5cac60f854d182d5cae2ac85511825211642288950dfd5ca6814820d20395c9e05c882eae4b07acab750b3a166086c106917cae471aac36555898a9e179443287e7113255bc10a95f88e8b13a49ec4701a13a56247af46fd8e021d1437e57218e7e1b22462c8c51186183ab8fc4e90a795bae61c82a714d92f4e52082b117a52f265e482b114692f3e5e78a3cad0b5bacb42571d8aae333ab8dd6e1054e310ab67c551105d514e0e2878b0b56514caecc3352b41386e3ae87691c350a8e2548c38816302c433b96cf041657641515719872a16acb8355578222555ab8bc86910661774a0a94bd0b22281421896dd14e95c5606581b6ae0f1e0cb835713837e2812b73c7830b4a5b9ab88c6752db15b3e05886752d9e5b62b87cc39057a292a1c7c559071d5b3e058867700f25b3ab86c69700f25c2e33a84cca83307141c49418a773229c0c493b88a2f03c428b57098daa57e41689607112a062c3f18e88ae0f5c142ee4a37946e12a451a570590ca218c44c88870df61d2c9f55703897a5b6ab5fd6bf0bbd5c062368fd0ad6f150cb5b853cadff023412456fd85564e3c59e56fbad2635d499252bda5b64a7c20892bcadf34ffca66d4cd28755bc62c681a50a895bae13496f0ad275bacb4956f7817e20be084882e9bbf1b546ef56f58e1604c43dcc72f0f720562b79c43324bd5bc68d5825122510e3e1c79664addf1c341a9482f87ca1b5c41756ed8fce0c22b75c25104d246b2b74c38b271d5b9eb0485dca91f523c893820d22ed523e10d8215215d4c9e993948eadcb0c9c38356e38b5e169c2ca8a0514e2392453a56e194ee5b7e1528a54adbb16f4a334bcf97de0ac45e74897912e1beab6dca37094628f2b6cc4cd0d2d5b5e99785e2adab1e9406756d38f061792b68c09d15950c163f187ef060a0a2c1a94a2fabb25b3c151ca2f056e0a8c5244a2f94660aac51756cfabb2284c50a82a514355766aec82b905860ab45e355d9abb20af41538b46ad9b046c19254eda9da5842b65c1090a6955ae1d8956aa847508c2f156c3898e5b0ab64c5971cb55b1e0f98228ad8b563451f56c3895e28dab60c7831779) (q (ReplayFast.packedGroup 6 0x1df472d560783861e0c261960694230e2c1c48a1092b30ac44ac57618032009c055575f92960ac44c1575d91d60acc468575b856230b2bacc2b314895d3652d82b31551314eba68c52aeab199462453f994da4fe45435751ad6a5b26bac8a50ac97592cba856b5aeba0ad41588cd6ac975d6c164975498b319ac3b4854f0aaa1e0c0e18c59056a0ac405b8aff1336334466b964b27b2533c66484e707c612c4b648cdc98b3070c33587692eba4f64a6783e307ee1a0c32d828106e631646228c3b15ba30f426380b909ce396c2cb8c4098b30b244028c59100202e425896b4aebb30fc1648c64aea35d44550575994e60acc54c4c6f98de0ac4671574fa5f25d3cbac975b0ab2314abadcce1056231b2bacc2c9056a310c2ac8c38ae9f5d3c5508559150d5d3eba8855914da4fe61598a4aa5f35d3c97c8ce7056231c297cd2f927f15d3eba78aa6aeaf29e45e58a0caeab0ad46215753838a5c4aba8ca55056629daba7d2f914f5592e3b4964b19fd4b1694f92dd08a24b12ba6c2c9056a30e2ba5d39d2cb614ba7cac017004a02aa7c3cf8705163e52628cc5105622a12ae1c0112b855d26af282de98a7314c1588cbe934f1aac9e744a18942128c25a89a6ade31d943b496f0ae8f1044705501ba03600cc7af572b8ef2339290bd21724761044905572786fe325a8cec7710ede03848ce51eda13e44d417691ecae331d943ae83a10e8216fc365571787360a127d9cfb324855c3e3c483bca9370244b2b4423a936108ab81c78507795bf63178408adf749cc3459270adef114c83b56e7a7961b2aa53c665294d59a6b34858ca8531994a145565a9aa5594b2b56e18d5a0b72b67caf119420dfc57f56838f061e1467056698b1613b42e4565fa47a1a2c91d51e9ad22528c17691e8aa472bc4a91565dacd21a3c34692eaa3d347a434591eaacaf196c1264cf58b2e16a467a560b8b3a336ab04c01303be51aaab2c02305bd54ce3178400979317cc5e4552399d22bfc1c28ca0a9c35cbcab24af386ea0e241c58af2a99b0a0c143839b049952160ea81d105054fa6a8582d1193d4f2e3b2875d0b721d0298cd3191c9f393c9e5854f13594c6698c89f4a79715647275379866e321a991c7850f12344a98cc9e30a9a26da727c9dd0aa226ca5f6c5590a9e32e25e4c5f50d0512864e084a113652ca60de838929c22f2a578c38906ea2bc2570cb2905660e241c58ae096530e241c58b28952319642204a4d93060e24483493b8d5a4f3a442c5af17a102c629a80b1110a19dc4554885816228ba425c7710ede21160438085036d20be25e84a3143d1fc651384a9143d1f66072835b05b11846032840485470b44a85428f977215345d540b180f202c429a8611057e0af455387692ba6580c53186812cf61b541988785152219ac14783871532154425082a28c2314d405895d30ed2580c30882c12d5a297403c82c1065a1b543c095d30d0229bcb3d828f0c7629cc2a888448c2314d405895d30ed2580c673968300f229e4ae98681199202e4335967b051e12b4b678cd6854720bc442818d2cba212a147c769299e091e31795b2845b1e0c3f188950df502c633b86750a6a02c43b4824717be0a8c9b8833d045a533403c970f051e156415e8a4d070e0cdc98c428f8cee292433a8c3b096202e43c186710ce614d4058866b0c225c3c61f85592ae20f94727422d8ce219cc3b4947b12760b3c0f586750ee21d943b7866b054e0a9453788d3017e4de416a8a6706fa08b414787d90fe24e341a88a75025e38bc50242a38a6a0a8c03c8677299a19d4b87855917920af4a429522979315643c18677149230a4ab88939865a1b54b0442a38cee14d405882a7054a5b8452e80790daa0cb43c1867514de1d943358a6d0ab212a449c8a7317da0a8a464c5552dcd0a8e5389717113e1bea123c6710ce619dc29a80b10ed22f7ca99960d054651ecb0594cd1192183c16a8247074a4c8c9f493cb00f25c3c2ac96fa85471a5c33b8535016201e415182a7054a5a345e4560b8ce219cc29a80b1054e0a9446996fc85470a8ca42832d185154ce29a80b1064e0cf434b8bc900f20a8a5e4c49f0ce219cc33b8769054e0a94b708a7d11a2234c30797190aaa153c538874514e50a8e33b94cd179219d4335970f17da156415182bd2a47597c2548a4c8547292461d8c292a46310c1518c3aaa475c9c61f4bc997920af40e29522979329246248c29179230f2a92c595188123264a482bd1191548e52d8a452cfe293aa66ca55057a5c6aa42c2bd066229129dcc2df0649377e2ac973a9b6b2664251898697cf069c1b84bdf97be296415e8c4697bf0a9c1528a7a979b55b41a84bc9838659fa123c65b048d2b0e67082bd154128de13482671ec92506588802c9267095c85e48fd83aa074c0eb95328a6b14d470d8ac2918b36d421746118ed238749b1811b1c4e24ec2a245358a6a2f4c47e80b10ed21844338867315862f7c4998bed0cea14d43358769179e2cb45e68783146e25044628bc8908b21144424bc9978e2f9c51983e51bbe548ca4249418a6a2f3433a866b12822f2251bc4c3146d2fb633986750ed21d14088972f0a86506c00f840497bf01e4561494192825d1a5e6cbeb14760ac45e64939817e12a4417493392661564b958745127124ce5ff89351266153c307874517f5) (ReplayFast.packedGroup 6 0x196c11c8c591c3e183c6ac93fd065a4dc45314e1f8eca1ab41b6814129293566058875d0eca1d04a428cff0d965b9c714852717ed31660588425290a255c5e48683073a089c1434bc98eca1dbc3b481c7027a0e6caa4817d06da08e407d80f529324cacb08954a8d0702fc4ab80b1084a1da43418bc9021e51ec70e952105aa52141ac956503be0a1a5e4c76925f2592c08f86f10386298c196977d2e091a0e3b492f92c9602fc08f86f10386255c0588425290a1d94193833d2e0a153cba796b5299e50449ec94fd07fa4e1c5e4868318b2196c0ef938306e11bc615882c9066e589c56f973b2eda31a208fd77705925d6205fc75d2c96109405887710eca1dbcb4f8e1f2e9a02fc0e383a10e820a1c14285bf1a46196c126949b280e0234a0981b7021e047c5328bf6817f57f42d680b1084a521497c92d52bfa544c05f8a7906fe04bca1297112ea60ebc3c185cd12ae19ac3b496c926e251ec70e81fb059e4e746ac828303b2078498f96e314ea4e3438887f50fee1d5c43486f10bc15b8e3b285b90d76161432c860ea63f4c7c2f188650fc20bda6acd39d059e4b541bf812f284a5c443c18957290a1d943b4822b0cb6576ca4d83512c1216343fa956514ea21a43a28d590a9e5d42b64ca7914924be43c185cd14ca298c36a973d2ad6178c53a868d0b72490205fca4925aa57f41bf812f284a5c44ba983af0f0617344ab8327067a298c36a82d10d761b0c67f8a6f017e1facb6481112ef5544e1bf812f284a5c443c18769066e2f2c3ff87fb0fce1fbca898a63067a043ca3d82cf06a208aca90cf350505544e36a82d12a3e5654184950b06a2040cb64828b2a6e294a70fd2d52c964be421287691c3e0e0438695212a26229c9f5858f0b4e16545388a75027e5182a89d2d52a261e0c2e6866b0ed2567c36986d52d92298cb96947aaa271c341c087830b9a1d943358327067a298c36a95132b3e5b2445396e327d554860e392d50e1a0e043c185cd0cd61da419b81c52b424f7c3ff87fb0ffa5c4444c959f110e17bc36a93eb2d92298c2c78745067a51eca9082dead3f592c4ab80b1084a52143b887650ede1da4b4f974d1c3e071c09e839b2a9205f41b6823901f603d49959499036e584603180c726e224b416e4e1fa5f2592c3c197532bfa16bc1cb971914f2584497c964b2e3229e42a785552e9e5b24538811129fa54dc5378e1f14e95c662d783372c4e2f442a785552d925c4408895372f0a2a7ab4fc75d25f21e0c4ab80b1084a52143b28769073a1d0414382850b1e077c0f0823926565a7cb8c97530bc2219444c978d2f0651ec70e94d4af074be45329782af1b0c9c19e97838df61b545315719873a550c3569718ad3f153c2aa96c92d3e5c42afed78314191dceb2597690b5e59d41ab812f0fea21a43db888f019a1dcaa27c1c3289d4f7e2aa85a72a2d4b56afe8a6a914b4f7c96a88a508da11a494d578b893e1a5aa27c09d0b5a513a7a4c5b71e9135966b286fcaf130e5c53e56bb813a5aeabc3c05703e15de6158977918d23924b5a577387165dcabc2ca750566294abc1d76b140957f69848a669407280c502838514cd31eeafe87e48e6319943984a6398f6298a212d70d08495cae1bf838116011ec63d8887e98df1e14b954aa398de2a8abc0c6c30d76506a501c37b0722280abbfc4a71a4d1096212964aaef31de40e083372b423594aaa5757a62a5d5c6685777aeb20ac4639575785623172b88ca71152a0acc5274c7f865a31fa64ec70b1939411682291b305da4372a37c1c50bc91096b8684249193595c1404425ae221e0c04c80b10ee21dbc4ab88c92c1a1094bab80a7014a071c99584bd00f201b4629802d2d7604e4a375757884a12f4bbe842503865c443c180990bca5d5c43387a52ef20cdcbbb5779884a5df4bab81c32e221e0c2f288670f4a21b44018099019e02dc6228bcb15bd5d5e03c84252e22314c31d965f89aa4b6a5f1c4d5245d1096464960d12ae02c421280a7014a071c995806d293204aa212d77d2e22597c21283372eae29e2212d65f2e22109419b8a78884b01e433597532e224fe45f1863b0f065d4c2f28865103a00f421280ab09aa022cbbac4512591597eb88965f2eae29e4a588a0caeaf1304bba565faea65c443c185e510da200cbab965f11935c44193833d119231ecbbe86d503861e0c25e9680aeef311405b80ce919323247119774a96316b45e848c9ae2202c4bbc977d0eba0cf453186d5064e1d94bbb8a79038a52c4464837307162a5455485bf0e815dde19e8a63064e1e0c3b29777113e225443487e3277e062c0e28e89059e0b44533813d07360db2bbbc33d14c60c9cbbb574dae9a29f2bbcd7112ef25df603c974eaef719ac3b48a0514e2299ca9b837f2ad629d2bbcd753067a298c19387830bca21b4bbc88032ead5de643288992eef57e431d977580f24fe2bb9c38119415d6e443872a98f731ec164975aaee312ec53c57058f065da4b829758a33b4674016576f845201b4104571180f25c42a0cc78b28315c46b8892f89b331e0c369854f1b315db62a785552d6a524c62e576b85662802bb2c3f71d915a3607484fca65f4cbc2ef4c2f865230ba63dd76518f52996532968d14f5299619b8a64aed32bfcbb3c2b515b95d6667482b51891298e52e975914c55d9615a8c28aec7))))) (q (q (q (ReplayFast.packedGroup 6 0x4d0a165c26726de086c3e287dd05955f3e060824aaf9b3974a6e57cb82f64dfabe4c6a90d4e1dd2aa2c6210d995456aa283529d0f1df42d3870d2a2a1772742ce871d0a06dabe3c6db0db2183abe2c6772b2d5f0e191831d0dc65962b4ec6e92d395f061a092eeaf7f1b74bdec3f727e206b424d57bb868608a2b01c6df2c055ee638b87130ec61afc35e96b707f64e92bd8c7872f615ede21c849caf6b0fdcaa357b3885650d2bd8c1c3098e1792bd7cd691c06084479857ad8a4250fababc6dd0a8513d627a858cae230acc5aa8a2905622e02a99d7572e21100620095332f5718cc3ba57a9844e079a9fcc32d14c532b6ace8cac98a7314c9fc57a78c460f7a159d7a705920acc50a57a7968e0ad450d57a5a8c60a7c3409532af4703ec07a83b90c0206dc09d9498af435664016860100be0a7abcfcb8314560b245de579d841a08648a7579b83a60a8200fc017003e01ea709ce130a5d32b66618375195959ee35584f698230b2415e8c109bf759ec51a8dfb18015e6655382bd18455e5e5f996ad19cd5e56bca8be507163012bcac387072a330aa2bc1c1019e515c1de46118bfe1842bc9c07b00b6018424d468383ae042c0878682af2301341ed422d8cba10f20c4c18b031208b25e4c7ff0ff61f9c3f78bc906115cb6b969362ad3b046c764935b28e65a72bc7c7650eb21a52bc6c10f0649014e02984f8af0b1e4434d5783808601eabbdc3c92ef55df65588b85070a2da2b8fc2932d3d5b762d4859115f55ad66a38d510b462c82b4ad207083a48bab41c61d2d6931be3c18c6e89d31b8427456818f025a0aaf0c6e12e3d13ce37084f2a8b7186ca2d55438e2e5b723a2c6e10e8920663748818a8e718dcb4a4dab8cb25782682c39f2a85159e2e78566990f51ccb408d0f0a8e34125aecb5d190e0ccc19d8c748c6318c46d54b89851e2e22643cc87065e3302243c4871c4d3ea6232844b1f515dee317860ea7374e6c85ed0bd08ba11942258fcaaef348bc8a4821121c95ddebbb977908ba11947d357799f5611ac9035777a462484422f8fb49f1b1a041e58f8d15215db63c185e0ae33112c902517d8426087c8be55659ed25592b40d4730aaa5a02a39ccf719f6153c679529ba8e65c647fc825b22513db67b6827504c642fa7b6cf8f04ba3dba7b4cf691ed942f685e844d08be4a6a85ecfd7088e3fba7c6c02527c53da613b826104e63da27b6d0bd1eda09747c650bd84ea42f2bb4cb8d09762e2a95fd2bf250e105c95152bf883a103c95f414b81220d8c072814aaeb349ec20d924caea7103c20e8419257d5d3e6678af70b2e3332b9ec62f091a56cab4fc05f2d3d5cd63b287690a8a06942c4568f8b4216b469951ad807200ec80b4e95ad1e12ec74a50c5a18a46b2b8cd4732355452e10a914aae0b18c410156e7968e52f45bb4b5d96ea2e3c1988b5ca8e75b9c12e9472adcf3dd413190c2a8e32ccc5a08331165d42f6131827721794316a3890c504c63de28d6d1ad2006096c89956e3838a06fc55856c986760ccc5ea56b58c32185489c56a98c2e186c30e92b6ad3f18c4102568da252114488b4b87970e128c5c556818a963402b3ad6a9177959a625a84b713e12e265c78b8b0a9e2e22147c28f0aa215645d3547184ba51c20f2c48d03c946760eb919cac231ad4b4656099a260cc464255fd9f6a1134913557b9f8a09d487d55659f8e464c12d90fcaa433fe4939825f2355544e09885971355525636a8306a78732fc25a8ce0a70708cc09e839b06dd4c7e119839d05014c5644793c306ad4b56a9b85c69e93050cb344e1f87163d245e54c7b86de55ec1b54c418e161cba578c7452e692b863c19680860b1fec3f78bc906091dce2d585e28ad71e0c2b546f1ae1a02fa341c2dd0c164caa212c11f15c20e5cbb4422d98f63a2205fc75d25f2109405887652c961e0c05f81c30d061bc411681c707421d0414284bd0b1e35642f18111021e2194ba88a6311320cb42f7422d8162109497c80bf0d061bc4b2589570ed21dccbb49675025e0dfca128e1f045a0cf4087947b1c3a5484a42865b2c121aecab2422d817e02c421292f92c961a0c37887732cea5da41bf812f284a387ca428a630daa0cb41688af103c2310408181111d125d442a7822c95e31a0c97c80bf01621094378964b0ee6298cb3a976906fe1e0c09794251c3e1aec16d82d1065a070c141822b15e20d447cc87f5019a21a4bbe85e4988319ac2e687832cea1b54ab589570ed21aec67f82d1065a0ebc0e18c41056a02dc96a8cdc988330ec62080b925ab1faca9b96b495e30b4497c832d0ee208ac32d824d29360d4404687f30fce542cb5a812926751dce4ab94850ed20ac4164833715e230dc56f8805025e1ffc3fd94250fce1fbc62e877314c60cf49b8947b03f60b3c9ce938d06a231a411596e303c20a0a3b9c2d12a163a24a8f96b5020654dc63446f1ac961e0c2e6866b0ed2047c37881c70ee659d41c0870d0eae298c0878d592a41387e98a8cd09ab31dc43b7865b049a526c04681b68eaf0ebc36a832d05a21d5c3f687f718b33a245e4c19106a91dce0e187650ed20ac4164838b066e589c61b8c690e1a5db49ef977918b91bc608f964b074e1bc414296752e5608ac3b946838eba255c97c80b1084a52143b887650ede1da45e48683073a0a1c14281df03c2) (q (ReplayFast.packedGroup 6 0x17442e68d3e89231cbca4e9702891b173427485cf093e005c3ad875d0d56174469f8491091913a635580170eba1d643ad85d10b9a127c4d8857f2afa162472081a509d21504c1f8d2d163616cc79085070a0a373c99a8ec089d31aec2e885cd09d2351458d85b7072e0e9c74f457f802e163c39d857f0a4e16ec35c87450e9e06540c785d10b9a351458d8d43072e4fac45787b7308e056a2bfc0170e761d642bf85cb0f221b224d8c495304e4cfa2e5c5d10b9a35046a28d2d0d56575c332858d2ffe3ce479393350a0e37622bfc0170d561d6c9ec448db036126a00bc49f302a005c35586a7091a15fc67685408aff1aac2e598233075123600b86ab302a172c24f983b091a609200bc9b1306e127c4d893570cfa15fc00b98150b9a15d4c1283f7305926c624f98150afe53ec4f385cb0b9a356c4e784e7304a0fdc4d854fb879a0f2c1e496f09ab733fcc1a982b302e183c21b933f036660e43ba457f802e60544f385cf0b9a127c699851d0922609200bd8150b9e173424f80170afe0fdcc148d088cfb187cbf9457f893e173c2e68017302a279c69998250a423572248c3f73039005ec0a89e70b9a127c00b950729f60f3435584e70a720fdc1ff8cf7092215fc99f44918cf259a4bf94017b02a279c2e585cd002e069c0d98491091e5f242bf87630b12139c4e79840802f10dcc0a85cd093e19f400b87630eca1aa424d83f713620f2c307861f1ab5005e24f98150cfa0f2c4f385cb0b9a603c00b83f709365cd42738581139e600cc2440178b966054c07849f0cfa10dc1e580173006183a00bc0170bf60f746ae580f8d5616240d281a9301e5f22c0ac5d10b9a6052c24d8170c1e10dc2c55593915e1edcac98a96b08f119422f8ecc93cf17442e689e7302b127c9ab9814b08b3764232845d1ac238846db58438e2e1d02c1ec5c92af960860a4872306d952ae793850d1d99279e4f381ad304252ac2e785cd153a3524c0f84b91a11607e36e93f0a95760844f381ad0a02173c2e6849f0dda607c68483f7308a52ac9f8581fb03e60864f398210afe60f424f9839092a15d436e81b30b965f24c2158458c3e10bac21c501308217ec36558418796127cc01982ab07f3cb422d84631d76363430f9440b07b608424f89e70afe60e4c12582db05a2a12c1cc7630a72609a2bfc1b3035a172c24f87750afe0f241ff848f07ee17344d89837302d15fe2a2857f092960864f381ad0ed2124c2a158038c3e3572c00c5fb0c1a1b126aed6b71ab95ff651384bf176d356e2e596b71ab61dd42bc8d5db0023b026adcd5b08ba3572b5bc45b300559a630f83df002e183a33ec67d07fe126a4f3d6692ffa1da4b9987692e5e1404b5b848d13ce60dc67f57fdacd2127c24d83f730415fcebf997fcb043173c24f9357304160a625b93571a8d279e2e785cd13cd59a6280849f2cd24cfc24d83f730520f64c1c97feb0775f24355983ab07359a424f933f09360fdcc14845d307160ee35381af0a8160e699f849b07ee14041ec85cb1ab63aecc1c8eb70a7215fc3ba58398b96356cbe485010a063b042bc87750dba1b2ac14c5cd093e187c34997ff30523aec763841f0d123432c14c61f08ba5ffe7668f390a0a143c79385751e8159a62e6849f0cea60e4b34861f306e15d42469829085e3434c1d97ff1d9960ee22e86891d8d59a624f98390d561da4b9786790cfa59a430758378c3e60dc78084471d9960e63b498250a82123467656698cea1da42e694fd2cd160de225845d1d5d5ef63ae875b2f7960d62ff860307fe60aac19c143005960c625f8d26abc3139caf0954d0a7e1d8c37281a5265a183c21d858cb05f3854c14582d897e3432c15ccff092a126c21b81ad2fb6183ac14d8291d76103476d5829882610647544ced834a06b4676858cb04f069c247858cb03b607468458258a7e14f40d687690935608e2e785cd0ba234fc3b493d8b043608cc108d0ab04712e425b8a9eb04312fc541581f8b9a173cc0ec4b91539606e0d68544b03317442e684bf152d53ee24a84970eca53eaa83c5850b0e1d94a8354838292520a4d8c9b10972239ab78d6f10929605e38d871f0c1d605654b84bf1a81604e6849811896e351ac07c769091a1512b34d669136160363328ecc87c3146c02183e0b017102c70a4657809256fa21ac0472679020e2e985cf0106195c21a58098ba6173c2e885cd1a7e0fdc6924e63ac22398ac03c85110f51eee3ca87bab00b011c055580388c23b32c00c45d1e815ffe22d8f409abf05dcbfd451f8a3e357abfecec7083e3aeabfdc03d2b7d5fe6045802cafef049c73b57f5811200b2bf9c41908ba3ce2bf8c5d10b9a141c2ae97e92fdf20d442657ed8c460f72bf5c08501164cfaad7c5d30ba256babf4c5cf0ba2035426f57e781be00b2a72c6dd27b11b8637094ce9b3f18746cf5337809e4cda29bd4e50a6d5f963c385e2afc74e5c2f99468abdb0714af644db8082017c26d57e18d6e1af467f57df876e1b7c3ba55f3812a57cabeec06b2fb9399e00a8e66a003005c01280ac9fbb3f447ee841120015b4604f96d0afbb18dc20257db8dca150abecc3cd09d61802a98c3612a615f3e33b93532f9e0a6aa81d4bb05b50d5e09783572a06564abebd0a120ee113c84457d1a69a5f4422057d58dc21dd43588544afa7228c12557d18182) (ReplayFast.packedGroup 6 0x4ebc232845d1fa11136971844d25ad172e0ea979a8b074d6c63e457d9d9251cc40c45298f220cfc38345238dbe0c82265d4d102f9100ea0d869487d33db48cd910b04b63f5a1e0c3b707720b445e14245ab4e39441228e0d1d960ed43b88761076e0ee476286950d1630dc1688c2c848b3b2c1da83b92bb63ab41f4824504f602647658c2b07720ed4aed8ead08aa3afc0bb95d4848b3b2c1da83c127da091475683e988b235da1e0cecb1c72383412b83b707722f0c1da8bc52b4e0b4472843bf8c56191a1a9c3cf116a117c22d9006839700fc768816526b90726069909d2562143497240d3ac52144c28392aa801f072c27c80d3093e003c704876f036a1d7c2ec869b0d1e0724111829f2ba65b14b2541c983923d0c06981cb001e382405985f50a52112c77c41cb81a613e4347876f0ebe127c34d800f1c121efc3b381a30356072413d827f1d420dbc0c096ce83933d0c06984651b25065602797ec81a73c440ca8ec309f2594c78881c9032a3b0c0078e09078600e427c861507a6201c02981951d8617542ec80d300fa10fc77c84511e8507260078e090786065476185010a1a0722069c1951d86003c70483c30072034c1df81cb0f26100c02b8ee0839358747914195801e3824040c6232c8d003e27c861718d6003c205819501021a3c7884081810210b4761400fac5e003cae78ef90bb23d0c22584cb1e2106560408ec3032a15a4323887710fe1e543e481dd000200dc6e896490a463b8479183f30a663cba040c61d0076003c0ca85d50bb213e4635856903ba1f0c3cb96530c8e1a14b368081275a3be2040c4471e21003e6358d930baa17641a98ec32c923b840078ef91e86516c3e18797087a13e42fa944b0be1003e007861709f1003e6c9808106a63b0c0198195039207743e396491dc20f0405180d3001e015c02943539b2611ac7a1419584d23d0a069c0d501a639a4b1b8f22831312ecbf241358efa53b2099d333045d04161f481dc81e7160c2be852e80b30cb416886d50e1a1de45e485cb03121f7c44a88a7112634ac17b96730df21cbc39680370392144430981050fe64bdc1aa8353032606440ca8133026a195412e8e890eae1fa43f686270ca2190410880f30f521eac42785ab0aba265c3de87930d4a14cc02c4651806e07740cbc7c70f5e03ca082c70d0ef20b4419685cb114e1cb439786d5112a1be430987df1a5659cc28882f7006e2f240c488930fce0c1c744950b042218ac0818197020a1d5c33586870ca21a4c0e48037199e33844cb8cd50d2a1d6c9ec953709ae336c43785a30f7a1ea407946938a2216bc2ac80f30f62191a0c4c32d05a206222e5c7e30fde3162246d47301925f7221dc6dd0a790fe636086b90c1d0f5e1dc867f0ee9005e00b85d30b9e173469285d11a420fe436e94930ba217342e980171a420fe436e97330ba6173400b85d11a420fe436e85cf1a4a172c9ec84f107ae0ff601f810087af17442e685d3002e34842e78d250dc20fe436e93d909e226fc1eb83fb091a2704307981707fa1a4c03a802d0876162c2e685d3002e346c2e58b0f01e26112349c075139d0fe62e885cd0ba6005c690848d0d260fe40d286cb0d561a9c2a043f9891a005c2e985cf0b9a34944e089bf0ba234841eb86e107f6605c4f3858d07f2004c34994e70881279e349848d2e45276e01e90bc87f31a4c24697230dc20f5c21485d10b9a174c00b8d211a3612342e78d25138226fc1fd98170b9616349ec86a70c1e10ecbff80ab07f11a4e00b85d30b9e173469285d11a42127c27393d90eb61da454786933061273e0a39832936300f4bfc46e18b9a174c00b8cef2fe6123470a43d7891a174c2e6801707ae60bc67743d78b9a005c2e985d11a421b842e680170ba612344e089bf0ba234842e78d250cfa0f5c08897570d950f5e1eb95e08cfb127c21745cb8b9617fc33e45cb8b96174c2e68017091a27044df85d11a42183c35588a18d4e4f622e5c5cd002e174c2e78d250b9616f42dd848d0ea71814366467d8ba6173400b85cf1a4a172c2de848d0b761b321fcc46507f1172e6ae848d0ba6173400b89c1137e174469085cf1a4a172c9ac8049287e3924af083fb302d172e6ae93350ba6173400b85cf1a4a15fe09f81c702fd13a63ca83ec891b60dc30f85f5002e4e8c246861f308d12366cd83f988ba35e20c7d5050e5d005e246861f002e1d6c1fc818f09d235742ba93d889d360dc246c01707f2127cbde85cd091a388cc16448d802e1d6c1fc818f091a524c3c8878f0d890fe62e885cd002e60646a0878f002e17442e683f9091a60646a087910d8d0fe60c780170e9e06542e885cd0c3e3574b5b873b1a8a0fe436085bb1a862c6c1cb959327d50fe62e885cd002e187c24f818f0cfa34046ae873b1a8a10bcc1b848f0872276c4ee87610eba172469697ff0cce119422e8c131af2029c0b8932b07f1063e0c783270b9e17442e68d3f0afe13a464793632c224d6a2bfc5cd0b9e127c00b857f1a12174469f875b27b21484bf944e98b9a173c274818f0662336a2bfc5cf0b9a1744bde8d3e831f005c2e785d10b9a127c69f818f2f7a34220c7c4e90b96005c2e7818f0b9a60443c78d4b0afe336a2e5c7530e921bec20f86f88aff228440195a089d3005c274875d0b9e173424f8d490f225efcc0944e98b9e))) (q (ReplayFast.packedGroup 6 0x117491e4ef19dc2429410a90ea9dc3086cbce4ed98c564532765c6770de10cc650d8331142d3b1696d83bf22e53b0e5bf833116c53afe1438089050135d613d8d749d5b1d6cafd4ea1843e08648984e85aa7204aa730c6dd0a8139460df85970bc5323e3888c8e903b13049df8865103a1304aa74e0983865b4a6c5c10f2d1121ce1b9826504d5210629a8694907f1ba4b66483d885a01ea408c5752c211f6e31d88408fab08dc45d464587020b44a8f956d2a150a76315960080ff01fc1058645081611ac2328d8b239e10ac8e591d70c520a7443f87c928b6433c1118e08853b184c105936c80ff0a74322840b08d611946c591cf048a395423691d508b247348eb842b23a6472c3148e5123a214cc03f87db011e1f541f983ed001a11cc21e8563102220fc26f85010a0e072c81948119b1611ac8eb8873227a1f249b795dd219d1f566c5846b10e61f5489e47db9b1611ac74286450816362c2358465239e10ac8e591d70c52474c72891d10a6611648e6807f088211cc1f687d58f2a21dc40d87c91b1611ac322840b08ca473c8eb86130856472c345936f1c16433c10f80410fb501fe6c5846b0c8a102c23291cf23a6475c21591cb1ca24744299862908b247342fe8661230e39842b18873227a51a4144807f0faa1f44408883d0f820fcc00684df0a0e40cca1e936f219d398622c846b1b16473433086590bfa11948e78e031cc23a16439913c9cc34d0ca34487388d6362c43991d69ca311ac6c58465239e0a741228e5508da475422c91cd0aea380c0718ca29c1321cc89e45838b0650ba14ecd8b08d611948e7819f0c8a091422c91cd23ae184c3458873227a3944264934d28920a74730942f2b8a3a149b1429da69a017c0cf819d1c120a72742d449067a5712728cd8b08d6475c439913d0d16184c23691d508ca473c3228459239a3944730848109a1398610591d70816472c705822310fe59e486748739b1611ac8e9868b0c2619142058465239e11b48ea8459239a0854315864710ee1f443ca8bc3230e0254ae08873239539468e9819d048a017c21591cb09a239442ba91d10a7e14cc54c8ba90586335a728c19f033a57cc14e94471c13081431a8e8490e74e1477f853308e656c48e847db90e646d23e6d6d1146919166c5846b08b2473423291cf1c12191400d87db23a602548c380130c2604a403d91b50f9a07b489e4ca38a3a35da3edc45908d6362c8e686450126023c1228e55036e474c04a801b1c12184c23291cf021e1f6c89e87cd05391f6e7048d8b08d611648e686450126023c1228e55036e04848da809503da461a3e6c20b0f9a38e41128223239646d486784170dea1f4ea5b936e8f9b18ac314913d1c72472a322cd8b08d6398489e8459239a11b48ea8e3f1c1211948e78e5126de433c7508227236a07b48c38661269a328c2428eac83db0854345826f0c56184c5e1828b0fa61f343cb87db03da191419895e69ca3382410a868b0c56184c23584651b16473c22c91cd0f821f0c3e887971786191c8c395c11ca2472a750ce091cc2010403d8d8b08d644f422c91cd08da475471f805100b63a848c38661269a328c756d3452bb6092413c836c9d4308545e1828b0fa61f346d24e9f85162d52730ce090c2611642358d8b239a11948e7868b1cc2136c8674e61a6de086c7304e9b836e3a1609483209cd3110c70695f49cc338e48e586290f861e5c3238e51882e474a71fc65d0af2110a71cc4812fb93836af99447087d38262358d8b23ad380e0478485087d374630f83dc9b9359e443f4db18bea591a6c5c61f08ca11b46c5964723c1362e2938d8a9b27187c3664d8b88ca11b4694804313ce47826bbc6ab1abb15d427e4d5b8dbe5f026a4c54b0dfd056e097838502b5323e0df85972fca538c2b847538bea1d4a616c013007a0104a3541b38366194e51682c9170906ce16282c714f9068622784552561000e1dc87610ee235a40d98e9b1e6e194c0d08e030c3630b46c58def1c7e09746478f2b1e625ebc34a828b0d16000c63685ab0cd1323e6168d8b03663a6c0bd8c8e99db149cb904c2d9e6e06847018d69076a0ee4106945b0f821f445e18c2d1c7d068679b81b31d3606841228d691e0e4cdc0f382791b16082c71f828b00fe1f4c3e695ff1db211940ca84271e11194e1da83b90caa194c71f95db1de1323e1da81b31b623a6a635c1811c4205f2616d5db08b23bc20d9c1b31b920bacad38e6098272bccb958ae68367068499a824483433cdc1da83b70342569473041a1835e06cc0d081a9182630b47018621008e3c9474d82e3267a089c7424c598aea459a616cc1301320f3c0ec8c2b035e06cc0d081a905ca049c7424c1388d6362a5e1c28b00fd2166145822e9063181427e42e18bae53020c6d4bb05c104de2198711026e4ffc3d88859031a20c423e4351825e0d424f3c5271383187ca1f4997807e5f9a437c429265121062ac878709825c223f6c4bb294d1fa642088628fbf164c21987b18bc6538c2b947af8e960d523d5c4bd289d1cc63bd87308f5317cc2ff86cc8f270e0402c476f8aee13da396c46308c23f5a370c6e108be11ac97146e1a56e119495146a78ed25a7c19142599efe09647cb46a588ba0d4a349c2771ed51a1e1a2812a8ca305e414346278c3a185c9074623a41648cc286904e8be3) (q (ReplayFast.packedGroup 6 0x95c00542b3855208bc34591d1019a1854205864d04de140443b87cb0fa20f2403081d1008200b421584290a0a144c28782b301123c94a7f82ff001640bcadd91a685ff409cadd917485674e6c23588b519463fc2137c87d101a21dc3e5822f079201840e88041005a0aa4066861523a210ac205846b07a6114413793931fca001c04a828b1f2509be1e4806103a2010401689b1011245ac8d0828b000d08be1e4806103a2010401682a9019a18548e8842b081608bc8bc92dd0c560acc17f864910ee21f43e8880d04de0aea17fc6f508ee5a6a159c2a9085608bc8bc862b25ba033430a91d10816191c43e880d05660aee30a8ff9006a114c1e992cb06a614042828d7725b10ace15491d1085608bc8bc862b019a1854205864710ee1f441e4806103a20104016826f9362022496591ab1b723c94939422f879201840e880cd045e117c7c589b1088e45ba117c2a90d1e0f2403081d1008200b4066842b0d2e4744214845f045e26c404496550d1e111c8d1828b04dd08be30a840b0c56191c43e880d10ee1f2c801939b06a602540478f9705320a2c5aa8007044e0f4c7da85010a0a0bfc7fe88111f450336154842b0852102c03083c9045e4594952862b019a466c0ea84ab1fae09542f5910a84ab372461940cd855210a411791650c5610ac95291d108160a2c066910b2d5230cc128887710fe1f2c3e4800703b90336214822f22ca0a2c154842b254a1a3c34b91d100c20f240e88041005a0acc7eb80cd04aa0aec52b42b3879201840e88041005a10ac34b965504df01e45aa422f88520acc117826f04ae09b42fd95771f1e3c948c745fb885610a403083c903aa12ac7b785eb8082183401644ab83aa01841e4803d2fe908be159842b085208bc0ea84ab220617ac271c44b220108be8e882a90d160acc2718613081618ac32388770fa21f2c0058429095642fa005c28b0caa3694005822e8bd710a4215910300c20f244d8951889570aa48e8868b0c26102c15984e30c56191c43b87d1085610a403083c903a20104016807d0bd626c404493390956112c42c85fa89574a4425591968bd71a2c309840b0c56191c43b87d10bd63f345e1860d232d17ae03e840b0bd6183604a939a8bd71a2c309862b0c8e21dc3e885eb08ca21647c745eb8caa11947c744e3885610a403083c922ba42a40e8844b22b626c48524477844e56aa159c2a90d16184c8e8842b0852102c03083c904d20acc23b81dd0f821f143e1883511061e5c32686470dda17ac315866922ba112c230872722b645844d8808b194618240eb98010886457c89e85010ac6138a23bc3c900c2102c214842b23a20aa4159803d0d16184c34b847722ba18ac3068647005a21dc04487d1232e0a2c9a44477806e0f24030840b085210ac8e882a9056600f434582450d2e357423b90250c1a4d7c0164d5d8d1610ac34b8429081618ac61988770f96001c225828b0bf6183603c89208bf700f403083c9136200b40449194856709a430982b326de07747c18fcd005e18ac61988770f96001c225828b1f9646d47c742b38d16184c3e187970c8e18ac852915c855310ac21486e108520aa4b5491d10856102c03083c9007a3a7c01681d5056617ec01d83d3101e1f240ee825104d246c22fdc1d50d2e4a8c95b8f130d1a511c47584a713850ace0ea869705660a6c2fd92a3256e1a3447584bd13e117ee30685fb1f1a3842159c5010c1a17ec0ea81d91e2638446ae826908ba4b6c81e851312560acc8474d5d8a024bac282850f25ce35749764f1383aa1a5c9519163256e4664346828b12a93a7e0458e1125463a3685e92b69c23384485e844725ad3846bba92e285534744215842905523a3470886e10116021c7898e9f25c65dd49514e9f8d2e01e49a78e9e9e2713e4b2e8f130d1a4adc7a290c69e2713e47894e1180c20f2470881d12b053c4e9518f13218f144c9ae96209d1b10ac21491cd085610a403083c903a201040168085011e4e6a708c50108561a5c2148061079244248989661218e1414289912d203a1aac01f899703aa17ec49e82b39d1a0a02154c061079247540e88041005a0aa41598601053e0a6433d862f046a0fe405842b3a666474403c82b2855310ac99983c900c20744020802d23a210a415482bb25ca384403c8b4ca5cb0254044939a8577180414f8299046a14d2154c2c10552093c02081d107920aec52782270c020a7cb3780b08dc31b849729008a6670f2403081d1008200b4215869723a210a49998079269e4b9637092e51fed4d3e044965501162d5481e90bd88ba42f2999c69725c601e474fd1851452033480480892caa3a7c8d852e58dc211747ea51d5885610a48e6d109224e117489c50c7a27201841e482572916431c01e91cca3a310ac214904f291e3cbc22e90d8a39b02240ea802ca36b075404a802ca29b05ec9a750d9a1b2085410d90b8a1b344e41069184a17b112c94c50a588ca3e0a827c20b2b553db67b682ad055629c27b6cc3d0586293a7a1cf490b8d3cde01180ca9e630bac86c4f2f9e5e42a410a91089e5f086c10691629e573cac10d820d22d93cae88e821521593c8e2538cc68fab18143ea4f11842a3df2784ca770a9e29ca157c2af1e223c22790c99b058e2342788c2ad055629e2784ca5705863112783ce5d01593bfe2538b949df3) (ReplayFast.packedGroup 6 0x216421586970852102c1a0944318fa0a1c8e883730be22e045db93952bd922e614b88b8953f17d472b48b9836a090c42c842b0d2e01841e48075005a510c425c23505050a5e0da8025048601841e4803d0252048414b802d1096397214bc859048606d401e802500c2049c09481211cce22e431b93b1085607ac4488e2b285a0c5401183b907920a5c0db94d101550a5e31b81eb11220ee40d3829705224ecc07582812fb21b2439c873d0ee922e60128127013213140da832710b210ac34b842908164744a8685f114522e5c05c88b904664c7c5c08281177e0dcc78648b988561a5c5cb80b901320c9c5b88b81176e0dd43c594568be32d54b30965d0d1e58842898882898b01e42158697115506d601281b523a210ac34b80792e21126650682b115bd0fee074935a836b0894a39402580f2009205fc451243d0096262842b10b20fec0da80bf07ee12642c18c7d26c603a435a9473004a090c34b806107924e74a218233263e0a04141839b2cfa0d7404c89b12902328c45c85f10c1922e61618aa92c4e2a7a2f8ccc914f202e4674877915fe06ec25385b72dae3382262c42b07f600946dc43fb817e0fdc24c858318fa4d8c07495c707f6175c1218859085601841e484c52cc25a6c03a802d11720bccb10939d028a4d72262c0bf07ee12642c18c7d26c651cc012885908561a5c5de8b81172e4e7419b8b81288628a4119931f05060a045df809906e63c5a24cc0bf004a10ac34b842900c247440038819022a1834b888499098a067c09580f70be259d41a98bb70aaa216a2f8cb672d3512661e48061048610ac34b91d110b2009405f80072e22175c08a86692886008c4cb84eb09e204ac0cf8299046635442f840bf804a10ac34b80611aee5bf434080bf093138469a6829a9aef35dc0038023002a216411491d1004a090c215869700c20f2470884090be617fc9959711053e067c09580f70d953846a8697109aef10aca178d77268e372603c94729aef009442c842b0d2e10a403c8d772cba216c7508bbd066e2e026bbd42f00f251cca238095091e35dc6e4842b10b210a4708821b241e48bc22e92429c2343b486f845d21c93726012842b1b731a5c19c860c9aef018431b93bb2b8e0094121885908561a5c1e48d772cc25a6c03a802d05e64d94b104d77977a2ea42a78bb69aa35984b4d8d2785e65882012c0790049328e5508ce11aa20e2c78b8d26836b598410c969a804b06d40f580532cde31f4a398637048610ac34b8061079201d46c5942d288619a4a6d80dd0256067c01241b584860f240038015004606d499581c701ea04aa0dac025033e06d40d68d77000e008c42c822923a24f74121842b0d2e01841e4812b2e22265ca8694e5081217cc2ff863319460f5a6bbc1ad033e0f24121800700460184742424383a600a40034025a7ba59bc03c8025048618dc6bb4243acde01e421586970485369608a8e609aef01849dd966f27ba2164215869728e631f4bef878d288651dc6bb803d074e0a1a6bbc859074e02ac1434d5d8e0e328e3c686cc893351cc8e897108487474414f9710804b10ac03083c90026008c012800703d618dca398c7d00a622e4a6d9343047e5f7c04a80910486525c3c6849929020fe42c18bab8d5613f25aad6a92d06442c3099108954f1adc35e860e910700ec553468f91061a3cb3b4aa7a91a0f4a441d2a30d1a4ada42dd22b1df2482a42cc0792b551836306979e8cd3071cbd1812a8c1b183416382c514f5183655382c319cd18260cf812a8bf75e5cbcc96ad2c2d0d4e54a8353173d17c6b678bbd157a2ec45cf9663176d17aea86934c898b0a7c9a2876927b25bf21a9c2c319a10bfe16382c916f10aee1cb8ca485674c1cb7d42a98aaa151c5d5426f84f207a212bc73f2a8908be13c9614819b1e5c1df4007819a09bc22e82a904de1a3c12b822f019a18548e8840b00c20f2415990b90c56191c43b887d0f96203422f8f7f095643241458007088e116c1e9911f226e14144d8808b225e182477a42b3855209bc3478257019a18548e8842b081600ec159845f07a6111c22d85010a0a144c15d862b186621fc3e481dd10b6099417f8a371f8e0d4c01f8ed285ff12ac8d795bb20610aee8b791831aee45ea159c80f10121f243cb936f10b6191c3158f8b095644ea137c257045e0aa4066861523a210ac205826f225245e401d862b0576191cb00969b05fe203c3e4936f03ba0acc26242ff8c2a0f4c289812721210aee215912900761854205887d10fe20343e482bb03ba0ace255968484df18548e8842b0852102c345826f215e18ac32388770fa21f2c00590c309564f52137c68b0c2a09a401d81dd08a2119c3e387c3101a1e5c1e986470a021414315917122d635dc8ba4257845e0aa4066861523a210ac205965d04ae4b748918ec504d200ecaf742578856597411782a9019a18548e8840b08ba44cc8bf803b0c56191c12a887f20061f24255969303b908be11780cd08ba0aa421582b304ae45cc37a84772291095e15982a9045e1a2c1e4806103a2010401680cd0c2a10ac8e8840b0c56191c43b826f0fa21f2c00582570dea144c17f902f2c46463217fc42b085212ac3064257885610a412b42b3855208bc34580cd0c2a474421584290816193443b87d10f960acc8b9800b04af469425585f08017)))) (q (q (ReplayFast.packedGroup 6 0x31f47f28e5706ce1dd43bb8791205e076410d845e9f97071caa5445f88be1a5ca458297093e28d45198fcb1479117e15c82c317ca2fcc5f781c308bd0d9e63e8e5716221a1c32f8366a05f001c0dc8f8f1fca018434b807b09b638e40219027aa5a5a8a74dca3505862f921b3cb110d0e389c1dc8d6306cd1a1e9e2848d26850d9e2468c7d02361a1c125836506ce3a6a7f2c03d286918c63188007185a3e3c24681b916221a1ca3b97dd00c201ec26d803d007e010c14388a51cd212042bf9381074d3f2e0e28d508c6330b40dc80071f1e136c030807b007a0a1c2468e2718fa046c72b8b1128ee0ee46b194370f1e18c40b5881c9f2f0dec9ef4f8f8372001c6168f8daa1a5b62669c5590aa6334a762d71d19c5389ea31950d2c251a1e009943488471c34a8a41b9800e30b41dc8d6300c206e4a868c8f2c26101471381a7033e06b42f985fd0bfe18cc14d944d002a00fca21823305be20fc21183d70d0e53947c58ec52a6e1b327c5c7170d7e13f2211c6870e0a04aa0dcc0071e1a06e4211463182363a6c9ce85408847001ca318c7d185a18c424683e3288651dc7c1842329ca4e74a164f839c465da2211d44328ee108c7a2cbb71e27289c1648b7e884718347a28f13143a286c0e284229e8b2e345c08b71066e0dd4b1a4f1383860b242118b749e1b0104a1a4c8faa1a389c14f481da5aa172222fc4c31aa106e640e81b9000e117ca318c7d0236395c2a08c2d2fba511c030807b28860d4c009803d00863c4a40ec00708be518c63e811b1cae150461697dd288e12341dc8d630a0220740db80e30d5613f42c084d5268d2076094944328f608cc9ce41b9800e0f8c16282c7191e3c340dc8a7714da154c40e4f0d991e1404003845f28c631f408d8e570a8230b4bee9447091a074c1dc8d6300c20f240db8091132e04ac9d883410c1a3c348f44c8f858e0b14003845f28c631f408d8e570a8230b4bee94470c6212341dc8d630792323c0db80e31e8a024402197a0991f150426b81c714ee2814a218a6d14e21304119953714ce29d40978c8e9e8b0b1c162800708be518c63e811b1cae150461697dd288e12341dc8d63036e038c04884ab288629c4789c2372a6e1474788c4431149117e61683b9000e358c030950d1c4e0a7c0d3819f289a00f40218bbd1e5e133c22f4f0d858a0b1c536855714e130b6003947300c201ec7868c2c88bf117ca474f0d8082010c797803d177a11ac86c4c2d800e30b4b88879116221a52762d3c90e4a38c435894e4985b30b45ab8a2b05622e0a616ca2f00c2001c03d8041007a3b1477c8c2d050e0dcc1ce89db1e1a221650e89fd143615644424f0dadc61e0c25e85ab0bc621b44018b491e1a0cdc1de4f0d897a1e0c7864b4996ea0ac45a44f0d968e2ac405b96ba985b0184003807b0082010c01e8c2d05063bd6aed88a4985b0184003807b1d8a30b4b884e9f9d3e2862616cb11185a1a542fe875b0f1e38c42e394930b913bc62f985ff08053b16030800700f6010401f803d038e3a3414383730742276c786817f027e3b145138a250b2a3bc2762cef51d8a16545be82b116a13c36003858f1de23be65138ef596a60ac45bf4ef19d8a287450d8559066e4e3a762c1c31d3e1c3476282b116923b862618ed38ab20cdcb324ec596ea1564a8b4e9f96d20ac45a249db93b628b2746c39b28653a161918e578c661ba47184e11a6ba05fa211c7870c7615642114db9837e165ca114d779e8a11ac6ca4d518ab219042114b138b2616b42d28b1299d318cc36e8e309993000c20e824499473b8485b8ef0977b2ef41068f10977b3e2410d8f66974716ac2d28ba2962319d41234aa9857a2dfa4edcb5905622e1248ac917117e0ac448a4941908a5c52441c61d110522e6a8688192dfa102414f863329e917c635586cc8b072aa41618ce8898b0b1453843eb85863382189c2b9057a2e0a14bca7b14560adc52041b5862e46a2012c78d0e0d001e0da8025052e001c18984290856001c42c9661052e1314012840b024e17c4b1091d127620bb49814313844a543425d84bf094a2a3a003c025024e001a121ca3f2b1a3072003c007041610ac34b944300c2001c8e8863727760094715820b06260a5c0da83b904862164215842907920fac9a3939b13b650bc2c181290682211401680ab09d6038c148828109c70e8436443eba3a2082c121885900c20f241f5942f0b064d3414189b109e24eb21f5d1d10c6e00941058313036a0ee4121806107920324a2382352be601d40948940800f0a5c012842b0d2e001c1128a29097a5ff2003c297098a06d4214885916aa10ac205800700460fac448847b88f6442c223911e88f7117427143eb804622449cd95e508f60fac22e844b08c241ac94b817b05ea491a1f5c3eb088e220c968851321110fae8b283eb20ed11ee23d8e8c912354345488e1088f7117444192eb0a26428a14bc079052d0fae315803707d50a5e262802510b210ac214840b024e0a5c8e885f108f50a5e01288b9024204a40118297036a0ee442c842b0d2e07ac31b889128860a0c11b82912e3e2c44071858308864cfa23dcbbd19460a5c26281b5004a0c9c42c842b0d2e10a41f191d12a1a28a459f8b97050e02e41b98b8103825c0c400883308f610c49cd4ca388561a5c3064bbd804a049c14b84c5064e) (q (ReplayFast.packedGroup 6 0x50ec397898706e61f140d3819f166214ac0be4b31933204dc4a4877d038602dc51b4aab93321df409b894906ce026446980b7131f070cb6b48298a8e20a2412c825133a263c24f848d1b692aa61e5848d2aea261a246c3c9079612324c7caa9133216ac3be898f0bc52aa64cc85ab0efa21244fdd75b10c5263e0e188d292bf520c1c0897290930f2c1e6870d109117862d781bf0efa151c9da94e30bc124c64cc81bf0efa16dc0a68727004e0f1c00c83cb079a234c05584bd114a178c2e3886329061ed40ad8972904b04dc97e43af875e20944894829ae5e263a18ac315040d209e22892c6904b27dc2cb89ee8d8b0f2c1e695f688e302740dd83c707920f2c1e685ad0f563fac7fd8fd31fbe5afc3c1877d086614cc28289fb13de27944eb86dd2a990ebe1d785a30b5e27a21d7c90f0b2a24320afc15f0b6a16bc4e8415f9212169c487413782be19dc09b415f9332234c4398987094e182c2fc83cb079a070c554858f02be264ca418973075e26943be85e310c61ed4238815b120a16ec362415b813a056a238d7c5026d0ebe1e683cb02be264ca418973075e1754554858f11a6070c4398987094e04dc05c85d307721e3c71787170b7224143ba898b013a04bc23889a10f065b5a238d7df0dba257c4c78547021250342ef40bd904a20a44158867017a11f20afc873130e10cc554858f11a6070c253813701720f2c0af8b310bc62184431882b10aa2aac413847d27fe24c4238874d12e6027c4d2888d1fde2414136839f1f752cc63bb9436955721cc4c384331056215423e93ff0e9a25cc44682332e2e24120afc8d3038621cc4c384a7026e009c00c80ad02be02aa554c8d3038621cc4c384a7026e009c00c8367015a02ac210899302bf50dc2c98873130e1ddc3ac85e3270621840af8972951b10844c948b9879a15642a689a129ca263a3dcc0f10f7104de4ce88d3058224c443989870cda12cc05c83c70796266426881c30f0e22e409b89a50b564e6c51bc0992dad04de4398987079a38bc932899312e6164c09b48b98f0e234c0e184b3017224142d68885813a5b5a439c68110e521264b9870b2906264a1f2c3e528fe1534424487387920f2c064849c88bf117c40fc60b0bf21b323efc6dd2e5d1f161e483cb0cea1272343c3c9079a378a27bc3cd0aa6155c2a489f529ca277222fc78f09ee531c3a0876508be0f1c34388e907a212e49504687884227a420583c707920f2c1e684cd07a2127495381ad09b215144ee44f7884216942cc89e8891b19d424a445f8aa60f1c1e892ac884304fca8743a991a624c41538948871f0b344844367878e0f2c45242cd859a04fc4e6813d12ee069c09689d1131623743c581c50e220d9c4dd84b10fbd0d9e1e483cb093a1a0433a894d056a274a189c0c926810b3630585f90d9a182c2fc86cb2a1e2734305802b059a259416e8d0512ee1c4416883cd29ca262c4e5832906ea274436b8bc910090b363c6860b005650b4a6182de83731ac427b41b586825142003cc2d03725f141668007185a0c4c22f81b916221a1c3188e270772358c030807b007a01040da819f0252071c9a98c7d06ce4d8c3ba878f071e10841d4826a88430d64135438f84562cd45a08a1316662cf45558b430ab2130c1c8931521ee0d6459843138c66395cad9824b98fa54320dac061000e01ec009845f185a06e458886870c620ee46b1824b036a4df4be941b59426358c588806100f600fc01e8e2716862cf45998b41166a1a1c2ac9573036a069c24680c9166e108419388b928e106d6436880310c21fbc08883b926a64cec63e8313166206d4aa5832115560c9cb57431386f6207a125c0071ac630b41dc81b9162218c4030807b008200f4166845f1c4e0c4c1c7950d01920d9c99d87750eee1e3c1258b7516fe286c5c285592ae221843f787c516d221cc40fc70d15191f161dc8e272676018403d804102222c443438d632a960d7cab190f6849706e40038b11185a0ee46b18631071e54341b387750f1e389c064845f0d0e018403d801306260104021803d02220b3415e8a27145a092c33090268497092caa58884871f117c0038d63185a06e4588863100c20c4c20297dd0bfa323cbe780b526fa1f1440f82bd143e28745138a2d09520e3a40fcb7516fe286c04f885e8f8b0184003807b007e30b4713811106630c9c09542cd88be001c61681b9162218c46b18061059a54346478405016a069c0cf807b0bfa18cc01e803f2f9e4df43e2832711722d74a38826706263b0c42f83308f8b1f145998b3516862d0459b842116791f16132826706261f145548a2686270c4c51547c58f8a0af442f8b748f8b287c50e9373143510862ac93732d720dcc0be8aaa859b001c3e28421059a00bca1a44218f8a001c3188fe503b2117c1f186170c3a522c59a8b3d1682156437e881f08411f16318845f0f8a1f76599833716811f160038c2d1c4e31f419381b916220ee46b18e570c620d9c3ba878f0d0e566408d8fe500c20f24132826704d21f147e3866907511f16193936306b23f1a166c1b9000e30b43188fe508be1a141448f8f024e4ec4166826904ce28dc1768fa2859b049c0ec8b35167a2ccc5a081dd0ab21f143ee82cd09863864b1a4f8f8372001c7f286971c7251145fb445f800e30b40dc8b110c620ee46b183e31f1e) (ReplayFast.packedGroup 6 0x21242b988b91332275a45cc94d0c1617e436388490ac615cc4db860b005622e416e80fd1663071c0da48b98a5622e2555c99913ed2aa61bd80bc929b21242b18573136e16fc4a684f70a8e26cc05e8a8d80f223a44e2c2c3123d25364e8854d135202f4439c07911ba0b0c48d4479817a07144e98189097621844158855129a21cc4dd946508f121ce4399532929b10cc4dd8873129a0ad446e49b7921e151c2a789091222266435f8912934b0f241e583cd259a14cc95d4999871602f22b1c9990ac61a1c4ee85550f06272c4ee814d0b1e0f2c1e6815713ca171ca418979070a4bdc38689a482af23842dc89d90262163c1e383cb0f56027425e815705ea409a4ccc843133122e645c82f5126926664248572930f0ca44c3499387920f3482c853320bd158e34388490ac619f44db85738ae626644c949b7829a0f2c1e689c5017a0de44db8976938b05341e583cd0a8e02f41bc89b712f519f60a6858f07960f344e589dd09ee26b405e867d06f225e44dbd4830b8519f605e878b078e0f244a789bd136e27144ec81310cfa36e24e2c1bf07960f34a418979025e128ca1149b7878e0f344cec5070a26492a2b1c6870b1e0f2c1e68563133a27744ec94830b7225e44f2870d25ee1df41c289a58fde5aca4cec84907920f344ce8993134a14cc7b882f50a563d5a4d2cf7705ea14ac7ae499d908626724d0d2930a664a124cec5731333114c4c1c3c707920f349258533248925664de894f91c221cc158894e8ac7260c05e89590ac6053475a499387920f347dc85331f7d25664e2887312b223c24c5c3910f1606fc2f18863110e257a4c1c563029a1a1c2c785c70ade1afc4fa457387920f2c1e692550a6649822b7c0bd094610cc0df81310f16178c43088550ade20ac23c456f8d7e278a23cc5730ade1d34299847890931a1c30585f9109236a24bac54d135125a640289f4911b06f4098815890932234193860b0bf21cfc3638849285a25d41b980bd129627644b4950b0fc61fec40289e892eb223439f860b0bf21b1c424942d064e0dcc05e8983130e27944ba950a930f163cb13895f115a1f9ca8589dc930725bcb13896a92eb163c3f287e3110e1fec40289f712bf1c2c3bf872e92970f2c1e694830b760e9a424c60b0bf21cfc363802b109122364a5873f1119252e30585f902f205cc2dd85bf0d8e257c4a589e513ba27640da8967017a25ce194962692bf182c01581b505b9252e1e483cd117224d417991b70a6646ea49ac3c9079a435429990d091730f241e6903b0a6640d2414c60b0bf236a2412c27521ed0c7e36f831e8f8b0b3412785f900324cc2166c3cb059a02641e387a48a3304f41b442cd859a17e400c85192679181e10f914a8a330b3401383c70032089c28c8fd1241602b413f88288a33181c03c82cd0446089c49a88d70a321f1445c45198446089c2fc93d304f23ebc7c38519104922e68fd85190179181e1668227078e0f247ee92170c0e22e4469d259082249ea45cc2cd0bf24f4a206d2bd081a106c961482d859202f2272c5d10b9e13920d0c1a125290b361e383cb11a622e441682cd12934ab4967845125d10b3621083c7079a0b342c985a512622732166c421059a27dc2cf89e8859b006401380ad08420f1c1e683a113d21664166893181fa14ba482c4bd03864cba416c8b911a605dc41683c70796241417a90712106114484e49059172234c0bd83c707964934931845124f9234e0138019015622e61e383cb0f4b55443d2929508b23f42446c3cb079a215e2e39483074d21261a082dc90870e2405e482d879644641e3910508a244ca3d2c4510f4920a61e386072499209609b894a8f8b02f4baf8a4d07160dd44dc926512e91e962358fe88c0f0eec05e4231846207722b6c73f0a5d14a636f85288a330ca419b89611ab626da237c61d03b9117e9bd83d2875318b4bc340bd826e255c22f89a5026e252446980b7017a11bc2c78999038620941d489870f8a123426481a7033e260c45c85df10ce1e9428c898b0b7e241404e80ce8a33117c4d289991172163c41281c30bbe219442183d10a02163c1e583cd0e6e1cfc28c858d01da586a1d4c8d3133220940e1846f0b1e02f422f89a5026e2524305802b075215b44c9943b08665be4416882b12e6215c43085e30bbe1d0c3c1888d1342241435f8d0513160b7436f88288adb117c4d28137004e181c1e583cd2906093439f8284875304dc1d4446f86ce02f622f89a50f1e234c0138019015602b41d080bd131616fc3a0871912e62664412845f134a16fc1e59543132604dc4a485932df2261c3e281a7033e54ba05ec3cb08be2694aa18993013204dc4a480b71332070c41280bd130e11bc24684c9130511be09b8949016e0f2c22f89a52a86264c4cc81c3104a166445c932e817b1664a1d8433105a20ac05e885710c211bc2f185df0a0a1d0c2b6445f9092117c4cc8931120a163c2ca8a8c909326644698825893e131c258899d091a261a22fc9990efa24c44828849026e2524412898b12be10844c988d303860ad42f1899d10c2218c41588870e5e0dcc22f898328762aa4264898692bf20944cc877d10921c9c1e583cd11a6070c2f18863110e1cbc4af85c0904b234c4128931120a2aac332899d0b76264c4cc877d109204dc4a481c30bc62184431882b110e))) (q (ReplayFast.packedGroup 6 0x2764a4189792cb654a4a1682d112cd11e6010890b071e272c4ee81bf079a055c1e3852f01da182c2fc89e30d8e4c643c186c513b204c42cb84211086508a210c49f11810e3e4ee85010042242c01580190b52076e0808157078e0f3409b402182ae0f1c1e68421095212840ed89d9139627742c88021026f4bcc8398507254d008625084a902ae076c647807913ba10844ec89cb0b2200844b3891d0656049c0ab83c7079a48d4282920c804301e448e83410dbe356cb02802113c20b1409b41db82ae12a4210814d03b613840ab83c7079a151c2a489e91366136403c891f071e0d046ad8021026e0cd49909234871f247c0ab83cd12d60cac1c7812724690e3e1e383cd024e4c820edc157038e10841e383cd036a076c2a392f313d213648378511254d076e0ab84a9029a182c01585f9003227441c789650a9a26a403c891b08f20e7c1d0897705be4cf449b82d103b624d223cc4a902ae27442a689a9084227344a6847906cf1df42ca8157078e0f2421788dd093e13240e189bb017228dc1b344798952055c21089cd13a225342ca8478894312a42508c4113a231042a589f489c30e3c0ba83668953055c1e383cd126112864ba89dc891b140c83741578d0e19f472793190952055c305802b079212344d984f713a202f42b9817b02ee23842df85bb12d60b744fb8aab13d20ca44c389831326138420782ed21e1123640f86870cfa4c6425485470a9a26a405e8849105a127c24684a09093258419a8529123120b62c780bd0f1607142f1886d100657b4ad08a4d0b7e26e240fc6870cfa12a440f854d136a20b446b481f93e6207c4d0891e903f19f44f984d50d0e19f498c8343136612a40ab8027003212dc40f80ab11c2275c05e467d909219f443989f291830f1c1e4842e90e720b447448498cfa1a1c25481570a8e21244e980791246009c00c88ed015612f42df895913f1212641680791342230240fc3c9079a485429992288cfb0f1c1e4842f004e055c00c80ab0cfa16fc05e88490b1e01e42dd8099093e132440f88e110e627140e085e32dae21b405c8803138e258c45cc3292b4121ce47488f511ca25cc466481f8d0e12a440f82c311d2153c47848498f161dfc4fb481f8d0e12a448f854f124d19f605e8873017a1a1c2548547151915cebb08156895302f40ab80990b1e27743c584a912ea278c19b85731216207c5948aa913c915ce30585f9109112a64ee81570b1e182c01584a90ae60b744b388b906ea0e244bc8d05121515ce0ab86bf11c2242c39f867c895327742c7860b00560f2c1e689e50716253c4de88b912ce50b416f948313b223844858573131612a44d648e182ee05c40da48b9929e26f44a58329135a12a4af6481f87160cdc3c283cb079a06f45948491025a04c4384858d13b115ce03c891d058623820abc1570d0e15cc6168e4e8fbf071c0be8683834a04aa2b9c6831792055c2fc8019267a1a1c3ef8957134a01e405e8573121616fc2dd881f059e22e22b9c7df12ae26942a689070b7e26e41c5857297931a0c3ef860b0bf22444424c5bf0d8d1a0e0ab85f900324cf43438849166e182c01582dd02ae17e400c933d004e1b7c3418f349093055c2fc8019267a1a1c4d28db5179250b405e807912c215344244961865225826dac1570bf2006499e8687166e17e400c8157267a1a1c3ef89a50d7e36d44f2854d00f226e26dac15712ae1f7c280839709c317e400c933d06860f1c1e483cd23e646cc8fa91f9136e4f8429980d70d465fbc27047df934a1f7c620868712e931062a3854f13a925d64e5855513c51f7e4d287df1882323c2a38974991f272c27b89ac9883055c616c5f9003201e499e495782ae17e400c933104f22f242fc8019267a0d0caee966f2b2e0a6c4ab4bc982ae17e400c933d0d0e2cde03c9318955304c42dc89d893af0ca44b549b7883a103c92e49a58ac61a1c4ee49a1858a02f20abc56302ad2566a2980bc9053107c9464563878e0f241e688290ac6256422c89a11f9d20a61e483cd105226942298ffd0a663f8a4d0c5331f9125661e383c907960f344d0456388d611442b14829878e0f241e692ab0a664a3a2b1c3c907960f347ec85331fcd055e34389dd02ae272c2b182cf0b1e15542a989e3135a50b44b388291216210c05e894b929e26f403c88e1123a12c419795ec9053055c4e5855513c6158c167942d12ce0f2c1e6882929060b444bc4829905226dc2e041578c1617e40ab873f0d8e27742b181570e7e02f4167894b117327644f29627285a212619489668adf1e2c05e41578ade278c42489e502ae1e0c4ee48498ade1c9c30585f90d8d055e424890b02ae27722b7c8491216158c2c786ed017a22e44f285b913ba27642b7895891730b3c45c942d12cd22e63bf839107960f34168832912f25abca4187fd13b2221c62048498ac6163c4db85bb13ca27744ec80bd07960e2c4a789bd094610ccaf682e521e5158e30585f910921a1c2b188b9121626dc363881f903e26dc4f2852b0b7627640e381b5017a259c1c58986903f207c4dbc3c707960f342df95431396276405e89b7129e26f421992610a0a491a4dbc60b13ba15544f180bd0f1a00ac1ba89791a0a0b7436f83410e0d25364fb854713ad22e642483cb079a15cc4a688b90a02151c2e089f729062aa44bd48b9929a) (q (ReplayFast.packedGroup 6 0x1fae00b8dc28fb7005c75947d7802e3c523e2c0171e1d1ebe00b8e7e8f33005c6c14757802e3c6239ac0171dd51cce00b8f048d0f005c785460180320a2402c86008b971dfc70f459d8b561f5a2b3c3b10fd5152e2d9968e86a70dd4b9542a780b20a9c1a944af80b2152c15884ae8a975d7402c4519a3b201fc7cd44af856a266a18ec33d063911f64618059056224ba1bbc059054f0a9415388d086a7152c1a980590562230a1a9c54b125d0c7e0eb81d3067e0c7a1a7c13f0b7651821a6c13f038e54ba1a5c12f0f710c760eb81d306390c0e08897568603407c17390da80b3016428c85cb0e66134202cc51906060164257834b09621ccc47540598606146402c81d703a60754acc93c505321da4335876511d602d40d381ad11fa0dc43c388d106020afc461430191a2071446788cb0b9a0d34180837711e60d4c19495ed0b2a169c1a74377838a0ec41d088bd06520b4409795ed0fd616a42cb88df069f236ca9b88e286030ec40eb81d303aa47148c8830122a90d360e881d506e60a0202cc51903a2074c0ea834d00b20dccacc93c513360a042ce4059869a1a1c48b8519069a56643b488fd12ba1464acc81d303aa4f141a683031336075c3b28299034e0dc44b887870d0e0ddcb0682d10b3a47148a09189064e0ec40d680b50cd61da40e185cd0686267c36a87db0eae0164ab5834f134626443f583a1131a1f3c4818e5b0b5254dc4c443778b9626121a6c3030d0e14641a682c9068e07440ea834b0e66248423e837305020dda23ec0b90386074c0ea959905321da43358765034e06b447e896d08fa11fe193960c88fb1e2c1d688052bda20042c7883308fe11f41f184310a86162c4ef89eb0dae04242b3434d8a320b240eb81d303aa56649e282990eca2f9c4be434b8b96074c0ea93c513850c0e28c873313e2239c164899486030d2c1a6830106064fea399c1d303aa4f12343c51903a607549e286868d8b1554b5e46878d0e23ac161899a8d0f0b14790467d825e1eaa257c5190b9619f425788e68cfb14642e584c7096626fa318d0d321ca0b9c80b44af895e2362305d151248608448764377927a266c1bb897c8bf31c342cf843328d9172e06486810b95167616085348b0b10ac2a145198a3224ac4a382bd118d15be49990fc8a3314642b1cf95290914664a985190b1e158c2b785ab0b26256c4a8878f308515be28c83a10b56256a28cc519128a152c1b983a112b6231c38689470efe0704b12856e8ae7168c4af456f928e0e2c0eb81d311260c9c194831d128514660eb81d5073614622b1c94712aa0b24463454b83a2075414043098f5e0c2227bc4f70a0a141c82344f7a4664134289920889c31cd43a1873289b31e0cafc44c58d022a42254ca2b1446153c51344a1885218c40ca822888f350745cd4471a8c6108672b92ee879b18ac30b82110c910f2601c83c8879700e406a83c98f320f4a1e3cfbd24de054482e43af837e06f40dd8a7686a7232c46888f3119e566c46f42ff837e16b425e8884859b0abcb88402b86a60bfc2628a20804f006435c86c129a500867bc82651f8100660108027003200ac12780ad0599026e04d8ffa871f1e0c2ee43678e1a07147cb43559aae49a4929844f25010b363e2932483b719d434a415f8f1e0566765869482af071419b856a817b0e2c19b880480570b34010c68702ae0f1c1e6802106aa0d9c487815f0a5e1afc07689f7072e00ac1d789e902b21edc457895f017905660988159037623a2015c35502ae0d9c0af86bf13ee00844878397079a0f1c29780ed0c1600ac1e594830b0a25ec16f942d12d60b4497b87f30fc234ac19393dc82bf0064010802b06aa27440ed815f13ed076e1aa815713a20084487802b00321b144f4859d03b5057e0af81da86cf2cdc1b383550042055c30585f9078e0f341c7852f0d8e03b4487891f0d8a02f44f48339037a0e24b8188010f6e1684446438f871e152c1aa89d086cf27d41aac38f0042055c30585f9078e0f342a3854f06aa275498c89110a5e03b436386c513da210ca8987b50ffa02f44b4833500f2249a1aac38f0a9a151c0108157078e0f341aa8907121201e429786bf11f203b44898999017a0f2c1e681c52bb20cd43ff96270fc2243417c9483059e2404a1682d111fd0d56421838f0a9a055c1e383cd06aa165c21083670a5e03b423c89b906aa055c1e683c706ce14bc07684790b2e04c44d587b510c61084010802700320f2425089f9085e23d424f84c9015611c44e344a1a78223d223cc597037e1df4b7a436786aa165c21081bf071e15342a389a9129a0d9c3f689d288431afc1c785470a9a26a403c891b0042182c01585f90032040499e847908420b741a086df2c0a237416389d288f3055c1e483cd08f214cc84982ed225511e683e82ed222110860ab83c9079a479c29991da86ab15bc1c7854702ae0d5436286bf13990d561c7854d02ae182c2fc83c707960f34366852f01da1084a41950f0b0a11e4b2d812d0e1216bca1689b912fe25bc03c82d102121b5c494835506565bb43f94421837e0e3c2a689af13de1084a8480990ac511e607683cb079a520ca8785852cb604b4384942d13561ecc3db87ef115e1cbc4bf951d12dd0e3e0108157078e0f2c1e6890b071e272c29780ed13ba06fc23c86bf13ca16bc3be83972dea) (ReplayFast.packedGroup 6 0x3c39f87a113920f4c4418807101e20243ca87c90f2e0f3437685d91a9a17cc772891504ea36244798d7e8bb3014c27c82110bae0f0c6b8945b1ce1175e4ab80a28893254c051c1a30146112417a8dc48893014c27c80a30422112474c87bf1d3a3a9c28389591d2610741348882814706c40518e0e8bab3534376892e814706c470280530892380427c8199001e17542938df3083a185405180390a0e0f4c403879511e637dc2ec85d72c2610ac22e8dfc8bab06c470283c31bca028c224805309f225646f9841d1c1e184c7008e050a0e15a42eb85d91be6175401c83d31dca584c40485f308561e5ca9f8dfd0dda1a2432145d59c0237dc7078df3081e23cc30c803908bd115e2828882889306643d0800e836311dc0d141ab86b20e920d1c1a30786392c0cc800f03621dac2ea85d90d5a014c0f58323263a0b7401181ab12a21cfc22485f50c3e111473c8e8f08a239f2224c75f0ed63cf20d5c1a30786392c356876b0362014c0f5832305ba005416d8199001e1d7c310933103561cfc383893a83571d9c0d5836f2c7e09ec73e8e8f08b235ca1e1c1a308920bac1748457078637a222bc477024e368a051c199001e17541e18457014614ac7588d6688930b3c0d18955089239cc23b86a0889325542248e7a929f004499e444992aa0bb41678199001e13e423b87a100a611247008507129e37dc0cc800f0f423804283873f0ad2175c2ec96711dca584c6f985f30bfe102c01c861507a61b1c40486ed0f2e19241058006929f105c4a7495983323cfc00749578332003c39f85d502f6171a4aac7bf12a7115c0cc85c5001d1efe6d981a3024e39ca154c2a91771068e19381b112a61efc0d1495380a6254c19381b10347068c0954953864e1dac0d881eb06460c9c0cc800f263a17146598de505c637b24a8c95112a636bc1778db292a70bcc17a8e7292a337a46d182f11bd9253e29988f32b9656e24a6d62b0889252e6de82ed1cb1251e39485d70bb2584c755492f842a192248acf291dd223ce299938491df15642a78d0691cf18ec31f8abe91bf2b946448597191523666b18edc91ab154469648d19b1e099c70248cf838a153c369891a8d3710b434d48cb803601ea224ce6505da38120ccc4490baa17640cc843c889358bcb3684488e8f0044af544498892118422a8eec88933c0c2248f1a833317d42fe85d50bb259149d6843f1196006c3a393bb1196163c0d181ab0a5a05fc4678f3b1bb63ca46ce8ee90a6605440cc48cf88c211b4b238d849197232c767846d1af5232e23384691b39230e2aa94148d33233434c48bf91ba244a2e5c6d72d95158e04881292bc512be19b86650b9511fe2d595ec863f0ac41618b52863b51cc76440c78186031c4704305a70e520a00fc01f00b20a2448a401f895e0c1400f807900b20c744cf82b111dd0c761538373063a234446a88e7096a3b4a18ec31d0ac61b5423f88bf063e016245fc1c3117e130c2ac8ae0917f016415889808ac7232c02c82b112b9007e33a97850992007a23ec5bb08850c1623e8305094e12f44df415b837616dc0ad447d91b20c1425188e686ef139c29f431f85622652182c47d0ac60a9c02c81d103a60ddc18282b1128e261449789950ba619bc1cd83a112e2268c386877d063e25743c997bb133d0c7e02c83b303ae074c41f831f131a267c2a786d3281e3822182c377054e01640eb81d311ce234446182ab07360e8445f88cf11e61c3418288cb107e0c7c46f815711dd0c16153837300b20ca41688305100924564a38915055623424a3c05905120ab448a4945881e3f8200fc1d103a65eec00f447d83a20754800932708f903e627680f90a5d01a60348e2492871e1ca2c493d8b56062249bc8db02fd24ce483817e84930254330824890ab2dec42a8ba90592288a42aca2316f6215415e8b3a90ab163c5bd8ba70f16071425e85e310c2215441585bd174a24cc5c993ff28762db49328b4e92672dec49984c9270224d2499cb7b126624d61588b4e926719d4a8694470192518c691849c9263031c016492b89765062494c1c327bd0d2e386834a869b16ec1a6487d89ce54dc2dc973e90a718a420f864310ee21f43ca885307da128c2ad4927811601240564923a746520a490c77b0cca54aa48fc3a103091936355852127e5192e32685e70c95247631797aa89df13bc35680ea92370cdcaa095a08cd30cd4a0c4019803219a248cc019154d245e00c8ef092270064a8847d580321f52488c019132d0fe600c83f8921f00644d8490d8032605a201c0190805242e00c89ce89970064265490980325e82483c01929a1240e00c97b892030064be348ff80325e8a47ec019290d23e600c97e091eb00648ce48f180325e02476c01929a923ae00c8cfe91d30064ac748e58032536a471c0192931238600c953891bb00649f148db803253ba46bc0192841233600c941a9177006445d48c780324bea460c019277922f600c93a8830f00640c3488d80324e92089c0190225221600c932a90e70064996402d803200b2307c0190c1d0c263ff87fb0fce1fbc184484984ce09a47eb48438b4e1cba41ec6dd2c0920ce3b2869a8ae70e442b9482d873a52a240fc04310791a9624f86a48fe700ec6cf446f807611ba3f6c78b28dd1dbe358876e89eb088cbf14143828613d2027c04f2f4d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27be05895d28e471c8cb4b49ed8162093c4cc46398c72183a4ebc67107f122aeb8d82bd2dbd20ce65489d7190511e63ac883285532c7cb5a426b91461b2c2f986ea83c711e415440b184d622aca2480c10162093ca6e81e3264d255e03182068573006c15c426b9156255ca1b87910eb602c412781e3000e533c135932493d72dd4b328b8a915702c445549c9a1da272482a44e1910e13824f4c007085d2696350820684a306fc0dd8a26816302c4a5280b1134a4f140f981f72892018c0d6828900b209441278e2b00320eaa4d2c0b1294a269215cc01105710b8617086e50c1d27960c982fe930f261c67149e38daa0cb457049e1a3b20bb483b49a5849e09441d283ab00e62694a8680792db202c24a2c9451f92105c7ea49dfa206107c8844945883a25124eec9dd21fe105c88449dd883a103c88949d9838624a43a58e968b37166c66d49d78f26343a2c8c5910b4e337a4eac5a52bd9274e390860e93a3011cab040b1849e593405849cf81c64fca46dd6f7211121267aa8f6508a23d622b7c6e70dc6183a11fc28900b20ee411f835f0add0afe485858a81630a2402c83b904a2093c05882bf29164c9c4e7822903ea0a4403c8dfb264a107442480430c3e0f6476b8527038e241c46d49cf868602c2160c4bb058127363c6828900b21c0c1eb8918857f02c415f824f007a59bc78349cb8cba171215fc24f007a0894b4540b18162093c2fd80791bf64c942ac82be858312f4b4340b1849e02c4be642bf95860afc1604849909259424e4c2ed2381271e38187050b8927169c38de29387071c46d49a585120164148823f134926fe89891050822443a160c2c114ed02ce6ba85f5016526f6a8684cc937731d41968cc084a3093cb2682509373565c9c549b7811a032a4dad1f3083a47ea4d9c7610ee21a524d8c9b724a2105c92249af99ee33d458149ad8142027c50349abacde565a484d34d273507269f981c8862b18d418a456f910a06da133c207120e044c0db425184ce255c12842b9803a242215bc1a7033e0602135c26b057a0ae45bf8b830a9e2dea135c24f052e12a415b8f0884a705c40b481b684a30944129856e84d3144c1e4426784a209aa132ca6d097a32f2128c26504d209448c9826712ae3f1a4d4c1c726750b5e16b860e934b221446c49a380f2510a136c8a30c1d094e129826d219126861129468933f04a40908844933704a409081b6933301e45174563811a158a4cbc30f2b890a96b7582bd054a292a294c79127ba14a43508208932b21140564993920e06da4c8c0dd0059063e098870b031d17c630f85210be126364c68f7f0c263df24c6c6170c3640224c5c8850f5926264838180930f0cb463c4985921616224c1c10b01d52606ba8964b0a9a314a4bfd2f92ea21544629497d94aa0aac53b497b95020ac465c49738126023c3d04775949629b41558a1c84bb1dd416e425b92e609747f1825b233d097612e82751f2125e615682c3187d25de138900292eb25d417982e5207125d682582ed237125ce7b8911504c643024b8cc1718062fec2a78bfe8fe305140a0802c895b1fc425684c317292576022811d024621144ae80ab02c21d7a4b7d2bf257925b6a3193b31b9125ae1db810f036d0cfe19f94f892d30d0436f802492cf030c26949658f06070c6a849638772071c99d8073120d258611f8145293e4d0a4afc3592739257600f8845008a238c055495b822204aa4acc06700c606da33cc1a727564c6c33c849a8d6b03a435a8de692af00f4127956092ab187cbd649538f7e25460b081b6929714acadd4947865220124a0c091036d24de220843f0cba1622034c2932cad003e0078068923b003c48e4563801e158a497c00f126d2456007950291ff003c4a048db801e384246cc00f1f9500660078018831b003c0c643d7801e0f5a0e5c00f0395234600797d4918f003c6b548c1801e23fa422c00f1089228e00797c88803003c200480f801e51323e9c00f2fbd1efe0078ed08f43003c9ae4775801e52ea3b5c00f2a95038e00780e28ecf003c46d475f801e5022394c00f11451a8600793fc8d3b003c46345d9801e23022ebc00f26bd1756007869c81b3003c06c45c5801e1dd20dbc00f036d0aa61548ba08ad3071c716812a89f30aac1568a72889300cc018900e87870e44af641b18a9a34c20d1c7c303331e5c70540a3826236e2029c5ff0d95003e0518199001e1e8439f84490b8a175c4ac81a309f2014c2b481b11c0238146f9850d007218541e9880710121e543cb88f31bee3b942f985d483470f0c2e286a10345175e2e280a30332003c39f83c30816175c293861f009e1b343568de48baf175c2ec84f88d4311dc6f245d9881610744a345d78b8a068c23b8e048b8b014c27c82110bae066400787a10bb21a842e28d7b1d723af439485f31dca3b3c755945b1c6e23ca394c5d90786171472a85d71af6028c0cc800f09f21a8402982110c2e15a439f8d4d0dda1f4a2e2c0a30332003c27c85d90d42014c10886170ad21cfc2e287a1078633b4293861f2c921bb436686490d5a21dc72f8e6512961e5447946a18332003c20589470c87149ca7545d989f20f3c2ec840b0e52107446c45d980a613e410885d703b211240cc800f0f42176478f850d11a2220a2ecc3cf00a613e410886170bae112401b80a30332) (ReplayFast.packedGroup 6 0xe5c57a4e5f8ad62faa246c48d20e1396617691c2891b441417691d2826f4bcc09b8511091935262358f609a8b55ec9414b15998218f465f4b0da3c60bb48934aab87160e245864a6faeb210649884977883a449a13bcc9f07023392010c97704ee008245ad133213a0bb48f546a5a38a0bb482e450b8a16492a31cc8b50d4a18e2396c4bf2efd128e39684bd094629ba396cf2314ed18e639692b508ca3f4a150c8dd054208dc2b78638904b35246a2454b8a962c5213bc277104909ce555827304ea09dc87a42599ed209626cfc1a51b3d05ce0b9816b036d39560b78167036d24b62f99438918f0b7c49688c69a6f038469b49dd8ec639224dfc9dd137d393e81382f31091392e10691689bcb197c1fc463f8c7e379246dd05321d60bb48df48499092236c22c846b20d538de30b94b703b937f61418dfd050d38be058821b110538963328d3886c759f416f836305092b0eb7086ad01ca038456182da93971ab44ba46598cb2272a70fc4f11cc1386e02189e69c335ff425e84bb145138466d78f3121f5383e10f8219224d0f361e68e078c2e57ba353c8dd0d4d381602f971f1c031f4c4d24dfd84660e9a6fbc6bd0bb135fe6bf90e49be7360c16f465f8cbe196c4e34dc99b0658f2468d45d11a109266e482489bdb485c6f6920f081e486a6f6c417083a480a6e2c03b1b8937a62d68b0c8c7f190431f8ce69bcb18fc5c04bbd89025734ad94a91a4de3fd40a7908c8e3f4364797846b177910fe5488441087e1c7c4e3424b8496551a6eecfff029e42626edc09505093726aa3934c964f0b1c5934b37806a2cda6e2c033006e3d52593c2c514ed239e4738b270c822af26e1cea121cd36f6475849a9b73237414f4db5aa76239231fc63f0c762e0a6d9c56f11f936be6d782f505d241026d7d1c905da41926d1d01b00623de26cfc19d02f9145e2da85169b3b043c9dc434b87020d2a1e5c50d0795210e3be8842804f007c01347138e263e2a265c2a7099523060e388c095730e1cba04a4d949a2ae260bc27d2299275e33989d692cb130c4b2496d8c6e25b2490c59f124103e62dd80f8922756644894841816221023eac5f50fa90d5e2db83569177007c45d46b38d66305a4e8c27b13a1363e0df93e4816709ec05949618182258259cc03b2ad11fce21494448e3702c43f941438e36050a28dc5750a3617d422180230bee13f203bc07700e223b600f802c8d4307ac35047b9872e1ee21c2c3811d0d0d5e1c283568a6b075c4764447816214d216bcbe916720b0c51c40bf85ae117405f42d7a44e111c918414182820b5a6b3c1c72826262a22dc45b1acd362681282ed22792d367b68b7914420ac45a647758eea0ab41618c389197004c4654c2d8d5a30b2190cc6f0efa33aa089c3212e6e044a6c2d0f5043649c26bdccbb15ea5604661445b9af6116c23092109b070a0c1ac82869aff086c91744918ef2124247ed73711f915b61ce939d0ad926ee4dd832926f135ee918920708ce48b26bac2792c8535ce30f96469ae30e741264d6bab560a1a1b7c45124450b5e15382d706dd359e920920d08ba48b269bc0e5036d235646a8d369acb1ab4aa2469f8046051434f42558c5209526b1cb8316b62da43c98b849ab30444a644d57ab0a1c1a577caef07120dfc64f4aef95fa0dd45774d5196c62eec5dc879316dd35262db8b1a89e70b6427982da9a63386483090f705da471a669c77f2c76224a585c7790df120ce4198d1086a7334c6608555196d0b5e11d82d706d90aee1a982ba960b2c142a78b0a90e721cc2a04d2b8da635220d8c5530ab206c2683caf32ef933fe6ac828299eb16ac2d68b0093f71df44fd85e299db2f9419b8c0299671b740124917ac1a1ca63c789b32b0a245c394891899531ab408b42e185c21712647c791122d31062ac8d6501792ae655c961917e930fe3c78740985b1aac0754c2786720cd45f94c1786ba0b6a5f3c093087d2f7e2d58bf497b73ab4b0248c38f065cc44614bc9870a2f725d2c3791c0d2e6e3b2874097271e143bf8c2695730e2c1c48ada956b49b492b840f24910cbeb648bf3065e2f6a350cd690d410c7618e883e92df242c2c348298b2616b455c44138b56104a12ec36f028209741b545a58b5a169455a4415975e168455d44138b6e2aea09ac5af026910364b78413081a4a2420a92ae88275d4c209882891a32344bed860e966f00e47a54b2988324d824fac11513e92b8633b969e95870ed40db4271854e246212fc44b1fd90966ab2825904be09c48644aab9ff244a4138927284e73dd41398fbc84c7221401680d902550986131827704c23e4a131cfbd04c64642554c441273525de93e897722652a9e7d495fc951b09c47da439984e609d47d2438d9bba116498b438398260e341cc8383194929361c38393072a2c02525c56f28f518260d68608946f00f403d49f981925e9426a954693ef14e42e249f589d614fa4f9cb6f0e1a2eea37fc7810dfd274e1b8871d13a527c6045849c93df0d649c389370cc527b622792d08a53244461580e287f70fec9b142a58e3a0dc2058c2a50162093c51742a58162093c4f789ed007a27c4ab096930a520a924f8c24f2c7227b64f789f1054a22ae70d9596854b27b405882a517be15644554529868608a402f852893e3093cb2693248a5308a4b02876d0a51)) (q (ReplayFast.packedGroup 6 0x428417691ee9ffb06b407589309ff708ec1404fef8f1e21027f5d389062260827f4c2ab14f53f9e3be85e49fcb29d453b859514f9098613095209fc704a40908fe1807a2dea7efcff92122053c9394663a14611ac7b1423d8cc608f41424fd988ce11448424fd3804613ac43949c59d9227125e9c0b117a53f46057817113293f3e0f9950c9f97111c9c583b90b893b3e05780451d9d3efea24895705353eee04280ca9c1f1b9c1eb4d218b9a17442e98d209aff383c6bf49e593ca1eaa7d1c2ad188d3c2e89a820d2301354e48c890107ad2de6011814104992cae5bc8b1fa1ba086c8ff4ac18b3e336a209c4131e162b02580cb01163e2c942cf8b1c94a313e45284b2396462cac2d68d529e1716b45dd4905816e2412750c0f50d39387e14889b69b73478493782e92249329610b91269937023c6de4af995f20dfc64d4c8f85a63c2a005c21500152bc676e8af0960316b4580422da69a08b25dec42b17792f8600f8db8872b0e545f04c418b763a824f7c52b2e41045608a8e1e8c07180c64747d5803e1f5232dc65b1f4526460eb89908b470d6c4f74529805214a2133c1d304cd09ae3ad826a831f168c0c74953808a254a573c3371881230e2aa88c2931301bc4c44a9197ea57a4612424384865b0c51e84b3180d060e483818286fb0e4c55c837d15cd0e561c3837d072a32921e3c3c7152116862d08ad49f73027451c4fb7897a5dc27d4ca3d183a0b245f74fa585ba0b6c07293ee9cf34b0473c4fa3852a5bfa51fcfa3097612f451f4fa3947a12fc60e4f97acb21b3c08788d89f2b07cc40c4f938c0223749a14f91856a299a34ec1eb1ad21a727c7d5531f1701d47c3c06f00593b763ad8edc86d708cc1b548c589a223125bccb7921b93de60e197129e370b740a082da9a6f1e043484cdf9a6e0b62580c5b71e3517560558087010a175257dccdf15f62c0204bc13b012d3da616497669eb3017cbc14f4b804603ac276844286272aec55f854f156d080663e83130401337e2d085b719bd3c2e986802c95f7167c57d4f059e0a00c401b8f749e0b405c0198f5a9c47388c78243c79e160f1a2c1c1b30b062efa79fc1f511c90826472820893631354206456f8ade0d12469c9b111a64932013c02718253cf61dc82cc8d5f08d4783448780c210ac24346338c661aba79dd07505da475a79bc34316253cc600382472a1a1bc2794c3b918a53c8e25295c49e430d0c166411f823e5d32252d44709493c7e45d94791e0d129625297dd0be63eda78dc5a11a950c1618282da9e33023403280ca9e2b2814787c2c715fd3c2e0a981551eb517ae2f595da9e13592c97c85552a651a9635282f505d240e2783c60105313c1698284bf09762a12781c7830df5341e9c887bf1e6e0402212c42514212c4e5898d07150e0b145364effa88e57cc1894ef1814a029c0164b13943a2dd41648b8c8a972c4c2a54599a4ea493a2a5c5990a952abe1ba8aae993332641bf8af68adf15bc2ab4d07858e0b0c65f4611aa46341c0d982c714051296a2397dd1176184414c42c185821292775c5bf123d350e0d3819f02f9304e53f8cf9059232da579c60126850f9e9ec876d07cd1cb617590168577304c57982ba840351cc100970500c61272297d31d270e14ba252c72d151e1294b434931818624c2574c37515d1063669b818c882b20a420a4557af1a0d122a4c5570a92350a0a1c14305b137ae315810483731c5c0dc4cb1803a37aa13bc27707160dd4658454b9626152a358c7e72e491506a72935b06890f9e08885410eb63baa1b5d60f2c220dac1b486b107cd16662cc85b316393bb609f85868b37166c6724eeb8ec61da417048d591aa321a774d6111d024e724bbc97713bd3b9601a8f749dbb1d8c3b4876d05c123560d888d4984f114c23592d68fbb309c3ee4ed78cba4e8a768c1730b913b3e0b6899499d705c40b488fe83b7076c34b4b8b97162dac5c89315156531fe63f8cea929f18844a741db83b61332761ca3d013a2b52648c4c926ad028e3c580a2930f261c194833719212cb60588b2c935b15bc9774941811a25023e6c9ad0f993af600e80cb1a6d2a3636d8a8c9d732dfc1c58bba9d6b19649cc4eb3a492497c228927293e302144f84eb1943659945134a1194225e245024eab8b5627ea5c3c08f088512b62568b8696932d24753cea708d211ac9204ea79f6a119c7d84e9789924d32116d5492c1e08b21b7cea71d2e119c1b74ea7a422490422792269d4313b47204e9d96d20e045c24e998d761b0c3074e97a41a11549024b7b908a02aa5a4d211241a11b47d347758eea2d2249ac93516f536d633b8db49d27198c0554e8f8476183a5a4cb4914392d5e5c182b116ad198e045823d0cc539ee33b8912971f39ec5ba8337171d3a1e5dc833716fd20be4178eff144d1e8e3d181dc817f02fc9089719240d0cbe19794709cff116490f4a098142027c5044b79910647ca468c11105c223443b497332ef52d7e5af832916f139f60888ec92fb6081a73dc33506723302739c56f06452a3636e84068d27171448e86ea8c6b185430c924287330e647398a8d21d90e6673983990d2514fe05780208a7b518c9ad8c7d0a7a14fc31a9688823315f4100947304060464bed4e799a6e0b7a739cfa521ba09d49004e7185ba4e1c6d24e6591d61252555caab1986) (q (ReplayFast.packedGroup 6 0x71c0da95a500f2007c04c80a5014e09fc442806f005a2b6c2f8852906e213444f441a9934608fc0e381b50916569403c840b029a007ca09859f0cb6388405395a9110a01bc0d48b551a6200b412980d115b61a7c16084d10d4a440c13490168d3f147438194fd01921dbc46489c68cb7071c00f8f8e8b3f071c00f8181030a021c09c803d1f0d122e03c95ab003e071c0958075110a510c16680a510950dc606482cc847f071c34f837102560e7c5cd823e873f071c00f839b1d1a504c0538884847f08fc0399442847f1a7c0e38371025606d49ee81ad073e537c3ef823f27150e7e09e8e7e86e30e7c245869f0242236409e83b50e061c142cf94d90cb60dc4bc788b2936f149c6c9465b811a196a459c39f0686510a2cfc39f038e048446c83b51dd50e7e24581c70d3e06d409088d9073e04f400f839b1d1a504c45980a70302608406585c10a3a3ff2245c6ad0686071c34f81b509160e6c1ac8447145e510c3018fbe89275b6c25384bd180d122e0e3869f027a05f40da82dd1cce071c09e869f18d611dc1a181b505ba2874011812111b20a041da83650466271c0658493091610ba1cfc13d076a007c1cf8d050e32532c35b817d011a0b747339265138e23e406545938b26167c5dd469f824e03d409e83b5038e007c4db903700361e84562808526260e6c34f86df2c0a4e2a34fc3b5027a071c07a903713864f749eb869e9387071c1da813d01ea40dc4db8089011a270a81bc01f0ecd26de0bc903701f603d409e83b5038e007c6ad896b12b2180449889b727ba552281bc179263a04f49ee836c9cff2b0c1b84aa7954e39fa801c7f127dd39fe9188e7f1f553fbe0038ec89fb32c9c5504f23a9ae226a700d3dd2cde3802775c1ad007a2652726d5b308192a4e54984a3067620ba703ca891502153c5424df781622cb45e98559179d377617a926c99634fe497c411b82363c8a619c41b1865321e0588e071865313602f8a368347185c0d1964097cf15d4af94be38f1e510a56ace2317c521cea7486cb030e1aac43947158e2a522203bcebf00ed26261d082a70c3e4cd456a80a71c424d640e3898895ab4cd41d08eeb15a92d7e46e9656966f0a441404adb81ea540256cc88504a52b5e8468b5e95ab501c1434ad3a1c6114487641a9835230ac04c94d895a3287416f4acf814a262a3d1c61b0f4509b6029862104d92b36beb8fd920e611548354acba06e1144819465baa62196c2e24ac9a75a2f9c0bf4ac7807e04aa562c11d11812ae62fb85f31962379a510c1851bba16d250bd3872afa549a4ffc42b28c526e622389b891f707ac6b481d31bed16d647d8acf0b6a2b5247dc9ff159223ec1648ad691f72e6c56c8fef15b62b2450b833710821d6c56a8a4d11f657b4568949315a523ee2a78a208b6b285c4ff81c3144215542a3855315b22b4456583030222607c1f18acd017223ec56d85b50efa5d8c2f1874d10c6221c526872e91f7539436e844711f61e3448187d30b8a4e1c56283b515922b1c55c83a305a23932510cac913fe070c59b8adb1fce21b44018a2115ae2b6c5cd80bd15b12e6e2239596966f28847f78ad6944327fc1648ac8942f285c56a4a1fab0a54da50bc4bd13fd245648a87872d8124565db87811771211e6e28b368b97172c97841338c5a04ca413d2a52522115495047ed88ce209a3aec75d1735172e48a9701256112a62548a232b0a001ca6744a98b9628ac2988697093e289c2548847145a1e3c34a9437143619d450a87ed143e218441594bd086210cc5129543296227f2423c5cb1456289c4678a1a8b9714c434b849f2f1e007c3c88695286e19d450a8a1f0e5228b46268a270efa275c5108ba30a8e17744328861108e20aca5e974308622894aac84d709f6172ca168a16989b1ca45168697093e27f46268c868e53007c3944c8793fa28b4ac2879114365b94b574c4d900221a44478a26922b11a4233900291ab5cc4b5e45498b8a0c4448a41b191aa321c0d8854896d700cc0ee4a1d802a007403d40cb80b6032a07cc0f91de125ee4bd8c4c86af2dac5598a1d06ae2e427e4c3b1075a31d27e0c3ff15e118be41a84de896b12d43174ddd9f82556c6ee4fc1a0c23f040a892788c5f300425d8bfe896f5b7482641e58c5e079225ac4b5096e30724a6cfc9250a116494745a18b5a16821becab906fa25325e4cbc917e904ce1458057026535d66ba83aa83e318ac0f850a991c604aa311c74b0df113de27b8622a0632474203456f80d215ba574d03107122ba2852d68d22054266b3d80eaa127088413d8298a11b0cd41958c76a1133ffc34591eca10b18ec37e45b58b6a16a42d38ada8a171454285508383a601ac01645b5984216d456a507d866a0cac5ea40538be6014a82fc7172d4d4136b058afc8a8b3b742a2503d8d5a3e9281cd375255d40c6b938af49cb339648774c9386520cdc64949ed88ce27b24bac007081918c64ba8630a05f096c862840f07d1309eab39243043643b2605c417239515ee2bd8be697bb309c22c9298929b2f741bf8ac8871b0e3460540e781ce3f5480484672009039e07392b708d24bb2073c46d08d64aca049c0e7012616044a6500f910a23840954c19ac2656cc37293d88b43168460c4b158c7e2c52785cf0b0436085485a472d8d4a434c39690f4a003187c70a4fffa26e) (ReplayFast.packedGroup 6 0x22cc83241ef83de22aa459c41d20c11dc617782e305e240323b6c2331e3d1d8611d82391b651c1e5048fb90b690da61198369034e3c8a250cebf26fe0a1a1dcc6772c3d0ede12f92b6848b06a426a41afae161352001c1af077222cc1a180790006040c4d992f90ab2592a0d7c3b7048a2f143b084771ad207ac0d7876d0e0e12842a18770978b4cdc122477180061dc43b083b90d2a1dba425c6d51e050ede6b481eb0ee21d841dc82291095091645983b9048a01e40814245999209141db95a71ba60bac73543c186fe299a122c2451d450ed603680730059091612283b5013235da1dac0b11ad20ed41dc95a71b2a39ac1db8def1856391413f828b07822f120a9c1530b69315eb168a9698ab1cdc39d86a098a724c424b41558a425c8a0a9c15320ce3d940aa90a098a310d41424c4f86861b2a60bc4a914512f76a2393a2966b12042664adb8a9e5db250fc22118f9054e50f8153029e401a50fcfc702a24a02418cc49170a0ab453e458182721604418931a8e87395c19246238e86188a4fbc0b11d362cd24d6c2b900f5227631486491c6e21dc000889c8c9318a420b86488a371ab46d443e18a360f82116cd731fee118470d900482f3037470b965902f208b44988f9684bf27dc2288459068e3f5412f8a1f15b50d1e01e823193ee11445ee8adb135a186c058894b20ea00dc17a82ed05e649448eb920f182e4664356817b03b25794b1e8de7068e3cbc118494b82ee57944a54bdd9c422b6a5dec0ab1d7e02ba56dc9f708aa1144959844b1ae64b7a4d6c9ad13ee115422892b308964b7c0409134935b27dc22c845115b644247ea89ad119241d24d6c9f708a211647ea89ad24a211dc178920e96bf16fc2de961095b72b6c710825e95b727dc22c8e2115b52cb66d28e6c95b702047be4a1f8a4e34a24fbc9f71fda11b49698e1b17b927de50f929908ce4b4c4fb84771192421c9128b2d1ee62b6a596d225210e09fc56dc2f124cd27de46490871df6447456d937f010e02144cd82f324490c1620783048aef2cb4af28bab1bea15dc64d819f09aa133433a89f709392cb639d85c895b705ec17a9266943f287c6b992c8943f127c12f844b217a118471092d2935b09fc7b9425f935a119412f49ad935a3fda135c76904d5254e1db895292f70a9c801495183aa2d7a455c6152e8d1fb622e87ec908f0edc76747b1802a3f4a2ebc3b70bad1dd62158bbc8eb3042c56d45a3879e211a2cdc0c32f6d018e0318e1e8b2305b41db8950894f07147bc43b38e42168a1b1ce93015d0a8600f82a084bb0ed412e40e581ca0d8a135c76d04d50c2e00f8f92851b16442cd4265ab4638120acc4bf094e33c2081c1590205064604c898e82071dd465e8c5518a630e453680b70f0639046618103165a0bfc57a410382b229b465e84bd02b21dd44dd8a6d197a070c62a8c752cfe32dc132810912f60644081877d187202dc62985ab143e32ec38587b11d5611644c7426582b21dd462a8c75137629b465e81c32cfe32dc36a8c530efa173461c83b304ca15ac4bd81110b56178c43288610fce0c2c14688710e16287c65d415998a2314c0e2877518aa0cdc4558c4f15160e2c05e88cf2c4e20044bd8a8310d21b1453f84e702b257b424f8ead27b105662d78a071c921d640ac4c4f9c82314a455cc53056222ac7208c5691570ac419b838b119e2764b13897b1896313c273958718a51dd63ba88ab18a535661948a5e965b1c9c596837302b237cc6564b2d965a35643868c97073637cc0ac4d598eea315465e8d5914da070c2d595169ab32fb46ac83529be74c2c16982d5165a1dd400f8e431be6323a0accc5302b21dd26acc1c7067a3562721c77503f21d6c9b84df3814e077c6f94e418f1e076a0c1c2a7038e060a714c0fd1315380e20b81a29bd3007c3c78b6d8d76100a5b0cd510a9e2d845d6879316d9326e0888fe0887b110c64d843c86ab4cd41aa4dddae1e20146864933838e24ca16bc0b105ad364e8458ddd2245343e68787830f0a32f2687cd0f0f1633026b8ccbd098e32fa67fccff224e18548814cff8c2e18749514cf3807a0d0c03d4c6b850e35c41414c07ab5a15d43028e0309fa390c0714bbd890256ca004c8770f2a00225cdc03b0c2e02c410d966b296a5d1a56cc08b003e00f456c97fa95ff017c03d4ac581622d024e1c7750082136c50e8e7b162526de24782532ff50c162998cf282874e1c1829483028526b622c92c88b6f26b42db85ab160d26b66f48d1080cf07ac6b495c300c6019c12949a384521a84bb7495d9c1643822d0c5a10b6923667d5815120951d963b28e411c511c5633d871491930edc4ae48c595fe3da450245d5876e01142ea476fac965d442a792f8876f1dc43b086950ede11dc462840b0d4a09141db83b9000656d420e8cb11d1523163b7943d00f23ca23b7c76f11671dc43b083b910971a54166476f9ad207ac09382288e4b022c5de46a58a5a5e4234fc1fb135914a6025965b0a56188470b823f2a7d09a64e284fa835301e479e801f00ea01bc4838269038e24cc03c848b2b5604844d181a9074208fc0da95a506e214a44e38cff052a0a0a294c01f0d5226dc29487a90ea61c942bb85411ffa2312294c6a9136e007c28e85bb0a823ff49e488c486e3071c00f807500de04840b9893284d3268c0d483a1047e)))) (q (q (ReplayFast.packedGroup 6 0x1a5ca214e4384be4b8a610cc212bda2fd2625c01f0c0208d46254e1f8a26141484a4e05807a05a44074dff9bfe0a0a652d069082e41d2630c01f01f604744c94c5f838e007c0d6805b018642a262ec01f00e601b44c94c5b803e12240308992989722140db418f8376063a1e0c3c1140930f65bc931e949f293c61e8a4f194a26ac62e4ac78222071c5638992987b0d0c5a64a4f969a01e4a998c5b1896317c61e8c61149e3b8461e4c619c823182652cca5187913c601684f1130931861c58c60934b25644d24e01888e4d0c9c54ca58592293a64dc5b5037a06ec519420faef2326c107821d22ed326e65290ae842f085c107821d2309085e89c82172171000e0018c9a8aef000c2bb4c078006301a4cdc003133537ce001903686e3000c1b84ad980062b624dbc003136d267e001899e92e7000c4b94ceb800633aa4a0c003128137be0018eea84db000c1364deb800638022a4c0030a91379e00190309bcb000c6f24cdf8006337a6e9c0031fa12dee0018b7a9b73000c7684d078006341a0c6c003031936a60018eb484a7000c12948d180062342349c0030d2505ce00181728cbf000c32f49cf8006273a6d2c0031ca919660018658887f000c21f42e180060b82131c00304c5269600189a4938f000c4e349a9800626a24acc00312b1099e0018266801f000c007491d800624722b1c0030ac524be001892e91ff000c47f41cb8006072a422c0031089228e00188a28803000c200480f8006203a3dfc0030f7d3656001933a8f43000c3d040e38006038a3b3c0030ecd1d7e001875e8bb3000c2ec48bd800622f206cc00301b1171600185c4836f000c0db4953abaa537c04481d5014e262c0ea8089110a071c07a89530d921d4c300823f1aa935de17282f3208240cc20890349ad30b9417990329acf0b447cc48c78006231c0118ebc9aab000c4a0824c99bb2fe45fd8d5517f933267d2941e927f004c49f4ba586821b7cb028ba4994700fc70b4b15875608fc1d2438387062c525e4c003038e21142654ba5a886580c9c54a438586290a58ac5b5174a2f2231fcb150c7e2dd2647c0031fc530ce009802313651abe00986ae9857185c6f54bdd873608cc5bc828097370e6c1b44b79844207840ef876c941b0ddc77f49938006071c4c946af80461aba504c00300e6098a4d9cf3f12252656ad286309167043c00c43c38b5e0f0a455c10f067a04aa435c01505a6044a3f6c21304163d6238dc0d10e351dd600182951cf11d860018041003e071c34e88c9023a238c4a082848e3f13546de469d803e359a31ac0031329159617e93868427000c10984770c6a3cbc10590b30aca049cb9485130ec22d5403a806f000e1a7420781210252007c38f899f005a034438d8b7a8e3f084c23b86350e3d1d8610984770416287400385650d3a42cc31a8f2f081e27dc5898103278a08ccb1e95852f8a155a31ac61f0c6a385234ece4b222518d621686072a1a084c23b948f0c571a5c16046078d2e0aba109c20b1946079c2b286072486084c8c246078c0e1594315821322c611ac7c4462b8c0e15947d946078aca23243158213241e490c31a86070c56084c651820b000e37b44e14607a0a6483c2058451244a181c91d462b84161594003914f22c645a4315840f22f918ae2b28ca30416453c4e1917d119240a48b191850c32181c228916c8c0f144c34e45658416001c10f821b042a1594303862b0ec2328c7c088c913864544810861303ce450c2898451228e1a76045869c8ec3000c10582150aca086c23b8f67133e1d843ba842d215e436434b844b215a224416647758ec208542b2821b08ee56447b347618006082c10a8565043611dc7b3899f024e402c0948007043e181c3158f2f0ec23cac22890b88ec3000c30a851300720f4c4038795007a42ac314869d00f6203c028886b07e611cc2988533012642c234ec03d003e01bc01680d10d391c6e0a683c88d3b0f240a6937e8c0f42cc23b86068c57105c20e90ab228a5ea48ac44cb838e132a307c60f141a0b1478a460f85863c3a2b2d04f21b211ac797804308da279c785452988d6450a0fdc00302da576c2f5829101b21a720fcc4772c6607e413c862b249107e690391970d1e07e49248f251f9a4a94aee92a303da45720fcd43d2c66012c3108373054e11dc903871b07761ab4b2c931d01ba14a49508761232e0c2cb079167253a1a5c00182a7188a3374145915d0aca0c640fd81f92522183c64786588ec314d40fc87608e37473c17192068c5750f41b982a7044e481c31582e3239d18aeaee943d044e58cc02586210d5a59643b0931c889f1fb4965844f25c10d566dc872d06aa446c17491cf08ce47920f7cbe10599002e00590571ae64174833800b20ae11942308f531c42418a005d06716f2002c02f906703de088c3158f5308a222ac4d9905a8c5711ac83341efa022419400590670d162e6c82c86370eea2822005d02320ce419431581ef20b222cc808871b08a21f043e1905b0fa21f2c3cb800b186640acae0905c9167419c832868b2046085430c88ab205622cc1df8877178b1f443e5800a9157419c23589d11ea507be833868b042a104402b81ef11560a2c43b902b0f2a21ac2288473269a416a5bcc45d20b92826228905a8e3b0a9c307824d0e3a2de24d9c4350be617d45ee82049167) (q (ReplayFast.packedGroup 6 0x208473f805d0a3a4dac6038db71d5e020c71d97cb13a22a94748405d80aa3b0402a8ebb1d8e105cad788151042005c73f800d1d6e007c9bf83491b6e0174488434980aa3aec76384172b5e205c42885d10b9a14442ae42e19192005a13ac0171b7e301c6e74151802e3cb46038ef280ab01540a7c61f26b2005a02ac0170092003421689550e65003600680550c3e591c3434055801a015475d400d80aa005c00685010a06141c0a7933512963b02006c0550ba217340068837109e09d40a8855c84eb187cb23861f001a20dc409801726b2102cad787d6801b005c2e985cf0ba25fa426f84dd001a17b41fa881710a23a2c20b8ece829f005c6b68db680ab174c2e785d1029e1414207827509be1374002805484eb174c2e888371076204c40583ed07de179c719414f802e053c28685091b96252c796414f829e5fa40bccea3002d053e41b88131cd63cca02ac00d0bd2117c1f740358a26143c6e74017806a005c13a84e4806b0d2400b82e1029e13942e6845308d6027401a8179099211a4542403589ca0d2404e814f08d615e400b803505c20f3c2e885cd02f2015454b434989ca053c2e6801708d6174c58785d1163615e401a82e1079e0d2402ac4d507c2102c1fb85751bb23b9ca5580551e8d0d26272814f08d6114c00b85cd0ba62c3c17084c908d22c1a0bcc5d30b9a2c3c04e8a8e802f15e40bc80170a3616ec01a82e1029e0f3c27285cd08a611ac7808dd9090215d477394ab069233da28dc2e1029e13942e785cd1a12114c23584699e0212047738349881e3ce200bc035029e0f3c27285cf0b9a005c23583e11bb257cc72384690b7e532c39f8d33195e3a94a5585130692398a234d8090b9a173c2e88d3f0b8214746f1401787c216f42dd817905c21324205858f09ca053c240857508d600d40a783cf002e1d543a787490b9a376477394ab00aa34d469c869111121caa0bcc035029e0f3c27285d30b9e1734692817908d615e42ba85bb1a3652ac6ec41798b9e17342e98d25006a053c272845308d236fc2dd8d1b0a263bca01ac14f09ca00d40bc40d79072035a234c14f09ca114c2348ef687c3053c272817988a611ac78040358af205e462c814f09ca11ac272814f006a3c9c7378f391e8e035c28294311b0105e6170814f09ca17442e681d7263a1ab4b2d83e10af231640bc80130a3612046e68d2d08d63c9c2828f388a3715ec220934d0bea146ca574579829e139423584691e810f862e785d10b9a14ac292957d26b634fa170c4e5029e11ac3ab42758b9e173458e809d1539053e13a861f3016053a13acecd09ca053c74687db08162cd47548ec7082e3aea0a8c4171d8d053e39a8ecd09ca1cd413a8d2107c21f140a781510992206c75d85cf0b9a0b842dd85bf1a9619946a342e189ca1cd413a8d2107c21f140a781510992206c74685cf0b9a0b846998d350b7a3892170c4e50e6a09d46db8d2107c21f140a7881b19de141c2e08eb70e7e1604a6c415189ca09d41f087351a421f140a78db70b9a174c2e78d251d9a11b47468ec10aea16ec75b8d1b0a0e3aea0a7cdb70ba6173c2e682e11a4a2c3c0a8814f1d823a4439f85c91d76139cbf88eb685c3007c26485cf0b9a2a8458e8b211d9a11b474686651d82120c21b8579164a1cec39f82e11d221884552c2f51be12a8626485cd02a2053c04e8ec11d222a8439f980d15491f1669087c507c1348669084e50b9a2c1c04e8a849a4309d439a8db709ca173c2e6881b1a1216ec67b8ebb19df141c75b85751af126a624489a890371cd469447c58ba2173469084c91a822a5c1648cd48e6b35cc1f04591afe23b521f0c27509ca1f6c1f084e50b221f121f0c7eb0d0e5fc439983e10e6a11643ab459188da1d5a13ac59109ca358413a85d30b9a33ba13ac275103612046bcce8d1d9934a62728d291d813586272842b04e934a62368ecc9037109c352427584ea1e6699a8ea88b234cd43ed4275a66a3b3476395af0f2a21dc40d87c90c52184c2c88df104ea2dac10e97f68b233b1caee8cea89cb16446b084e5266a35e228fc5e709d22132272cebd1b1a139420e8d9689cb36342e785d11b2e185428f884d10a220d440584e51b0e14141e9800509bd13962c884e51ac1147e2c88d611b1a17442e6855d0a0a361c272c6ab0a3e34a206bc6a301ae13922c8c5911b221e646bc84671b3516463cc8d7900721644280851d1b0e3634bf4883b1016365c6c0c41d0c2a0f4a3ccc61f2c8e1e626bec615083a58c41e94d299d3636022c8c7990b2234a46bc45918b22144c6c645918b2235e401c8ed11afa3b846cd44118822015673680549dc31864770840b07a639b46cb4ee18b9a36342078cf69da335e43cc85d30b9a366c2288d810902346a2c8cd290f31017602e805b0b213b3e4648dd49d7b366c2338d909cff022c0448e7e9cf7174c2e885cd081e157442688510f2a202c73d4eb59dfa11447a34eab9e7211447794ad995b212142664ea39192372a74dc4511b353a4e2e985cd1a42139c68d4e8d88b211ac7574e8b8ba217342ae4e7f9c76020c7574e7b9c660fba73cc01f120139b69bd95ae9cd71044ad7431f863e2dfc1568c4299d7184c109936c93db05c40b4875f19d506864f681a0993b1c3464e4e679192029c34e4e5580ea01bc471898a9c97437c23590ec9c8b) (ReplayFast.packedGroup 6 0x1ab445d938a84cf0e7418c84470159094e01a8253073a02ba129c6ad006a5d22102c6a1040907ee22187a483df007c46641cb938200546fa40678512016446e4035806a019c05d4183823a211a0bbd78f187d0016002959e82e300143cf4169800a1e6a0b2c00510e102b639e87390b89019624f862a806b00d403380650242071c1334065806a01940b387390e7a019cb1c81c7003e05a40568da512d6059472e89a282cb043450440ad810a01cc0564065806a01940b080f5038e37cc08e884480cb01940a7c2b7280a317201ac06502f2053c0b180f500ca071c00f8079006a24bc4b988a4829f03ec032806d030501960e3801f0b7e1cec39b8065029e03d499a816502d21714ac2807903961d9c4b98967273505a60338446829f019439f80e39b3e350c62e406580ce071c0328073024218d2032c03d00ce58e403380ad010a558403287370e76268ca528e0080cf0e844c4806701c6053c11480791c820a0417084d51c46348c75980bf05de42920a7c0e30742053c3ae82e1298a07ec166414f81c60e8414380a700ce05dc34e40e3ab56019c1d0806d0ec1019e1a485bf00ce18840718c4f00ce038c0ef822106921cec4c486ab0d5a1adc45186f10d5e13141dc939b0eb2180484940e380ce18841a4873b0b7e0e8400f93b72b5210d400982851a86038c13586cb2a7e53a44518d050add038e39d801f0bfe315420181ee80cf0d2439b873b0b7e16f41d0801f050e3afc053817702d2019c071814f0be617f42ff8403059a27341eb88bf110a54fc3729098829f038c033821306920e841438177014e0a0475f87370e76007c135888504a605c493294a52a1a0a5470c84d1029d05c61d0828706923afc05380e3003e2214129806704260a0439d8327059a3be4ac281db0d2e12a42ab83451922127c5ab81c316be3c642b58dcd10a9038e1d0828106921cdc39d85bf0b1e0c9c071817104d61bc4a6285c52c963c2497c86d11e065a0444f88690bba50ac7db426b8cbe09c20b8c0e307423afc00f8287014e0d240b481710ebe00b414087370b7e17cc2fe85ff049a341416990a72a7e27b447c89c681c70d24a5280672a1a0b0426883a105021cdc9328ebf050e029c0b4817102ee1cec0718295029f152439640e3803e1d7c016829f11ea038c4c1406786920e841438171014e0a0475f87370e7616fc00f8c5500ce268411b8291052627340a788bd0b8a07cc135434986920d54170c3a1050e029c4c482e1003e3a8444282b700be264a1aac6210442574421a891e86930e843ae94c503f60b340908127056e31720fdc3a10eba53144c492650536543414f9313056e09ec0fd965b09a20b041aa42e1814a376c452429d8b7e53a213ac9910225099e039863482f338b40e3817f034e31720b6c0fb132505463ee8ba520fa2ccc1948b2e829f0a4413340d792b2081a05dd44317c62102041ca3d05862cf2032c10f007a374a02ec747003e0adca02803d132501160878992806b1a9405d94ea802f3fdc3458ff8801f06844a4400d827e519c2c685bb1be9001600680051d76187c007400d802e00140068edb0d0e1c94755400f800a003400b8edb0d0e00d475d4005801e00143eb400f802e0114392805d000b00140078513007217442e68d7c80bb3ad40074055803e10ac01e8054808b0114006800f083a3b8a022c00d000a003c28980390ba217342ae885110160f4c30c8ee6801f00140068017001e3aa430f804926b2270420585210b21003e0028017001e1f6c022803d2f6602c402e88230f9201946f88f2508ee3a441788e7680cb082c01b966b1d8d01763ed8017003e00f473f8055910a4dfc62d84cc808b003c21587da801f001400b861f009200d40a7840b2fe25eb43994005801a005c002800f0fd636dc6dd861f006b109c9ac400f8246001401a8017003e011402a8161001e238a02ac005002e4da4022c017010a022c043896b1b2a4c7471a80451c4239fc75b80d71ca501162e785d10b9a161c69f4035801a1e62002c005006a005c29280df008a01540b692f4808b005c00f80df22ce01140068085126200b474980650a1e4dac76f4055802e011402a808702c202aa02ac5250d5636549fb40359baa005c3f5800d1b760184215803d003e00142e885cd083a01542808035180e15dc4838d011352133202ac41d0c2a1fac0068dbb085617442e6855d00aa21446d0887b08ee136c6d6829d1b4d00162e785d10b9a0b846e385051baa107402e855d000a18bc42640558ba2173402a405d8ba21734282855d0b9e17444268851106a202c26e85e907a50156b188b38801b005c006805d1d9d003602a8083081e01742e885cd1cd6205c428800d0fd6049c3d786f50ac1003602e800d002e05444648dc682a30154041840f1cd61e54403881710a201742e885cd02a214042928b390ab6368437a84771b59054602a8e6b0f2a21dc314808300ba05440bc82e11b5a1bd410f957e82f3005c23b88c91b41054600b80551cd61e5443b88070c52020c207805d1672143c0bc8151133e049c13a8451002e3d049b58dd882f31bd410e957e82a3017400b88c91b59020e0bc805d80aa003402e8f1d0d0e3ccc20885010a2a05442288f3880bb01542e985d10b9a103c289855d0a3e39ea02ac055001a005c75b87db1d8e3aec20b95af102a))) (q (ReplayFast.packedGroup 6 0x46ca31451f897a34d21a3c3472145146e08894ac8a2b029405388c91315143614380828a1311941164503840a084a27dc635036e2cdc47f44278b26109c5da44f18cea5e4a277cba3177616c45ce420d9c2a17cc718404980922ef2082c94115e5015e02b862d041a041200ac01501d61d643f883a689cb00f402082868677318426542d786761394823864309ca0b5c82344e5a0aa11ac7a8803d06761144824808b2a6a5fecbe5869c88db10ac59a433b86763d44828846d20a90cee828833b208e119c82a433bab220b5e16b842d20950b5e19d8f5105ae411c82a84611c42414219dc46520a90b5e22e9054852f1abc4484151803e17cc2fe869e817701e4041c0bb2886020c3c89437145d020e058808317de02c40418bf317ea0b5c51981c30d8a219444c85551666391424f815113c659cc272856b17aa1b443208beb021e16144fb408385ae02c414b8b41168602c450981c101061b14197c86d100602f214bc0b101060a5c19d84ef05ae1554b7442d785ae13c4058832f168202c45a18fef0a110cbe16b84f101620a5c27782c3065e3fbc51d432f816213ea16bc0b109e22e4c722849f065e140c16b850d052e0b0c51d8083038a5622286c2d709e202c45a08b430a132cec27dc8cf01050b5e058832f09e20b5c722849f09f616d427e8b430786020a281c0b1165e0b0c51844fb81fa071c1a2895a89e3391424f80b117e62fd45998a330ef22fbc0e18bdf0bc621943f384f1065e2f5427d8beb09fb4d5410944fb9b320854ab744f1816228cc5f781c31c8a127c0a880071d92397a277c0b114862fd214bc0b1052e0b0c5f944e58aaa235226fc4c1277d137635987d91349125638180ad0d6e1af446e42038406084a234c59516f9117e39b873b0b89114e0cd8682863f0c7c4be8a26889f50bc03584f08887012caa280350201091e3408246884f16ac5d744098f221a54b378c8f0812029c05287910d2a19d4be2801f0822032c0378121132510463c881da8813565cb37899f29b90fd6714937e87df1d8c36e8de687db3dbc7aa82ed1f350fa63ea8db280430a1c01043c189de1b1a1a4c103078215342ac834915360ac463343e1874e360c1d543d7810235321e0c3c10aa22a8a1e0c349152e0ac463143b98e7e12821aacacb20850c8e56990de82a702c4143818502a50c6e01a80ae862312140654305889e209a170c1f511810a86a238102852b3da4bb5426b96ae0b0c7d1426786e6099c12d96cf058e0b141e04267a8860b34119828084b7096c558837f16d1096e1c48aae83f723ac065409b87122fa2010c02114410206034809b01020a544cc873f00d20204ba583590a5e1b0c356806711760c6405641e9a0e641dc2368f5480d301a4223873d0d2a01a4a218079013501a6356839d05be038401182db2cb61cf439c80690fa602b42a486cb29d20c64310825318d621e409540698d5a0e7416f80e100460b6c3b481e90bea1884129828318d601a43ba8129064507a6356839d05b625a4365409b8e7a1ce40fd86bd01361f4c0f4825b04ce094c141426781362e940fd425b83f6026c5d281fb0d7a1ab404d86df073a0b7c00a80e11e6a4cf20f4c6ad06b2500c0118950813707ec35e873f0e721afc35682dd002a0f7cad2839d03d21cf400e9387214e39846f38359142e4c7401a837304a6172c09b826707d240bc12d8305135e29fc04d8b0284cf16d45eb8bf9147230345f48c0f0652165c26195ec83f707ec356873f04ce1b2c040852e84cf07ec35682dd00461cfc50b85f50c3e094c78841fb8d5a59f439f826704d602b4188831b06320a84361861f0c4213ec9a881fb006a094c7428ca3036213ec3ce82e1264a16d45fc80f119b90b864df82f320f507ee356967d0e7e099c15086c309f64d4430f85f5073a0b7c0118253036207ea150c0810e7e1ab4365829504ce094c05889710b9509ae150826b0d5a2b42150c08104a6099c356967d0e7e0a8436184fb26a209ac16f8023297e2292150c6ad03ae23743784295873a596c2b642678dd202b4764935b273a1cfc35680e904ce13f4b9e945e84cf1ab439e87391d92247437480ad03ae1b0c47595b281030a84356826705b60b84056861f0e7a1ce43e986cb03ae152416f801d00460054040849f077236f40cf900e81030a84356826705b60b8405683190c3e1cf439c8549052a0b7c00a825307ae0d54998827901020eca1ebc2a10d5a099c16d82e1015a0c6439e87390fa64e749ad82952a1a1dba1dcc4291cad0d56114950d05990a8639e86ad04ce0b6c39c861f05c202b437383190fa615249ce935b052a0b7c070801d2cb6094c01a840902561344160819f07460a841aa81e704f201e44bf83b3a5b648ac8b991a525ba07b47f9435584520b321a4ccd517da3362170c61f0d5a099c16f8015052a075c47583dd11ba1cf446382db01c204a403c86a685a723cc7ae42958d5a099c16f861f0e7a075c46680150d360f72133c2670d5a187c0eb88cd2989099e1338015052a270215bc8d924590a5613580ad0d5a59f439f826701d24d441698023002a0e741ac861f04a600d40eb86bf2c8e0f7414a89f51dba0fdc1d94295a66e18cc37585fd08861254160929b0b424b8496384591fe909ae1ce844684cf35cc35682dd0c3e1cf435681d70d320e741ac861f04ce) (q (ReplayFast.packedGroup 6 0x1eaa0dfcb8314561e3c07b8abf174216a40df83892bda127c2589357173106fe56281bf03c60c9c5b3972d26b615f49b1839d1dd106fe07b8abf174216a45628b83145606fca1588630f6a5ce45b9826b0cee20b2118cb7306f219f207bc0f70c1907362d5942881ef073401a8bc1124a03dc5158b8304d619dc118847f16ce54ec459423197060e2c5e041cd897a28aa08dc77d0ee503de51581c3006a2f043be84bd0b56178c4368803064e56845c140898e4e1b22042c1ad033e03dc304407d874a00d41d14009aff600249bf8087010a00f44cd82312485002603e840b0012185c0e4820b03b202bc9bf88c9049e0224042808713360b5c6f6855b0186590420e87c1240a462c3e881cd0512121c11489ff2b8a046c72b836f09aa531440e41338c66220a03ed37f010e02144cd937f010a022400481c9017e01e403e9449020501f615084ce80130f5403e80091ae64dfc0438085133604cc05788c906160b5a1eac40b2b210026099807d0c2e07241058c8f0186487420b86291ae648c464395df08ea002203ec07d26fe0214043899b244d01f603e81338852564203ec03d1b8202bc12781c926fe01f41ea8d730416487c8d092b9044a1954099916a87ab4dfc0438085049e266c34481c90416030c909841f0346232416b430b849e086cb4d844b034648520e4cc8f26fe021404387a103921fccbfd88cb085a125c04495e5007a27041ea80650d2e272c18582cc839302bc9bf88cb010a021c3d08c8f2bca11440e446338186144c16b462f8a3a2eaa0e4c24f03911146647937f0c5e232c04280870f421142317c0af26fe021404387a101125fecaf281d90c5e0a02228c40b015e093cbfd803d05ae001c118821b0d16068c9098451240518be17282f315962b3404096e1021e36e428e88568393102c003862f05ca0bcc10c90772086220c4e286ad0a020722317c40b03b2484406182d70a26309c441462d80f237da315c9451fb918566408329196d17d66ac8a6c8bdb17b419b8c2e8bdb30a41968c468bcb179414145e994322da41648b708bcb4d3445245dd8b4e57b22e9c6bd1aa50416082938a8067174c01d80331f99174e77291028ba31b7400f94e100c200b22e7c2830105141e01a8752889317cc2ff86db1ab900c616b8449006e3daa017c5a30b62000437685e5005e102c21684291e0a17a401885cf00663d747b18f571eca263429985068b9f00042e885d30bba173c29986130a0f1a2431487bb07e500c62f485e50b4616c40178429085a3c143768037006217442e985dd0b9e263429985070d12214a2f4d01b006e368a017c5a30b6200bc6e845e7949a0eac0a945e58b4616c401789548bbb3dfc018901e8ba740640188f768ba340740188f7c8b9f3dc401890148b6337147b780312025136626c80b11806301451a8bff2f2a2f9467689d9119e589c5fc8bfb17fa16064ee949289b302c42da8ced2f1630145ff83c317c904160418105068617ea082c4d9020a0f7226cc0830b020e2c11284d88487127c25a97b50485136607f8083016254341218ed309b1160607f80b11466070c5f884c701060cf45ea89e30ab2136603c8dfa820b020c19e80b108f203fc1938035017616d464d8dfb096a15642f2886510da22644018bcb17aa2fc431d84d881ff02c47d440f7803e03fc47080f702090fbe3c683ef11f511e63c2878117e10f760588a90878f1de444b872e82a756dc293852d07ba061430f84792f52143414380b1041616d40a98e152c8e0f1c21484610b010f7630f804307ba173c49395b70a4e14842d88043054e10b43a38697056625bc0588c09183a55d460d45cfab6e14b400584792f5216c41279001085a10a4159806524da43d493892571b0a380a2e6c533113911e630f964708f10aa693d927d24f21a2c15444798b6211e42e68bdb05811736adb85b10a4217342148c188b9b49b4adb84790a5a002c938852124d649cc37685010b42495caee84170c524f84c038cea8b034a0493f90f924de496c68c8fc288f356dc29680431ba201e42e7800b2b6e10b42c085a10a42149c0c2842d0b62010c15382c108f201bc61f89850b99173e00585b12b2210b42c080650b4117365808a9323f917062c081948b6340042168697085201e4aa382cc878f386c1e34249849e092412c45a1a1ea0bcc8fb459586861fca2c9c34314390b9e005904505e60b9c8664591aaba35122c6c2a70fbe00f44c5458780163844698841d1cb1031e063860880d31ab403486cc8b0301e40f3457b824e35fa221c0df0d56110a1e3d335078d15e620786ef28622ce22bbc97311c115d608790a68adf027404f85b48adb2a2468982c91981158625383af15f9156e06196951652107c90741fb803e23740fd40c38f3a030cb23855a8abb082c041455ba47a482c2ae855b007a5a949b3455b8f3a156cb2380c38d2e030a2adc6f3247a482c2ad846708a2216c91c92212ff62b640618e971bfd157691e8faf0f3a119437996472455156e061923d0d2e1e74b23855b24421bccbfd827f1ccd156e228920a8187007c3ce80c32c8e1354905923d0de61144910808b1caa5fea061d22b1c460b0442d801f0f3a010ca1f84290ab6158424b8c5301861574af245618086007c32b808b1c51157600f8e288ab73ebc91584652479152604580be8237) (ReplayFast.packedGroup 6 0x163c41485ad0b4a27f425e86bf00062acc06784e709da0c4c32685cb2ff60682001c5ad0b4a27f425e86bf01ee102c00188e72cbd035e1648ab0819f23dcafb87170b12066c0d280b5064e1afc07b89fd038615ac2a08ab6816b04ac03785768007163c3768559051e289c05a84151576139ca7994930a360274abe875b0ed2066c0d38b6f031a000c5b18e87068a359a05ac6ed051e163c07e8035084d027e0b68035003e027c01e80a5110a03e45bf806d1de201e465e890701ae338c07a81c719ca02d407580cf067a089c63c8793193e0e6c69881810a3a125a067c01f0a2a027a05acce501f22dfc00f809f007a029407a82cf016a0cf44c540b581f22dfc00f809f007a02944428c5d016a29dc03c8cbd097201b477880d719c6026463c89870daa033c58596730c76154424b8ce119aa27d401480551d59033e44f88950f4e1f8c067818b1d1103e610580f90105043600f888500de032c4c940f9821a1a5c04f820b01f203ee626821281f3043410582132f1e1324663803519ca007c04f80a5014e221406b80f5038e01bc40f8ae1120e262c47f8345061e03ec0bd93cd022a3834be880f91bc1045615f8acd2236336c56082ed0866477a07dc1c7003e241cad484fa81af045467080d7164e2dfa06bc24501ae03d41a181c701f5091607f81158812027a086cb2719c1035e04f840906e6035c66d823f193e338417087ef114e04341d0892119c9043611f828c81f7504c2c640d7827e08fc07a81c701ae0dcc13b85bd0301035e06b834d01f601e4086811481f7333c04f8a7701ea32f4a4884b907a203ec9244115847e327c07a81c716fe04540da8c78822b0bf4168832b2b4a46ca086c23f193e03d409f81c701ae06042de8ce50e1a163c04f810d0fca221c9ed840919c1035e09f80d7048a0452146c0350749091604f80f5081206a208ac09f038e1d7c67940d7847e035c04f410d847e027c0e38327068231e49f48cd502220454422803d0ba103ee204824481af03d40e3801f0256042c0868ef1121e550c1d2409f81ea071c07d837301ae0a3442e87f7013e08fc64f82e119b615fc2c785bd09c23392170d38d2a3e0b3ca168c78813f035c07a8569013e5c8407d428d85c2035c07a81c7051a163c1f384e189fa256c11f80d701f60dcc07a81c719aa06d464f8c792b4a0b441518f990fca01fc27044fd847e327c04f8ccf09fa31e4ad282d106562dfc03c8cbd29d60f4428c44fd81ea2cc21f3c0d701f603d40e38ce301622fbc1cd83e7193d0a3604f8ccf0e4e03d40e3817f0afe04b409e8cdb051a32742b88c9f1152135c66a94e50d91035e04f80f5038e00d406b817f0afe04e409e8c9f19ca0c9c364834109fa31e206bc035013e03ec0e3816b0d921ea41a0834316fe035c10944fd99b62eac2c3409f813e03ec1b984fd19c615e42c7816b0b7e16ec2938ce5153e31bc66d870b0e5e229c3f78cdb01f60dcc07a847713362e1c424902702da0bb41cd938d193d15e6170809f038e03d40bf813d193e13f467180fb0f2631e419e8b7f0e4e15fc66d81a7064e0dcc1b88cbd158215e227ec09f064e03d40e381b5047e00d41a18c79193e33945bf85a30afe336c32284fd19a9168e01a8ce5047e327c0e380f5036a31e42dd851d19b6161ea72864519a9027e07d837314ee03d40e3801f0b0e163c2df85bb19ca336c095810f18f2027c11f86c10d72327ca8f87f50fde1fe445385f90e62331c67088eb2b2d027e63c8ce519c6261c3c98c9f07362fbc04f86671f69161e07a856887cf1e4ca288c7881f700d407d8ccf01ea536409f81c72aa650cc13b800b0fbe054c5d5963d08ee267469840fb838e03d4a1981850b7e09dca6c813f19b6327c09d858f1a86367c3ef865b064e317465e8b7f0af206d407d83e68af333943888ce318de4fac32088ad115e22643fc86f92b16307c3688cd509ae4f621f3c0f502a61f7c0e381b50426234c50f858685c300d4672405d81ea01740c2416d81622fba0b1c0b50322350a0b0c54f2aaa505c56d40fd827e146a07dc76b19bd03d607a816d05c20a040ba828281eb05b417080f501f6071c07e8c4b02c2058c14340fd8af203f40ba933507ce3bd207ec3e701fa168c2838e748b470b840b682868af305b417080f501fa56ec328416d82da50f21f3c2e107360f9c464828487cf0b8409e80f5038e08e46f942e1810605b6093857902da03ec07a966f136658ccbdd811d05c105b62bc823f01fa007c01a84492cde596c3a9942d2ede01e4acb963303c20e8c036811d29d60f9c471816d020638c44b3840c8b3331fc1948337192915e607e856f806a1b22285c4cd0819125e1a98ec485c3007c17043218f160c821c3c389070e16d2243c78d0ba511d615388f088a314142bc415989720562221c5a30b610836214820c839714840e543d5804621aa0aac61f02a900a601487b0874714942214151867a0542136c1530a1616620e8c1d104d9085e10b860a861726dc9d142a1833e37ba118c40b1c9908461088c2a840f02c45e741e392f229420eac1d51bc9074e0e985ff040e18143568a4a837f35dc4df40a18ade29040508a0e81ef2ee40df8bc10efa03dc55f8b830722279451541bf8c1a03dc55f8a2b17061e2c11881bf158a2e0c3c58a2b01ee2afc38c839d187e16e41c48bb30262))))) (q (q (q (ReplayFast.packedGroup 6 0x26041d9436d87fa35d41b644638a52119423192408a533ed42308fb087330e6437a85908a3f0e9c15d88d28a373f543458fd687fb0e9c1fe42bf857e30c47c882bf1941145e7c0852922a114565848a0705922bd2180c30121d913f617982e5208513ee119872289e3048c01f8127003e25cc242826285bb579416e44ef98a20a02276ce4b1ed5139e05f808b2eed138647c85d889af2c8c2db85590aa2209225cc24f0a7d12ceb2592f90ad65d42256ccbf096629b224ccab1055a281224bc0350b85122e16093a3060910d628e8c0687cb02c43468114866300ac6688331149e0ac454a43318662122cb018498866301e41988b1707120f946978a9519f234d4261854d2cc90f961f283e71a6a34f41988b17086a0f0a1f2cd3b07ca200469d878510d234d454a8331162e06ec24b85ad0bc510ce422841392820a0a1f2c78506622f2c58b4331952a125c01a8d3d19a207043bf84ad1a6a163c2f1886d100656841f2811101ea071c19843e5952a33440e080351a7a1dfc69a8497095a163c2f1886d10060f94aec812c87cb34d42198cf91a5e2a5466884b9191a0f9468e89f9082512e607a81c7115510ce2198cd1152a34d40e184ad0b1e125c3be85e310da200c07a81c7097234ec03c81b515ae568225cca951a6a070c256858f092e1df419785e2895b334469a80f5006a34f4015814f02f20dcc54a84bd0562293c23f8327182200ac13e94f909330ca464644978a3e2a52245c3371a7510d625e8a94886700d469e4427815a0e9a20ac0f50995104e1588a4e87fb0aec0a942a5a68e0a947328637132e274a152d30f05490fa6570821281c703d407143e7868632ca1d2c39d11350e16037807506750dae5c78fcf13750cae0d394b285c3188421a42d580be001c73e42bd81ea05e20dbc0c71b7905f607a83fc825b0b845cf8bb702fa2ec45148b81036e2efc385812d01ee0e2c494412d836e2efc5c0817d176204b455e8bb7057a0c4c1939626857b04b455e823f16e22edc1708b9f171a3e0c2a98384836f04b4195417d970228a40968abd176e03d40e38035177e04fc16a8e1902fa1df41708b9f0b4e007c15e8b3f2826029c4428163036d0b561708b9f025a2af45db80f5038e00d45df83731702020c1668e8316e21c341b3884301ee22c440181b5128e2d92096c2d505c22e7c1b58ba9176e151c0a6812d177e17841f38bb109ae60f2096c2d505c22e7c1b58ba9176e151c2d48a2903762e04a1580b10712218c59f87b5059a4f1c0968d1e85ab0b845cf836b17522edc2a385a916e203c416a8b8086d728a40dd82e1173e2edc2d483a5177e0fa41b580f717a22e021b5ca2903760b845cf8bb70b520e945df83e929ca0b845cf80f10b522e0405882d5167e2dc4166839d06d50fa65db811105c22e7c514801f0aa615545c680f7303e240c3c686dd06062e5c74a8b810b8a0f8c05c878b0cd6396a1d2cbb70efa0b845cf85a9022228a40dd8397074a03dca72830309ae0f8c1f38553171a607c5cb8e950172396c447874d10c6221c42143e79b1e1fa428b43a585c22e7c07883970b5228a40dd88b710c61ed404e815c85c30b845df83a5072e2edc1708bbf074a1df44f28a28874b2af41d280f705c22efc5db8b81066e233cb138ba90b022ec2060c3e728ee031430480c111c10f9e33d867f07f10e9651482e1177e2edc1d28abd17021df41c8c39113c90e965148bb703860b845df8e19023621b44018b8101ea071c11f81b516e22d941bd8946862703d424542e18d7e00d455e8bb717020e2418982e10b1e3864af642e181062e045db8035157a0e241898805100221a43ff889907ce0e9401a8abd01ee2edca6385ef17520444a4993f117623a5417043e7976e00d455e8389122a28a41ce867d16e10eb61c48ed2874b0e941898b80874b2edc7c18035157a50645c0432b806a2af2189c3370d7e03da170c1bd0b2e35ba16ad427274e50aa0fec011003607f447e4295852a2312107cc4d041d0a5614a8498857f4c2461b82b114d50a3e4848282851b03d470b42458c0a0b541264243850e3afc07a93688153267c05441a981ea06a2116cb6101ed076e34581a5816204520c6d4f9046a0fa20c5c49f1f0613c4256416d845a40220b2c32914f1045660e8bf1022a059419b8c2282cb04545d2832917b1045608a81650b5a16d20b2c0350b56309208ac11502ca30542a680bb180104569c781152b9105969c582432bda0e1c1c58035184904569c78035070d033e2e58da9001d000e0018035019d03ae07a94b8819f13bc2c78003019e16ac2138b7f144e070400f80eb0e961c244f994671882392411f80f712362e241a7806f121d03ae06785ab1e8a03ac06785ab084e045475c8b7f0efe0eb451381c101ee3a1c44987fb02ca1b543698b6329e62e9a08ac66b019e16ac75c8003084e3d145bf8a270382007c08a8e8719a6199c59e82b116a63a0cbc78d51188254ec778834e822b16ac075d7c5063d033e001858f084e28b45dd84bd0ca62efc5dd8b85145a007c1a7834d06e60ac45ac8677019e599404183271cba029c71440cf81fa2eb41a7854f081203da001c4130006033c5bf85b3173a03ac07cc6c31bd103ae51382c9176d033e55d80038b1e20a42d685a500061e3c0ed89fd097a1afc07b80cf09ce2adc0ab8ab08007) (q (ReplayFast.packedGroup 6 0x56541518351003a1f3c11584a5236d0a3e0c682c91bf6040c077822183360e2c68a418d8ada040c5898dfb02b606340cd8a8b150e08845ee828e844315b40818dfb066e0634a788221150d0a3e25785148443134cb4d419b9a3e0e740cd81a715860da20c6c56d02b6297c19b93231626040c534828f06ea0b4401a81950a2a2f2c097830905e2042454084d3260213cc8dc415b962637ec081801f06c20daa00ec2cf0592582464293230ada040c00f938707122f2c07787ff05760b6c16c87e7025e0a8c2ff86050bee007407082f11a0610142a24149803e07cc19e87d5031a0882083c2cf06f204bcabc87f50f6e056a077cdfb16260b240e0810304661294083851501de0cfc64282f71a16052427d8d1f270e0b3c68a83290efe0ef43ff87e72a1610ec68142f7820e14540778dfb16260b240e08103003e04c417b8369073a34543bf870b0f72304c1a180c085ef041c28a813105922c4c6fd8103046603bc19f8c8529e233c405c84a503820b3c19482118ace05661818d02820f0b240818dfb29e233c41cd93831d06258439084451a16133c0ac96f281df4c8c2b681031bf608cc2528b1305920cdc5e587ff0ffa1f9c44380ef29f232140838d150e320e7481e83a4820f0cdc2b98d0b09f60b3c4e2950b1a0503be991856d066e2f2c3ff88990fce1f840a68dfb16260b241588103016230f45bc8d151bfa02640c78d0b09f60b3c17c82f701de0cf464286d51d125254585810704210d8619e8b1282e31f9c0b842f1aa1a511c0f5822b179a52520cac34303290aee64b82c91955088608181950686007c11481f71231065601a82df1bf6040c17882bb03be08840ca86af0faa543405584cf15510aee01a82f105be37ec0818c3d06c2579419e82d909aa388cac880352b86579400f82bb0e7e243c182436185be37ec1b082870e7e53ac1ddc4d50c710d8616f8dfb050e135439f86c31c2a18e2178c2df1bf6040c00f8361077611e480082f088f300d400f95e5007a23a44d9418d83be07840f9818c877726ec1b5c1f32d8e043c3ea81e11ce50d8616f810329d60d841b589bb099e53e4b6389d112110d86a7582df006a37ec081801f05e25794ae18073136600b434084cf09cd0bc626a977685bf040c33b82df298a040cbe284d885bf040c34b82df1f9e133216fc1032f8a343cbc795850cee53144dd82f1197a2a1464188331a220e2c0e083bd04660b7c3ff829b0d623402178c1030cee5314be295852f1e1a5c24f89bb18660bc49c182df1556129c1dd836107862c14b32436198ea33045f689e285e326ec00f8cad051e0bc41b083bb08fe0b2c64b43bb9986345c477966485e332b44dd82f11986345c67e85552cc90d8601483b485e326ec1788cfb0bba3302178c9d9194e1e4c64042dfa8ee08cc0d381ad094a51d2165cc750f2633020d8c1b101850aee26a85d50e590a3e52f8a8914d21e4c545427b92ee448a133c3a70576002a123d1371ef611ac88342458f1211e45f9424384be5ac20fcc61326961e8a0f6c90d130905d699a8056815b184c894405980ae016410581e70af5016602b8e3d0416181c02b80070d2e084c6bf805f1cfa07b48869661224601640ba91210a66335c1618a9880b335fc109820b00be020c34b804305120164a00867f11ca017c18a8f59025204841a287050352099c0a980ad09ba17c400a41ed9afe084c094821b211e07b4105821b211e0bd4176834502a61c1426e91e283db0c3c44041e5848a3a3c16f417580ae0d040aa40578d2e1a3c0ba81e500ae4e6c2948551044a0a5a02bc1e500ae4a8c0ba8fcd048607b420584a51c4e15441449207048e3e540fc910304520b2c03081f705220eec924827b0a52015c25280610466389c00f8963074d09ee1f78c9283f314a413c81f884874a8c30992a483db154429482432206089c90381f904f24a948cb81ed051d07e60fc92068487082c144936f05961f0c3cb83bf0c8e192c8ae86250dda07cc715920700f258220bac529048605d413d827d22064924093836082eb14a42a88243064e4a9411381750501090e2949207048609fc0fcc1f92491090e903910304860bcc8364243a2064a8c903821f03ca0b948e786ad0d9e1a3cb63812c83cb0bc40f292492206090c1b0c2f520d9090e178852904860796178910300ae14a429f863927360a0c0f295db1b060d848e782ed05ca41b490389c713dd14fe17892a50aa214fc1938175844a14a413e919722064a8c309820b016245745e287c12c8200240ba906c8a7f0bc4881920705e6232483642f18aa20bc492482270a7e481a178c55103f2089c90341f985e207e48364551800e015e02b840d085e040a29fc52909ea09fc13c915d254a4a8c7e681ed232d015e02b853f044e015c29f95472c9e17cc2178231138514fe2a885530d2e14fa2a9d207043e4a8a2a8d2870512015c20692a30c52082c111915d2bfe1f2c43b8ceb25490a3e111915c80af4a1c00f80b122060a3c02b820b00da4a8c67f840d0aa2481c2a9906d0bae244494f929d0dea17322a9d2a301621a3c0d1455181624a8c093868f034641b202bc6972206015c90382190a7f1a3c0964057a2064a9430d8289250e02c4093906d006e14fc02b915c8a7f0a3c2178c4c851f551c1478529a54a4a8c34b81da884b0aec3b684248767) (ReplayFast.packedGroup 6 0x4ac6c586950f1e24b20c7c01f0456030c10e8031031e00d4109822c806301bc205822b01ea1bb43c896051bd63ab4ad5842d081200c4109851709da3ecc05883cc845726ac0e380f528a22d9a10ec1c701ea51420c7c0f500de063a073d6d90cea1a5c00f806d01ce2324278849d114a031ca7540e7adb219d4304849d003e01cc0eb9585299e400407341d7857a27c44c540e7adb219d4a6284112ff6039c2e5801d082e107426b928a83ab5b6433a89f126fe232401e81ab803e262a066cb671bd902b600381fa80d70c9c37a960501ed01a630f83d68067185c05640178d2e01a41e7863927423fdc00b824f03563dd4066840b00663eac10e8ff305e6115c0358f5a8067033400b824f00d20f3c7f98033085d03360348ff71fe6107400e40178162005c08a403380d206ac7ba861d079e00cc003820b044a07747c28ff7002e1f0c20e80cc83a353a40e841ab9fee01a40d5841d1fe506ae0ca8069079e06ac4f4801c835701a41e7840b1e1a1032035cc591fe101a67e685c11eea3fdc7e6861f051e3d6c7f982f305da0bd47d58f9d1f7a0f5c03484170b2a3f6a034c6ad03ae3dd47e6861f051e3d6c115805900d20f5c29086ed165a59f40d58e37079a0bcc31286291f0a3eac1fc81d51fb601ac61a942f0e0a1c0c32c82a48357020412781ab25350a3e99a8fcc845703b42e08f04844353dca1b421181ea1eb20fdc40d0039077e07a857e8377127c756419b9bda00720cac0790039063e3048ac6831b3eec6a14173803e02bc1508ac682e337dc510415b98be2b1a0acc2e702931dc416b82f505d6432a081c6ad0d6e35d2077c40d085e0072060c123009301340939001009a0d0c0f38e1b0182167c024850c8183010c02680c100de0d0c0f38e1b003e03bc4998f21092a37f2077c04d0242010c0d48b7a81830414026d001266a01bc03c881f0c121fccb37849b0b8201341608630809b030402680f51c2e14b4060c1b50c3e1ab406083432dc22b0cad28023047e07ec4e3871906ba0d9427785e681831ab42ba812a804f2c34847401d803a0b7c4e1801d020619dc16f8083057228dca628dfd0206009c00e82df010619dc15c8a37050626b402183272f8a13941b98697093e001cac294cf0292084c1488237298a03bc09088cb018202220a4cb8913d5009e00e810305be020c00f802726a64f140d680c5045608cc0a4821300320d5a0a4c103294a0072077c01d05be2e4466182c3151503060b9834f1e21009e00e82df143a040c00e97c505be020c06080ef16ba030c0138b890586381a013cc7d004d03be00e82df01061a5c24f8677298a5f1400f8db52a7600fc02088b30c125124a3b800704563b245c582c31c0e370a060c697093e19dca6297c5003e2dd45368cc1198632f40608c751b6a54ec01f88b30c122bd4a3b947d192d030617e833318fa030c5f68027ab0a533a00ec01d14da35c465e802702b626ec060856d18ea040c061835317da1d140778c9705b60b2c1688cc3237200d4269851515d204bc17840ef803a009c2b68cbd0182056c4dd80c317da04441a98a6d1ae237ec5898103003e08cc0cd84a500da0ddc00c8d7a818303bc013856d0f0200740ad8c7514da37ec5898103032a330c3c98c97046653c45bc8bdd050614545558099031e32ec27d93871246181416e4027803a030464b8a6d01de009c01a809f198635c40e1870d2b3a0732013c01d0182325c0a481eb02b631d47e48a6d020614540dd812f004e0b440ac4027962637ec081814903ee08dc148801f1232007453685150376030464b8dfb1626040c0778cc30ef60d2c0134159894a511c1818cb5197202e436b810902e20c32060c0ef003a040c6fd8b1329e232d43368233094a05240fa815b18ea3f2400f8f37047e01cc18180c10a2a1fc465c8c1301e2347c36b8cc30ef621d465d84fb1c2e133cb10414996260d0c5898dfb003a040ca868cb5095a056c63a80ef045207840ef876d192e0b44269814923c61a2c8f2414982b6040c5898dfb045207840ef876d2b49041e097837f0f5503be65f801d9bf62c4c081801f003a03bc0a481070466129419f8a5f0bea066c545838b2b421ffc40087e70f6e08fc1a180c1060614546098a812a7a542c54182cf09f5041e0778149150e0074589810314d20dd408384a5067e297c2fa970f0ffe1f9c15183031501041e0778a690456056c52f85f5020e05260e28a84820f0b441ba80ef150e0524b878a8b0ff600d43f783510a2903be00e8b130206070416480ef0576041c115960306ea321419482d10292345401a851506a21fbc3fd8ddc82930b44194837508465682083c0ef05760b240e0801d1626040c2529447067e33c464280b90652041c58480351a2a566c0ac4107990a0b44097821081df0b2400e8dfb1626040c11980ef067e088200ecdfb1626040c0c6801d03e6041c11980ef05320a6c1b981a7293d041e0818b13003a07cc0c682c90ada052468a8107107e340c4678d0c820f15b419b818d03820b240a48d1505760dd438684910b1e5c0c3fd87ef1bf6040c589801d03e61abc7e782cf273a041c9c696ef1612342c1158eed0eca0a6a0a4c103162600740a48dfa803b063416481c10ada0cdc589820b02060a24642828f05760dd416887932e0634543ff87fb006a06543f387ef0a2a))) (q (ReplayFast.packedGroup 6 0x12c30480cd2cde0a7c010964d2b2e5d44020869d052a0074b25854d0202009435f8ce9009e54cc078907a8203007406684772cde5934acb804b0082014c34e862109b60404212810382a6234a080c01d0042012c23b804100a60334b26869d0c42136c304966f053e356cad583e3010e298c14a97512c96109408f83af0dae04242a6815314de14dc7f3402188ee0334029804b196653940108302819b56ac23b804b0c12114c02084db0c425934080801d02564be406688192c9632c42ac80c2819b136c020804b08ee114c30495ab0c4259340958103003a040402980cd08e24bbca638643136104ae00f8be10d5e221461683b482070074080804b08ee0104029964d0d3a1884ad5806d08a6136c00f86c9153e24b49e7893b084a2bc420386a906da234a080d5ab08ee0244b26405380a6012c00f847708a618249ee95ab2cde01b4acb812b0bfe040c35c8ac7009e1354080412b8082014c23b826f1e4a012c30484db025659bcacb8111053e135471183b28257014c23b966f2b56136c0258609053e01b42298d5b18ba1704020966f2b2e09bc79293dd09b604ac54680251aea39c400e84d50ab60ecc531964b098613040b2412bacde565c072c4d501dd014e02084db00a65854113964f045e04a4090827f143a17dc783880f01ca0b341a295850649014e025860909b600742e08053025605040ce829f2c964be42ac80c319623a144d84053803a136c022958525de014a0a0c4470ed204ac0ce84db04f2050479885428283136c025860905321da497780cc8257012c229804109b6007c095880f110a050422386af0de10506020804b0256042c229860912d6365426d89130199040671881fa8097170402540cd996225fc061404b824e033402580f511920eec4f7852b1dde095c9ee80db0205033602581272b0a581426d92ef01ea0074029c0531d96531404883aa80a73c340f380cc8097007407a80410c420e8cb1986a50096014c08086cd0f521aa445081411c62147a029d43d00da232400f8052809750f403686a51192007c02580538a5615dc452404b8d4a58cc00e812711920a14029804b004a33a4469404b809603d4020810101b64fd4a1e96330c42049c00f8053004a112435b89171202502c38a829506fe0afa029c0f50082040406d8023009650f43528621003a136c00f815f00a621cc0a38e312a1a134c206402da8c608a2010c061005a1b24496851d00421012016c86f0d560184153802d2c9a56ac310954527ba59bc41e851d09d60ed4102823d1f8100b6030802d174a075a010c5390a7654dc2758061054e269c0ea8209004200f42558931158e021c1408a4d0551082603089a703aa075c9b1972d1f2a0824030862d03a908262728535050108162699301060a243c31c41d7a70e05620eaca370a1900b615384e5050e3afc140802d09d6254a06fc52501be05f20d0c00b012e054c92990fd083a144c717404b80960a32059ce4100f202cc18d8035077206820d8d78f0a0502ce3c7831b286e09fc059862109dd06be19a833701ed06860bb81a10812057a0d0c0352b8606bc0d88253081206820d8c03d006202bcbfd81c904fe446c3c7801f1382187c5b641af8f1e1ce4a1b8204834356142ab419b8dbe0d04b02418f853a30fa0b8c61f0d8d051ea7486c927ea09320a2c3e52421039e25b974e818f02043184097a506054c92880c708d6025c7e240c782a64a0c938845d24a1025e941846724fe097c045936b0016186406391ff05e6025c87d40c7a506119c93f825f011638fc6d589c726fe00d43648a9f08f9025e93f808b26d6002c21a9277008e02ac0a683cf012e102c1e54097966a234c00e4091810e039c00f8697035e5314b6c978f010e01cc03680310b92171c0ea890b0b36221401688e11e9210dc7a5893b07c21282043cb1108225b6404394c50122518c34b950d06920834b6c848108221e9406181a10132261c53289050bd90246b6c809109021a5a048c07300da00c400f80910b92171c48594930ec65202048d6d9162201cc00f809107b6031c6b9933e81235b641ff808708222c44039806d0062229405795e5119208249e88228810f5b645888031021e11c472b94c50d2e120440e80871ae60dba043cb110842531401896d90d2e12042388223003e12241fd83b5016210441108e57012e021c087881d0f423afc0489591159a0bcc88d409187c24d8a043c08701220a0a04bc10f015e0eac04b8147028a171c1c181531149025e05787a1103a05c2018c03100f21044022c03100f2063c022821d0d2e007c05896672db201cc036807901ea316c2448481021604444428ef128c61a7404b82790451011601880792db2063c018807300da01e40e380f5003e19d4208819b298a1824095898b02b61a740eb8045093a0e7c619843906e6163c4c38a650bda16640e1834905623274a8b419b831e00c403c80b1038e03d420894512ccd063e34b819b031e35cc2368bf6833700c403c8d730335063e01880f500e6007c567803100f21044058806d018605cc4b84031838e00c407a812b073e020a018c6971ae6063c01888cb045603d400f81b10022262a0d8ca3700f62fdc02085eb0b9d063e01896d90822232c11581c700be31347ac8bf72eee1214734813f069e36540d84031831e2b8401881c701ea) (q (ReplayFast.packedGroup 6 0xfa4a6240f981fa03e415682c315ba03f407c82ad058601340898c468233227c457862327d5044e07e833901f20b0c41881ff009a03f4089834503fa078c2a0831d0d6a084a089c1130232084a089c33903d6078a07cc0fd009a044c07c8a590672066c52d877914922f2c0de87ff10021ff43f3889910d2221c2b98a53040206b452286d516160854109956f0232078a0d6c04d14b20ce452d8a49037a1de45e587ff1132200443487fd110e15cc5298201035a15f40f14201809a296452d8345035a078ca798a550d8a2d320cdc0fd009a296419c8083073a29243c28bcb0ffe22640cd81ad2d3a078a0f5c1fd0185066e52c833914921e145e587ff0fce0e745238a450daa0b4418381eb042503e607e80830556066c07c839d14f903e602682cd01fa0aac53d811306e60e9c07c8a66833703f4155804d14f603f41558113033603f419c84f903fa07feb9d831e83fb153c18f41ad8bde0c7a0cdc0fd02260b3419c831f1bbe5cec00e855503523db40cd8a75094656020cdd5852925044e07e8a010556126207ec113009a03dc1b98083025e00d41cd89db1d3e0c7c386819b143606bc0e288cf06ce1244b1380d7169a163c07e8a248337044c097803513b6020c1cd8e9f0e1a013407b831f06e6070c4948b4d033606bc46784910562589c06b858f01fa2d420cdc04d01ee0dcc01a89db01060e6c74f870d063e24a45a681c318de358c10e969d064e003c06b834f08d20582097caad15620ac44fe411382260b3418f8697009a03dc0cd854f01ae15f45b3849f283204ba0d4c4c90d2d066e02680c3035e04be50d8b47016e013407b878305fd044e026811313b6022408989db009a03dc3bc8345064e0c7c12885af1bbe058400e80d72eca1ba4a49812f105e0f0a097ca1b16fa2ddc25895808227013416680f706e6020c1ce8e9f01f304bc18f942501f22d3206bc9351445013606582cd009a035c065800703520392077d77307020e2c2f482c714cd013606b804d010603bc08984771bf9044e38186b7051e1af40338285138e117c11a82370e2e3c42077cc8f0099035e02680cb009304a4024408581ae04b2026d3dd01060134a2382372a1a08bc132875b01de021412540ef846e07f40ff942d04ae08246b2819a810b0134a869447010608dc340822f0466032c10082b909e213541898112809b4f74b3780cb01060134269831301de06b40628609010a56ac65184490a46255c3ea829b045e066a077c0cb009a134c18993dd2cde020c14f9477268608d411b822f00ea0ae413282230eb6048c0778113874e56acad2815881df032c117861103fe044c1d38267273a08242e4826d00550136003966f0196020c07780c1009a18240e382b9053e51dc6f5878d07f9066e4a98dfc824b049453982c51531049616182c719ad035e06b89fc81971e4434a86750ce25f143018209019600fc07a8d07024a355a065c19b2b52020c204828705061e4434a86750ce25f146ab81210252158c6aa80cb06be266a0cdd5ab0f221a5404197c5002619c43018209033612a41068409299a2d3455880f1000e010c03a804b0039066e0cd86032f8a080a154ca5b006a2802106c6972f8a127c15887910d2a561418f820d149e5814154832713a90aa61c4838b155a00d45ac420f8042082c10742a5801e0a02151c0f5132223b406d964284f311ec85242479ffe09e4123807f08d60bb40f442799f3e3d841768f7a83ab11dc250416f8382282a0b3c0af001e1282029c2e92065003e02982792db2323c0b3800f0192266a007cc8f04f21024151849f00a60074058803506e60c9c0078df717a6081cb1a8bf517be5c1a007cc8f04f2102415180532db256140bd80a7014a05046d28485091207541a49591001d014e03c82a304f21324215840b08121a140588c8f006a059c0bd80f502de05349e6808304fa02941a2896b085a0a840658b5501a24f1418786c900a6140488d8acd07920edc176821b0346472a151c69704f3323c0bd80f502de0a9404182cd04fa029c052944705460aa4160804904f10aa6166944709a10a9e7ec8b2707d50a8e15282cd010609f4a238c8f09a205bc0b3834512d602940538141006a05ec07a82a30d910a961a182a484f30c140778ac91dae09e444842a5991e04141cd827d006a0a942689447057e047c97c8793067a298a152c105191e00d436480a5014e0e6c13e816702f603d419e81411b4a0a8c15f811f25f21e4c53142a3953e511c300848b0c3e0f02029c08b087e2a7c9d1401f803e014a150c01f1f15056e00f815a83db007c0f641e5803e079214ec01f09c10a6600f83b4836f007c0db40b5803e02d200ac01f00290a5600f83f4851f007c24a427f803e3bc213cc01f089d09be00f8e5484c7007c4c94257803e22ca129c01f0879093600f8fc0847b007c807422f803e121a116c01f1d3108ae00f88d08447007c1314221803e292a106c01f13ad006600f80188413007c1fc4205803e243a0fdc01f1215079e00f890283af007c47c41d5803e53820cec01f11d5061e00f88e082cb007c46b415f803e061a0a3c01f1119050600f888482575d546224101939213f418040cdaabe162a029c7910805013e0ed8096809741ec652840f083a41fa020c01f0bfa1814203871e804b007c36c8ce90e3d0086029847709b6) (ReplayFast.packedGroup 6 0x1afc026978f068654cc0fb809c821b01d408640c181820e12089c6bd053902262808088820b19e432b409d80f20272081c0f50b3d03fe07a81aa81fb1a5c166408f811e0c42077c04d0c1903ae3788004819700f414a40c780461c72060c12706e102362fb81d280fb12ec0e6404580fa0114205812118ba069c32180f502f2003c075407d881601740228087006a048462e84d5081a01f4496823080fb102c064848f2c964be42ac8e23258901160438035081601f41098f5912ea127c022408786860132022c34500fa01741938045003a0b343068583054e084c320855915ce0c3c37e8b9b113e03bc43480972e0e3824007816080fb0174193812d1f0601341a280f7122a01f41878035008a00741668f13036615645cd80ef210a3ac444f88692ae101f600c80f700ba3e0c09684d5059a007414b863b1c850176b6c805d00fa05ac4cd8021010e37fc046817b006a03040648a9f299901f603e80c18686032a03ec07d01825b64090803d18b61a5a060c07d00ba03d40e394d92aa650cc6cf813f02760a641a2862f2c7a14f43a1407dadb219d407a807d018253646a1832b1b62126a060c07d1c42017203ec0f500fa0d1400e822711a6012c17a89be80fb5b6433a80f500fa53646a1832b093a19740c78a9e80fb0cf402e81c71c09017603e80eb01ea0304063818500ba029c09c8db50009031e07a807d030a10241a280c180fa02a607a814e80fb03d4007817901ea071c03e800f02fe02a406087912f8a0084141949b0d29030603e800f03be02a407a8345143a0084060875b050603fc06382d501f903fe0ef80ff2be6229207fca1d1eb20f642fb8d9c81fb28747098f59018d030607a8345015201f4a1b969d143a0e840ef80c11c263d6406386e302e1031eb1e85568183138c03ec07d015303d40e3813d0302003c0bf4019810e0064041804500f2049c0368073024202a42658bc929b902a600e8697088e531452685e70152040c236838c810f00640228447298a0eac03e813d038e03d41b9800f02fe163c0588019064e020c1a18045088e531434b849f184201e40438df717a65c1c103408780f208944de4045820a00660418087003202ec04e81f7174a111c07e80350f1a23ec3b1804506e60df4138824104b9011600c8447010602ec04e808703ee03f40fa83ef2b2e02c408a801d096a011426a840d01824cdc06340fd8032111cacb80b1022a02ec58a80fd149a011207ec019162a111cacb80b1022a02ec11f8395008b13541594019808a021c04180b1022a006401a85b5193601e407f80b1048a17ec041801d013a12d42ac83ad09be07cc49c8bd4809f18ec0ca4019803217ec0438447010603fc07e804f01ea038c72e858c809f0f7405885b5149a326c027813481fb020c07cc559032900660438083016203e405d809d12e207d40888019075503e605881152cba02ec26a4087a71601160418079003a111cacb8087008a53141d58a4d0205035e03c8020816f0ebc253816f0ac102760108228800b013400282cd068a03e4041810f013a084c05b801d0352017c272812703aa063413140b78426102c07e409d809a00141668345021e561407c808301ae027407e8324813b020c02680f9059a050c06b801d013a12a405b811712760a1c04c8112828702cca62828708ea1884a9f40d7813a0b3425480b70562001408b8697093e561419381a916ee0c7c001866f0f06070c72d83e3299e15ac06b4117813a013407b826b1fd1044e42f831e800b055c04e8113055a0ad40968697093e561415880f90106013407b81a916ee0c7c00181c30f06178c430882b28762df40028143022e1a5c24f80b703220a1a08bc92d1276045a0a1d5850166531414386732796188465486ca800b027408982ad056a04b407c8083000a02cc6b54005809a027408982ad01ee0ac407c82b5025a2d6c36a8697093e06a45bb8003063e070c3c185e310c220aca1d8b7d2dce10c433789db000a3a7c0a1982082af0b3407c808309ca00c40108bbd050d044e026811314f6044c50d82af02ae1c9c07c833902ee2c7c0188a1082ef13d41094157822603e40418a1b055e29f4059878f050e253c0d84113813a0aac25482cc813b0b3434b811314aa127c04e8a490cd2514c1544113813a084c04e82c3059a044c0d48c3b01720c7c026826b0f061a5c24f80f901060bfc56e8035106216ac4c78099050a018c272805f067504be2168242822703e404180fd89ca2bfa04ecb53142a0b3404e84c301f9027604e89db168e28545a981c3009a03dc197811a813b2d1c5a98a15009a03dc01a812f013a007426183ac813b00d40978083059a03e40598285050e1e3c5a3804d01ee2d4c3c18a15038606a40bb978f1696163c25886210bc6218c04e87b50e1e2d1411d822b02ae2d3a07ec4b1003a06a45a540f9809a020c07e80f9006a0e6c08982ab055a20c45338a7b0f262974b4e80fd022613e407e81130556020c07c804d055a29ec369803510620e6c533879314ba0ce43868373043a07f400783c702c3163c0ef8fe48227020c07c839b006a03f41b9804d063e0c8408982c304d6070c4188c31067227643c98a4f18525a7410e81e3001e05841a795248227020c07c80fd07360c7c01a804d1492296c5238a59119e1e4c0f1969d148903e616680fd01f2)))) (q (q (ReplayFast.packedGroup 6 0x9f436186bb0e7a1ce4059822d000a019c45d93430e2a362c0cf80c5016a28da059c6a111760012047c0850501023601e8085006a2ef2042c0d705c101ae01284d080c7018c012860e80c70094042405d9cfa084a025c04b137e0bb42468c0b23ad00c645181d100225512012c06b08ee03541278697006201ac04781212b0a1614215842d0816049c03180250d0a0a0c5aa85630542034481387a504862124002804d0436023407b81a3029a50741e4805c811b0094a528dfc80d71a5c0318025011e00c4216958517ee02343d2821f00d502ae00893dd0b9203342e3406381564d34059806281ab023c04140b3811e56aa055c1a9006300c4b6c86750042023c0128019000a53146fe40918c660022031c0250506006202ec94d004b023c01e8025119602ac012803180ba00c2012c0250062023c46486092baa51240024025835200f40478327133e1a5c24f800f26fe53740a0806f0206043413194370eee5284012821300c656ac05f4025816602640478685182e00945ca827716fe3c5c5dd40298052518a047c08f01aa00c2047c19508160354047840901210356113807901aa023a048c091015d035602e8166805300a4841408f80f2023c06a82251f19035604797c501220062047c01900f25c34acb8091011e01e4036970d01ae0a1c14194c500ba0484094812712820f8414c93290029023e03c970d01ae0a0c1439597298a5e3c34b809100ba04840948941074e0a641af899b011e3d0c45240cd83f6033205fc2a529b90236121825f025e11340b6405580aa00c400481c92ff62b4a02ac009079e015426a826f014a020a02ac1c92ff60c8a004c08d019e015405f920f21be086c908868b00aa1a5c096822900be015c2328fa7040a015c0a2921121be11947d385490d16002422d8dff1abe38fcaf98be7188213dc1984055a1be02c4907821b24221a2c06a801d1bda01840038229005a38e45fb800900aa02940b940d58c4e483c205842b2406030c3148e0b034621dc43f82d70f2a1f24b35800107e614c42998e352411033e42c8020811b1704021808d1ae6033c07280d50086279c23140e5954e11842258e2124450356bfd808b01fd033e067921f08b2005c71084552459033e917861321ca0164061804313ce48b499a82d7006e144406780e701ca1f0c3cb922f032e0354324922910de4852073d64128b6093c493801681cb0b5c30f90e50dda18c417a83d702a5033e0a68657056d02366b980cf2462039403787f30186010c4f3924101ce176c10b8e7d011a187c90e80c3246227040e581b7246e14cc62b40e780064902072c0431eb2085c0c540cf80f248c492180c3083e007205cc2890009029e3689556814707a42e5850f1a92428204dc3f702222832012c17b0b1e03d413f80a70216058c131401fb00a0a02008c011010e59ba008c6bf2b6e1e3401289c70e2e049c381801f0022028c2c987130135028e38b801f00221afc3c681e70372026e09b80ce804b013439486bd0d7e4f7403c80a307b2039200fc6b70d7a007c012804180f20132012c04101361cdc39f86bd0f1a190c26781d70b8a271c02680b90c12009205cc06d129613c41c640a38f1a2474ad98ce902250106026807901361cdc39f86bd0d7e00d43c680b90b8a271c36e8e1b00824e44051801c808339e436e800b0c12050c03680412602168205cc6b70d7a067404d87370e7e1e3470d83e72602100455a801c81371adc35e809b03de019c0ce87690d7e134407e83431ab9026e35e87370f1a171436e89c70fa61cfc008803501360e1c1ba838902762bb4571832901cd026e39b878d0b8a1b6c4e387d30e7e1adc35e809b1e3602e40a1814881731afc39b89c7006a00443c687d30d7a1cfc04d813b0b8a1b6c35b8f1b0dba2be470d93f7028602e4073c0c30a8e2bba05cc2ef05c6435c867850521a9026e35e87370f1a171473c87d30e7e1adc01a837d199209044dc40118d7a1afc01a878d022e04f4008873f017204d457b8c99072604ec04d40b980221cfc35e81170f1a04f42e286bf0dba271c3e980970172386c8f989b5028638bc86e40b99c3602e2051c40b014502e656b807900da1854051cde711a5004635e81170f1a04f42e286bf0dba1b6c3e986b7006a1d041b9808100222b5c0518079028601b430a8de707b206fa051c0ed27ee4e440a380a301ce0ca446f40a3816e028c5388ccf027202e43da8863097a177a051c32914c2322c6448ae50592028c0dd8330817302dc5388af718ee332c6678ccd02720ec4084854d02621ecc3da8cb702d2218c05c93c1198a324419840118d7a045c09e89c70f1a171436d80350d7e1b743a0808100221adc9fb9391028e39e4327813f247e46f492092350c26030c091803f02861efc874814f138248320a7c6a3078a073c20e8b3908a2201c90c87bd12da3b620a3c03f03d904fe01a86bf0a95004601a86bf022e1e3409e89c70b8a1d0404086bd05ae04fc0a1801105da152c8de40118dba1b6c8748147002201d40218a8d1bda26ba0a3c04d00f226bc1ef8e311bd9050e06b9396827f00d435f81170f1a04f44e385c50dba114c35b905f0b125fec0e58b48826b04d409d8386827b1afc35b86bd00ce07bca99413b8fa6171412e823b1cf104e66678ccd2a262bda09ac37507122baa08bc6bd028e) (q (ReplayFast.packedGroup 6 0x6c3868a0300f9008600d870d004203dc524808306f601f2010c091000a12f40e3834300f203d401080cf01a2265200dca4701ce0b2461840138026006c11c897a812716fc054409180ce013c62482c90199019e52c80f714920cdc033892b1401019e027803514b5013e0278067010707145244067809e296407b893d10da200c05e8a48809f013c08b405b81622f1a027c04f0e4e001408884bd00b63b4c0ca404f800a020c4328899009e019a041c4c70386046a033c00501f20b24263877d1c12219c44587270dee1d440958d3680bb131c85d405586b6015202dc0cd0716044202ad7c32a35014645285e5088e5f42012c04d004a051402d402581de02443c380250126016c02a8a710aaa019c1c788651132014402e8a5c80cf169c2d48a7d006a281202ec091004a29c402d863d00ba3fbc539405d867234aa02ac05b058e0242012c0ef00b6051401280550126016c1e7842d00b1015601280550122016c31e805d01060014163806701365aac539405d80d6020c03386e080ab0154048809500ba19940d9405d813e0094048805b0c7a0b1c975854f00ba29ca04ac09100b618f457d80950b8e339433292ec80ab016c0418055028a025605b809100b618f467a818910d2051c0318339072e0462048c10901fe042c049809501aa153c70488651132009404883270bdd0246048805a812b009402d805d80de001c02e4093812604e407f4093827212fc53b402580b605140498025098e0522012c0930386016c0778339027e366400e80252c0e029c4b2409394f629b453b8559027e016c19c809314ea025458c8a04812b29ec19c809514d9024e02d833914da024c04ac0450285024e02d8339021629dc26080b7140a3664b4c88c314e61b44a49802a81230ce400f405b96fe000c0488ab1006a2e1402d8b7d0e1604b450d84c7038619944fd405b825a286c02d8373012a0ad45a38e811d390246048805b029a096a048c05b06e60254050803880b70254049812d1436070c01c80a116d2016c04a809300720244050c095143604b411982b5168d02560588b32812704b4049839b073a2ac42ce8b8481272da40968a1b0386024402dc03500b62e12048cb69025a286c3c3867d1561023e179800a811b0cb4425408b80f204b2030c37b00b71c3403e4055869e0d34052800f0195014636a83330c7a1bfa023d09d20ee115c84b4039811e0a12019c03f0d020324a8680d912b2239200fc0390012007c20580b10266084c01982d705ea21641e78b2b0416020c003821b085e236c02a8d830102569418b8211074d00e6023820b0012007c16b80390066102c42c90ed0c320f4c404879708ba4394875842b0d162572023c00910b20f3c02390e500aa13b2023c009093e0f3c4f4401f82460474037803f003e08f44228009079e02d45fb401f801223240238041079e1b2400f8bf6808f3a9c004403381220024061850501be48dc23588c91f5900c603c8004801b021489188c9224e405c00686f521ca00c40078167006610bc71081028067448c4649127202e003437a90e5006200cc205842900ae46b428983d310121e5c0039661041608941df90ae806300c4ac88056806300741e7827a801b03b40188057235a00f428989771b02201c40588090f2a21443cb8047221a10bc31493e70416083c03d8a1d0252014402d875f27c2157c1f891210a6211cc35589cf09fe024c079800d2b85011e030803100ae144c4bb8cff04f25fec38d8204806338848948031224a115488b4031a24600cc1e780590c3e388404593592882102c2148521221a041489089370c521924299847309d221da011c08b2b5a5fec33094dd02f6023a010c3411ab6043c36f8ba5036a008402f803f086609d200fc73b0e7e007c9cf97fb003e16e400894e90e761cfc9cf80470e6e008c22080312c9a111c22f88a302be187c04a808d026a044c09d83f704b21a4c9f68feb073212e2046c6d10b1e09cc00b81150e0e02840468ec30f0221942aa88990df60c9c97f8ca31b250256124840d0276005c05d87cc8063004439f873b0e6e011c00f85b9273e008c14381250061008e0118439012a375c49f963d00ca098414280170b6a3f7c057872c824b131407540afa80e11ac02b401fabe61cfc008812529d216fc057801f050902be008812529d216fc293852b008e1cfc05780b10b6a04ec00b805708d63f7a092c1250d86125a092c0470e6e1cec24b86bb045a2474129401f8116007a012c025024901260128048825700940954163804a12ca0b0c025066104b6012812c82af00940ed414f804a069208ac0250229052601293c2828f00942c14145804a0a9a0a1c02515a904fe012863e827b00947e5413b804a28fa09cc0251f6d047e012811e826b0094711402b804a00aa077c02501dd04c60129532825f0094b254117804a4be2089c0251a9d04460128c44821b0094632410b804a29e2084c02519cd03fe0128ce081fb009463840f7804a295a073c025186d03960128c6c81af009456f40d5804a335a068c02509a903360128c72818b00946344047804a135405d8047006a0ee2023c035008e03140664047808e56fa066c73f050a5932062c0c50e7657cc2dc8030803f007c14240c5804a120c26840b3850e0062046c0250b6a045451f89431d85019e046800f011a) (ReplayFast.packedGroup 6 0x4b41128017214614240134017ac42006c30b8031002e4dbc23287c3033241e200bc6172c4202c400d81d9002e3d347af8f57077e57c443b802f0f2a055416940319eca424412a908080530bb40148fa100fe47c2014c2ed006e02c400d86172cd61f0c3cb80290d1604b40d183bf044a44fa014d1e52bbe477200ad001000500460248068800b000c1e7800905e6006c800842d2c42022a001c003024e000c008840b0162006c0ec8015110614044648079024600640be804d000a036c4f794e90066014200ac0031192004400a801f05ca1462001c029001e00440ec8029081600545aa80b10036110c0ee87c30f2e00c44418501006a04b402680032e42422201ac079002100c60ec8b550036278479d868b025a0efc1128d888053005400881d9003e040402782e505e611ac56584671e9e37e481f40158022005406e802903b2372405d4029823a048c42282a0802b004420580b10036076400a88830a0200c4007808100521b22018c011081602c400d801508de1f0c3cb88830a02076400f82f301021b24376804d00e200c401a864b2136387c1a380e9040900d6179840b0162006c44185011a4e528c215845704d2425c3458e1e8063140472780a30cc61c04408864b0d16034a00ac015001e004400f82f320ee006c83a868b0115005600880b100360764221801516aa07743e087c30fa21e543e5879700520f5c03c812d157200c420590390d1e146c345842b22c64a345e188f32332257c954403188164adc9589165077e1a3c215928f11e60ea42b292aa80530d0438287032b4a1acc6c1813c802b004420580b10036007c17990771eaa186c5b587c30f2e41d402c95bc8023004400780310022049c014801d00ba0054003846b0c55005600881210252076400c82831282049c014801d00620174043806d0532119c123873f2e42147400a40318022007400c8029024e07640258007044a3624018827d094a004c145902d05da461a018c01103b2049c00e80290032016c14140298022076400c800f1b063724ad2833d14390046018801113de2324029401183b200c408e8123003200d407a803f00520134a16806d02ca4f7400883a70f520a8c119976e809f35a4004403180520764027402d824600b401a8018805b037401f828d0246061c6f9805f00a900a60ec808100c200f400c801d04fa00b4364892d00620014075976f013a0c64068840d2fba5fac014402d80c2006413e801d03b2019c1e8802d01a21032016c04d013a01b401e84a5005a5f7409893dd2cde056c36083630499019e09a80d100ad01860ec86ad0aea020410883e080bb076445a841d2d41016e0ec804b07da14644f0845908ca0bb483595c100ad00860ec802080b341d437a907080a7034431c404f826a0344318404385de023a01ac5d7082500c6a2384a50a15006e00d80310432007a018c20b0426017c00d8025006201ec01f833505ae0bd407780ad028a007424f8ed28037084c01a820b0036076402f83152e3e1574143800504660a4421380450182007201ac20b003607642e740318fda082c002821303b2006c0218031085a0f3c02c820b0fe6551c01a806f050608d4149829104660504131804f003e0c54213404f84160cd401240358162124a018c043003607640a9821300be10541058025050e0e1a010c02105ea3962010c0530015006e10982190036007c105812100de267c01e81d9000a072405f829104c5006e10580fa802700c402e801306e62924088805b0f0e008404883a1073a2b7433e801a804300c401080111891008602e8031149204443c3805b00260dcc39380210736279456e4013806a017400980311492044426381c301321c9c010804f047e2b742d78397111e515443381932da900d602e8013006200140718add006204441cb859c802700c4009805d189204443c38a49003600d40838adc802701740188005149204446248011022e018452785552f62219443188990f6a0234614833d0186004c04c8085006a2b742d480f102ba0bbcb48401380ba00440028031022e0184527855500b6292408897b110ca22640468c290026054419e8039050e08ec0f080c703ca0882030c03100b6017400881170222292426381c3000a019c61485ed0daa01cc61c806102c501ce31d960680cf00e411d81510459018638c8745282231ec11d822c80bb310c018c12f00ba00c41648066806301f40188035047e0082018c07d002200c40308a5b0b5e2802018c07d01060254008805d006213040e280052fca21b4401809300c2296c5008a5307860c9c45c8a450dbe50b41ea8e1d01360d640678073050656fc055945e8137583c11c8298812b017405893768127004402e807d006213041648a5b2b022802041c07d00220082018c031003901f652a80618592017602e80cd0022053c02e80cd01ca1e2c07b806106e60e741d0801b0cfa035a030c05d019a0184527800500fa024c06b407d81fa039407b84bd00ba0334072878b066e2f2c40088690712018452780f70382178c72896650b1e03142a794c710fa0432030c05d019a039403080d72e8a004407e406180ba00d4066405d8e4e01843bf872701ee0174072839101ad018604880e480bb08fc0728021823e006c010805d01ee035c25e947c80bb129c00d807d00c2017456e407d894e))) (q (ReplayFast.packedGroup 4 0x40fa005c00303b200040078d31081605646d78005007a02c400d80210022220c22b800b0a02143c1748bbd207e0d5481d85072b59003e0018001000a003cac88020801f000c0ec8001003a36bc20e8d308003000406f803f051a14acb2d957d01ba000c00281830bae03d40918039029637ca000c0010006003c0a982f5085a588400d808a801f4004000c0030162006c007840b000a000404b82f520ea426c00a888308ce387c12f8023213d00060018043001e007c20580b10036004400a868b000200ec23788830f861e5c32581f90dda0222000c00f0816000c021801f002200540ab81d900361a2c096807701d20384112800516aa02c4838902520de0efc43b887f0f2a1f2c3e488f303ba41a4000842b03e2015c17e844b2b4a41ac7fd830b0a5e04dc0b04015801e001401e80030086007c20580b10036076483b804711064e1c28083410ade2ef2008c1d916aa000c058801b006e0bd4b2087c70f8620343cb80110d1604b41df822522ae454c2898d808023068493e400f83b20014007801d008a059a007c00300860b5c17a801d136a025a004c8c9000b000c0ec80b28007006c0ec8003079e00140078015085a05d4093800905ca4c0c045400f823a049c0164005800a003c0ec8003000a004400d8015081610b421480292c42) (q (ReplayFast.packedGroup 3 0x342000c001000a003c20d800c800b106401040038082000c03c80048007033c03c801f0016002403780750242098c05c801b000e005c0968003042600541414009803e002c03780750242098c05c800900d5002e03c8c8f050e0dcc14180b7068a0094077806301725c0c00880130ffe1f8439e87390016008c078822d00550006000827a802737f400940239c1e004a010c00113bd006e0009660802f551c00940158522004a008c2370025003e0009130801b0004882400b80020bea004c0c9002500160d780248007000403580650019000600480050002000c0ec800f0016054c2168e2105ea0ba4396904308c2) (ReplayFast.packedGroup 0 0x19019e000c8008003000a000400e40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38740 : (runProg 6 (evenMask 217) (s38740,get4 s38740 0) p38740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h38 h68 h72 h76 h88 h90 h96 h102 h108 h112 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7028 u108 108) u116 116),(R u1 Z3 1)⟩,⟨Z964,(R Z4753 u72 72),(R Z7641 u118 118),Z964⟩,⟨Z1812,Z5379,Z1812,Z1812⟩,⟨(R u113 Z2532 113),Z6212,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7143 u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4862 u72 72),(R Z7728 u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2004,Z5610,Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z6468,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4144,Z7249,(R Z510 u90 90)⟩,⟨Z1355,(R Z5147 u96 96),Z1355,Z1355⟩,⟨Z2136,(R Z5775 u112 112),Z2136,Z2136⟩,⟨(R Z3097 u58 58),(R Z6623 u118 118),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z720,(R Z4514 u96 96),(R Z7392 u116 116),Z720⟩,⟨(R u26 Z1507 26),(R Z5265 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2339,Z6071,Z2339,Z2339⟩,⟨(R u63 Z3269 63),Z6920,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7056,(R u65 Z27 65)⟩,⟨Z998,(R Z4777 u72 72),(R Z7662 u108 108),Z998⟩,⟨(R Z1842 u4 4),(R Z5414 u112 112),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6262,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u38 Z267 38),Z3864,(R Z7168 u118 118),(R u38 Z267 38)⟩,⟨Z1181,(R (R Z4898 u72 72) u112 112),Z7750,Z1181⟩,⟨(R u38 Z2031 38),(R Z5660 u96 96),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2926 49),Z6520,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4242,Z7272,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1390,(R Z5187 u112 112),Z1390,Z1390⟩,⟨(R u122 Z2170 122),(R Z5824 u112 112),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3165 127),Z6659,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4548 u96 96),Z7461,(R u79 Z745 79)⟩,⟨Z1546,Z5296,Z1546,Z1546⟩,⟨(R u38 Z2357 38),Z6103,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3378,(R Z6968 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,(R Z7104 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1064,(R Z4797 u72 72),(R Z7683 u118 118),Z1064⟩,⟨(R Z1920 u102 102),(R Z5459 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2667,(R Z6332 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z340 79),(R Z3984 u72 72),Z7193,(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),Z5072,(R Z7780 u118 118),(R u24 Z1198 24)⟩,⟨Z2047,(R Z5715 u96 96),Z2047,Z2047⟩,⟨(R u122 Z3005 122),Z6555,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4304,Z7325,(R u79 Z656 79)⟩,⟨(R u76 Z1430 76),Z5206,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2238 u108 108),(R Z5857 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3227 u118 118),(R Z6695 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4636 u112 112),(R Z7576 u118 118),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6140,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3488,(R Z6987 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3758,(R Z7123 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1085,(R Z4831 u72 72),Z7706,Z1085⟩,⟨(R u38 Z1938 38),Z5493,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2745 113),(R Z6430 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4028 u72 72),Z7229,(R u65 Z446 65)⟩,⟨Z1287,Z5101,(R Z7828 u118 118),Z1287⟩,⟨Z2107,(R (R Z5747 u96 96) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z702,Z4432,Z7358,Z702⟩,⟨Z1482,Z5241,Z1482,Z1482⟩,⟨(R Z2267 u12 12),Z6031,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3252 127),Z6897,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z903,Z4684,Z7614,Z903⟩,⟨(R Z1763 u102 102),Z5361,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2477,Z6174,Z2477,Z2477⟩,⟨Z3566,(R Z7006 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R Z7034 u116 116) u118 118),(R u1 Z7 1)⟩,⟨Z969,(R Z4761 u72 72),Z7646,Z969⟩,⟨Z1817,Z5394,Z1817,Z1817⟩,⟨(R u113 Z2536 113),Z6220,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R Z7150 u118 118),(R u65 Z226 65)⟩,⟨Z1129,(R Z4866 u72 72),(R Z7736 u108 108),Z1129⟩,⟨Z2010,Z5633,Z2010,Z2010⟩,⟨Z2871,Z6480,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z531 15),Z4164,(R Z7254 u116 116),(R u15 Z531 15)⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨Z2141,(R Z5779 u112 112),Z2141,Z2141⟩,⟨Z3124,(R Z6634 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R Z4526 u96 96),Z7416,(R u15 Z726 15)⟩,⟨(R u26 Z1512 26),Z5271,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z6929 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7065 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4781 u72 72),Z7667,(R (R Z1018 u88 88) u116 116)⟩,⟨(R u68 Z1848 68),(R Z5432 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2597 49),(R Z6276 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3874,Z7178,(R Z294 u72 72)⟩,⟨(R u24 Z1186 24),(R Z4902 u72 72),(R Z7756 u116 116),(R u24 Z1186 24)⟩,⟨Z2035,(R Z5668 u112 112),Z2035,Z2035⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6535,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4252,(R Z7276 u118 118),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u26 Z1395 26),Z5191,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2180,(R Z5833 u112 112),Z2180,Z2180⟩,⟨Z3197,(R Z6668 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4564,(R Z7471 u116 116),(R u79 Z749 79)⟩,⟨(R Z1550 u96 96),Z5300,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2361,Z6108,Z2361,Z2361⟩,⟨Z3412,Z6974,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7110,(R u65 Z68 65)⟩,⟨Z1072,(R (R Z4802 u72 72) u96 96),Z7690,Z1072⟩,⟨(R u38 Z1926 38),(R Z5463 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2671,(R Z6344 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z346 79),(R Z3992 u72 72),(R Z7200 u118 118),(R u79 Z346 79)⟩,⟨(R u24 Z1202 24),(R Z5077 u96 96),(R Z7800 u116 116),(R u24 Z1202 24)⟩,⟨Z2062,(R Z5729 u96 96),Z2062,Z2062⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z6560 u116 116),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4328 u96 96),Z7336,(R u79 Z660 79)⟩,⟨Z1452,Z5212,Z1452,Z1452⟩,⟨Z2244,(R Z5864 u112 112),Z2244,Z2244⟩,⟨(R u63 Z3235 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4649,(R Z7585 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5317,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6150 u108 108),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3496,Z6992,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7128,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z4839 u72 72),(R Z7710 u118 118),(R u24 Z1089 24)⟩,⟨(R u38 Z1942 38),Z5500,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2775,Z6436,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4036 u72 72) u112 112),Z7234,(R u65 Z452 65)⟩,⟨(R u26 Z1293 26),Z5128,(R (R Z7844 u108 108) u118 118),(R u26 Z1293 26)⟩,⟨Z2112,(R Z5751 u96 96),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z6596 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z706,Z4452,(R Z7367 u116 116),Z706⟩,⟨Z1494,(R Z5247 u96 96),Z1494,Z1494⟩,⟨Z2304,Z6038,Z2304,Z2304⟩,⟨(R u127 Z3257 127),Z6902,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4696 u112 112),(R (R Z7624 u108 108) u116 116),(R Z915 u90 90)⟩,⟨Z1772,(R Z5366 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2511 49),Z6188,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3577,(R Z7011 u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7042,(R u65 Z19 65)⟩,⟨Z974,(R Z4767 u72 72),(R Z7650 u118 118),Z974⟩,⟨Z1821,Z5400,Z1821,Z1821⟩,⟨Z2541,Z6242,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3841,(R Z7156 u118 118),(R u65 Z237 65)⟩,⟨Z1167,(R Z4880 u72 72),Z7741,Z1167⟩,⟨Z2019,(R Z5648 u112 112),Z2019,Z2019⟩,⟨Z2880,Z6495,Z2880,Z2880⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4184,Z7261,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1371,Z5172,Z1371,Z1371⟩,⟨Z2149,(R Z5785 u112 112),Z2149,Z2149⟩,⟨(R u63 Z3140 63),Z6640,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4534 u96 96),Z7437,(R u15 Z731 15)⟩,⟨Z1516,Z5276,Z1516,Z1516⟩,⟨Z2349,Z6087,Z2349,Z2349⟩,⟨(R u127 Z3295 127),Z6937,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7080 u118 118),(R u1 Z40 1)⟩,⟨Z1048,(R Z4786 u72 72),(R Z7671 u118 118),Z1048⟩,⟨Z1871,(R Z5443 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R Z6286 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3879,Z7182,(R Z298 u102 102)⟩,⟨(R u24 Z1190 24),(R Z5062 u96 96),(R (R Z7761 u108 108) u118 118),(R u24 Z1190 24)⟩,⟨Z2039,(R Z5704 u112 112),Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6540,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4272 u96 96),(R (R Z7284 u108 108) u116 116),(R u15 Z622 15)⟩,⟨Z1401,Z5196,Z1401,Z1401⟩,⟨Z2189,Z5841,Z2189,Z2189⟩,⟨Z3201,(R (R Z6678 u108 108) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),(R Z4574 u112 112),(R (R Z7486 u116 116) u118 118),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5304,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2365 38),Z6126,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3420,Z6978,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7114,Z88⟩,⟨(R u24 Z1077 24),(R Z4807 u72 72),(R Z7694 u116 116),(R u24 Z1077 24)⟩,⟨(R u38 Z1930 38),(R Z5469 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2701 49),Z6410,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z406,(R (R Z4006 u72 72) u96 96),Z7218,Z406⟩,⟨(R u26 Z1236 26),Z5082,(R (R Z7810 u108 108) u118 118),(R u26 Z1236 26)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5735 u96 96),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4350,(R Z7341 u118 118),Z689⟩,⟨Z1468,Z5217,Z1468,Z1468⟩,⟨Z2250,(R Z5870 u112 112),Z2250,Z2250⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4660 u112 112),Z7591,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1723 38),Z5324,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6156,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3517,(R Z6996 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3767,(R Z7132 u108 108),(R u68 Z177 68)⟩,⟨Z1093,(R (R Z4852 u72 72) u96 96),(R Z7715 u116 116),Z1093⟩,⟨(R u38 Z1948 38),Z5506,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2834 127),(R Z6444 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4044 u72 72),Z7239,(R u26 Z478 26)⟩,⟨(R u26 Z1300 26),Z5135,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2122,Z5765,Z2122,Z2122⟩,⟨Z3081,(R Z6610 u108 108),Z3081,Z3081⟩⟩,⟨⟨Z712,(R Z4470 u96 96),Z7377,Z712⟩,⟨Z1499,Z5255,Z1499,Z1499⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z6908,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z941,(R Z4710 u112 112),(R (R Z7630 u116 116) u118 118),Z941⟩,⟨Z1788,(R Z5370 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6195,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,Z7016,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7047,(R u65 Z23 65)⟩,⟨(R u24 Z981 24),(R Z4772 u72 72),Z7656,(R u24 Z981 24)⟩,⟨Z1829,(R Z5408 u112 112),Z1829,Z1829⟩,⟨(R u49 Z2547 49),Z6252,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z247,Z3860,(R Z7163 u108 108),Z247⟩,⟨(R Z1176 u88 88),(R Z4891 u72 72),(R Z7745 u116 116),(R Z1176 u88 88)⟩,⟨Z2027,(R Z5656 u96 96),Z2027,Z2027⟩,⟨(R (R Z2909 u88 88) u118 118),Z6512,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4216,(R Z7267 u108 108),(R u79 Z556 79)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨(R Z2162 u58 58),Z5817,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3154 127),(R Z6647 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4540 u96 96) u112 112),(R Z7450 u116 116),(R u15 Z741 15)⟩,⟨Z1520,Z5290,Z1520,Z1520⟩,⟨(R u38 Z2353 38),(R Z6092 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3324,Z6959,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7100,(R u1 Z44 1)⟩,⟨Z1057,(R Z4792 u72 72),(R Z7678 u108 108),Z1057⟩,⟨Z1912,(R Z5454 u96 96),Z1912,Z1912⟩,⟨(R Z2645 u116 116),Z6310,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R Z7186 u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),Z5068,Z7769,(R u24 Z1194 24)⟩,⟨(R u38 Z2043 38),(R Z5711 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u122 Z2994 122),Z6548,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4298 u112 112),(R (R Z7290 u116 116) u118 118),(R u79 Z645 79)⟩,⟨(R u26 Z1409 26),Z5201,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2229,(R Z5849 u112 112),Z2229,Z2229⟩,⟨(R u122 Z3210 122),(R (R Z6683 u108 108) u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z758,Z4588,Z7571,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5308 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,Z6132,Z2380,Z2380⟩,⟨Z3458,Z6983,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3738,Z7119,(R Z113 u4 4)⟩,⟨Z1081,(R Z4811 u72 72),(R Z7700 u108 108),Z1081⟩,⟨(R u38 Z1934 38),Z5485,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4018 u72 72),(R Z7224 u116 116),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),Z5086,(R Z7821 u118 118),(R Z1282 u90 90)⟩,⟨Z2084,(R Z5741 u96 96),Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z6582 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,Z4364,Z7353,Z694⟩,⟨Z1478,Z5221,Z1478,Z1478⟩,⟨Z2259,Z5902,Z2259,Z2259⟩,⟨(R u127 Z3248 127),Z6893,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z864,Z4676,(R Z7595 u118 118),Z864⟩,⟨(R Z1759 u102 102),Z5349,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3538,Z7001,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3794,Z7138,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1107,(R (R Z4856 u72 72) u96 96),(R Z7723 u108 108),Z1107⟩,⟨Z1998,(R (R Z5604 u96 96) u112 112),Z1998,Z1998⟩,⟨(R u127 Z2846 127),Z6456,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z492,Z4124,Z7244,Z492⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5142 u96 96),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2131,Z5771,Z2131,Z2131⟩,⟨(R Z3093 u58 58),Z6616,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z716,Z4492,(R Z7381 u118 118),Z716⟩,⟨Z1503,(R Z5261 u96 96),Z1503,Z1503⟩,⟨Z2329,Z6063,Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z6912 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z951,Z4728,Z7637,Z951⟩,⟨Z1798,Z5375,Z1798,Z1798⟩,⟨(R u113 Z2528 113),Z6202,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3613,(R Z7020 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R Z7029 u108 108) u118 118),(R u1 Z4 1)⟩,⟨Z965,(R Z4756 u72 72),Z7643,Z965⟩,⟨Z1813,Z5380,Z1813,Z1813⟩,⟨(R u113 Z2533 113),(R Z6214 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7147 u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4863 u72 72),(R (R Z7730 u116 116) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2006,(R Z5613 u112 112),Z2006,Z2006⟩,⟨Z2855,Z6472,Z2855,Z2855⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z7250,Z512⟩,⟨Z1356,Z5150,Z1356,Z1356⟩,⟨Z2137,Z5776,Z2137,Z2137⟩,⟨(R u122 Z3101 122),(R Z6624 u118 118),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z721,(R Z4516 u96 96),(R Z7393 u118 118),Z721⟩,⟨Z1508,(R Z5266 u96 96),Z1508,Z1508⟩,⟨Z2340,Z6075,Z2340,Z2340⟩,⟨(R u63 Z3270 63),Z6922,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7057,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4778 u72 72),Z7663,(R u68 Z999 68)⟩,⟨(R Z1843 u4 4),Z5415,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2577 113),Z6264,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z268,Z3866,(R (R Z7170 u116 116) u118 118),Z268⟩,⟨(R u24 Z1183 24),(R (R Z4899 u72 72) u112 112),(R Z7751 u116 116),(R u24 Z1183 24)⟩,⟨(R u38 Z2032 38),(R Z5661 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2932 49),(R Z6522 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4244,(R Z7273 u108 108),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1392,(R Z5188 u112 112),Z1392,Z1392⟩,⟨Z2171,Z5825,Z2171,Z2171⟩,⟨(R u127 Z3166 127),Z6660,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4550 u96 96),(R Z7466 u118 118),(R u79 Z746 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5297,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2358,Z6104,Z2358,Z2358⟩,⟨Z3392,(R Z6969 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R Z7105 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1065,(R Z4798 u72 72),(R (R Z7685 u116 116) u118 118),Z1065⟩,⟨(R Z1922 u102 102),(R (R Z5460 u96 96) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2668,Z6336,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z341 79),(R Z3986 u72 72),Z7195,(R u79 Z341 79)⟩,⟨(R u24 Z1199 24),Z5073,(R (R Z7788 u108 108) u116 116),(R u24 Z1199 24)⟩,⟨Z2048,(R Z5716 u96 96),Z2048,Z2048⟩,⟨(R u122 Z3008 122),Z6556,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4318,Z7333,(R u79 Z657 79)⟩,⟨(R u76 Z1440 76),Z5207,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2240 u108 108),(R Z5858 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6696 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4638,Z7578,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5314,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6143,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3489,Z6988,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7124,(R u65 Z126 65)⟩,⟨Z1086,(R Z4835 u72 72),(R Z7707 u108 108),Z1086⟩,⟨(R u38 Z1939 38),(R Z5495 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2750 u118 118),(R Z6431 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u72 72),Z7230,(R u65 Z447 65)⟩,⟨(R u26 Z1289 26),Z5115,(R (R Z7830 u116 116) u118 118),(R u26 Z1289 26)⟩,⟨Z2108,(R (R Z5748 u96 96) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z6591 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z703,Z4440,(R Z7359 u116 116),Z703⟩,⟨Z1490,(R Z5243 u112 112),Z1490,Z1490⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z6898 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4688,(R Z7615 u116 116),(R Z911 u90 90)⟩,⟨Z1765,Z5362,Z1765,Z1765⟩,⟨Z2478,Z6182,Z2478,Z2478⟩,⟨Z3572,(R Z7007 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7037,(R u1 Z8 1)⟩,⟨Z970,(R (R Z4764 u72 72) u112 112),(R Z7647 u108 108),Z970⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R Z6222 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7153 u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R Z4867 u72 72),Z7737,(R u24 Z1130 24)⟩,⟨Z2013,(R Z5634 u112 112),Z2013,Z2013⟩,⟨(R u24 Z2872 24),(R Z6482 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4168,(R Z7255 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1366,Z5155,Z1366,Z1366⟩,⟨Z2143,Z5780,Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6635 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4528 u96 96),Z7424,(R u15 Z727 15)⟩,⟨(R u26 Z1513 26),(R Z5273 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2345,(R Z6082 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R Z6930 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7071,(R u65 Z32 65)⟩,⟨Z1023,(R Z4782 u72 72),(R Z7668 u108 108),Z1023⟩,⟨(R u68 Z1851 68),Z5436,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2598 49),Z6278,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3875,Z7179,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1187 24),Z5057,(R Z7757 u118 118),(R u24 Z1187 24)⟩,⟨Z2036,Z5669,Z2036,Z2036⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6536,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4254,Z7279,(R (R u76 Z614 76) u108 108)⟩,⟨(R u26 Z1396 26),Z5192,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u122 Z2181 122),Z5835,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3198 u58 58),(R Z6674 u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z750 79),Z4565,(R Z7472 u118 118),(R u79 Z750 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5301,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2362 38),Z6118,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3413,Z6975,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,Z7111,(R u65 Z69 65)⟩,⟨Z1074,(R Z4803 u72 72),Z7691,Z1074⟩,⟨(R u38 Z1927 38),Z5466,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2672,Z6404,Z2672,Z2672⟩⟩,⟨⟨(R Z349 u72 72),(R Z3998 u72 72),Z7215,(R Z349 u72 72)⟩,⟨(R u24 Z1204 24),Z5078,(R Z7801 u118 118),(R u24 Z1204 24)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5732 u96 96),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6562 u118 118),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨Z669,Z4332,(R Z7338 u108 108),Z669⟩,⟨Z1464,Z5214,Z1464,Z1464⟩,⟨Z2245,(R Z5865 u112 112),Z2245,Z2245⟩,⟨(R u63 Z3237 63),Z6884,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4652,Z7588,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5320,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,(R Z6151 u108 108),Z2401,Z2401⟩,⟨Z3498,Z6993,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7129,(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R Z4846 u72 72),Z7712,(R u24 Z1090 24)⟩,⟨(R u38 Z1943 38),Z5502,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R Z6438 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z455,(R Z4038 u72 72),(R Z7235 u116 116),Z455⟩,⟨(R u26 Z1294 26),Z5131,(R (R (R Z7846 u108 108) u116 116) u118 118),(R u26 Z1294 26)⟩,⟨Z2113,(R Z5752 u96 96),Z2113,Z2113⟩,⟨Z3068,Z6603,Z3068,Z3068⟩⟩,⟨⟨Z707,(R Z4456 u112 112),Z7370,Z707⟩,⟨Z1495,Z5248,Z1495,Z1495⟩,⟨Z2315,Z6040,Z2315,Z2315⟩,⟨(R u127 Z3258 127),Z6905,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,Z4698,(R (R Z7625 u108 108) u118 118),Z917⟩,⟨Z1783,(R Z5367 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2514 49),Z6190,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z7012,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7043,(R u65 Z20 65)⟩,⟨(R u24 Z975 24),(R Z4768 u72 72),Z7652,(R u24 Z975 24)⟩,⟨Z1823,(R Z5404 u112 112),Z1823,Z1823⟩,⟨(R u49 Z2542 49),Z6244,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7159,(R u65 Z238 65)⟩,⟨Z1168,(R Z4881 u72 72),Z7742,Z1168⟩,⟨Z2022,Z5650,Z2022,Z2022⟩,⟨(R (R Z2906 u116 116) u118 118),Z6496,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R Z7262 u116 116),(R u79 Z550 79)⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u127 Z3151 127),(R Z6642 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4536 u96 96),(R Z7442 u118 118),(R u15 Z732 15)⟩,⟨(R u26 Z1517 26),Z5286,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u38 Z2350 38),Z6088,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,Z7097,(R u1 Z41 1)⟩,⟨Z1051,(R (R Z4788 u72 72) u96 96),(R Z7673 u108 108),Z1051⟩,⟨(R u38 Z1873 38),Z5449,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2634 113),(R Z6288 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3880,(R Z7183 u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1191 24),Z5063,(R Z7763 u116 116),(R u24 Z1191 24)⟩,⟨Z2040,Z5706,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6543,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4274,(R (R Z7285 u108 108) u118 118),(R u15 Z630 15)⟩,⟨Z1403,(R Z5197 u96 96),Z1403,Z1403⟩,⟨Z2191,(R Z5843 u112 112),Z2191,Z2191⟩,⟨(R Z3202 u58 58),(R (R Z6679 u108 108) u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4576 u112 112),Z7567,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5305,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2366 38),Z6128,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3451,(R Z6979 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,(R Z7115 u116 116),(R u1 Z101 1)⟩,⟨(R u24 Z1078 24),(R Z4808 u72 72),(R Z7695 u118 118),(R u24 Z1078 24)⟩,⟨(R u38 Z1931 38),Z5470,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2706 49),Z6411,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4008 u72 72) u96 96),Z7220,(R u1 Z414 1)⟩,⟨Z1273,Z5083,(R Z7812 u116 116),Z1273⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5736 u96 96),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u63 Z3024 63),Z6576,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,(R Z4354 u112 112),Z7343,Z690⟩,⟨Z1469,(R Z5218 u112 112),Z1469,Z1469⟩,⟨Z2253,(R Z5871 u112 112),Z2253,Z2253⟩,⟨(R u63 Z3242 63),Z6890,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4664,(R Z7592 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1736,Z5325,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3519,Z6997,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3771,Z7133,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1094,(R (R Z4853 u72 72) u96 96),(R Z7716 u118 118),Z1094⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6452,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4046 u72 72),Z7240,(R Z481 u12 12)⟩,⟨(R u26 Z1302 26),Z5137,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2125,Z5768,Z2125,Z2125⟩,⟨Z3088,(R Z6611 u108 108),Z3088,Z3088⟩⟩,⟨⟨Z713,(R Z4472 u96 96),(R Z7378 u108 108),Z713⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨Z2319,Z6056,Z2319,Z2319⟩,⟨(R u127 Z3262 127),Z6909,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z948,(R Z4712 u112 112),Z7633,Z948⟩,⟨Z1789,(R Z5371 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2525 113),Z6196,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3593,(R Z7017 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7048 u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z983 24),(R (R Z4773 u72 72) u96 96),(R Z7657 u116 116),(R u24 Z983 24)⟩,⟨Z1830,Z5409,Z1830,Z1830⟩,⟨(R u49 Z2548 49),Z6254,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z261,Z3861,(R (R Z7164 u108 108) u116 116),Z261⟩,⟨(R Z1177 u88 88),(R Z4892 u72 72),(R Z7746 u118 118),(R Z1177 u88 88)⟩,⟨Z2028,(R Z5657 u96 96),Z2028,Z2028⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6514 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4228,Z7268,(R u79 Z557 79)⟩,⟨Z1383,(R Z5179 u112 112),Z1383,Z1383⟩,⟨Z2167,(R Z5819 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3162 127),(R Z6648 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4542 u96 96),(R Z7451 u118 118),(R u79 Z742 79)⟩,⟨Z1534,Z5292,Z1534,Z1534⟩,⟨Z2354,(R Z6095 u118 118),Z2354,Z2354⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7101,(R u1 Z45 1)⟩,⟨Z1058,(R Z4793 u72 72),(R (R Z7679 u108 108) u116 116),Z1058⟩,⟨Z1917,(R Z5456 u96 96),Z1917,Z1917⟩,⟨Z2664,Z6311,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z315 15),Z3886,Z7190,(R u15 Z315 15)⟩,⟨(R u24 Z1195 24),(R Z5069 u112 112),(R Z7774 u118 118),(R u24 Z1195 24)⟩,⟨(R u38 Z2044 38),(R Z5712 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 Z2997 122),(R Z6551 u108 108),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4300 u112 112),(R Z7305 u118 118),(R u79 Z646 79)⟩,⟨Z1412,Z5202,Z1412,Z1412⟩,⟨Z2230,Z5850,Z2230,Z2230⟩,⟨(R u122 Z3215 122),(R (R Z6684 u108 108) u118 118),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z760 15),Z4624,Z7572,(R u15 Z760 15)⟩,⟨(R u24 Z1617 24),(R Z5309 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2381,Z6135,Z2381,Z2381⟩,⟨Z3460,Z6984,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,Z7120,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z4812 u72 72),Z7701,Z1082⟩,⟨(R u38 Z1935 38),(R Z5490 u112 112),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2739 113),Z6420,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4022 u72 72),(R Z7225 u118 118),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),Z5087,(R (R Z7824 u108 108) u116 116),(R Z1283 u90 90)⟩,⟨Z2096,(R (R Z5743 u96 96) u112 112),Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z6583 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,Z4366,Z7354,Z695⟩,⟨Z1479,(R Z5236 u96 96),Z1479,Z1479⟩,⟨Z2263,Z5915,Z2263,Z2263⟩,⟨(R u127 Z3249 127),Z6894,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4678 u112 112),Z7601,(R u26 Z875 26)⟩,⟨(R Z1760 u102 102),Z5350,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2465,(R Z6164 u118 118),Z2465,Z2465⟩,⟨Z3546,Z7002,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3797,(R Z7140 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨Z1108,(R (R Z4857 u72 72) u96 96),(R (R Z7724 u108 108) u116 116),Z1108⟩,⟨Z1999,(R Z5605 u96 96),Z1999,Z1999⟩,⟨(R u127 Z2847 127),Z6460,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4126,(R Z7245 u116 116),(R u76 Z496 76)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5143 u96 96),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2133,Z5772,Z2133,Z2133⟩,⟨(R Z3094 u58 58),(R Z6618 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z717,(R Z4500 u112 112),(R Z7386 u118 118),Z717⟩,⟨Z1504,(R Z5262 u96 96),Z1504,Z1504⟩,⟨Z2330,Z6064,Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z6913,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z952,Z4732,(R Z7638 u108 108),Z952⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨(R u113 Z2529 113),Z6204,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3614,Z7023,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7031 u116 116),(R u1 Z5 1)⟩,⟨Z966,(R (R Z4757 u72 72) u96 96),Z7644,Z966⟩,⟨Z1814,Z5381,Z1814,Z1814⟩,⟨(R u113 Z2534 113),(R Z6216 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7148,(R u65 Z221 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4864 u72 72) u112 112),Z7733,(R (R Z1126 u88 88) u118 118)⟩,⟨Z2007,Z5614,Z2007,Z2007⟩,⟨Z2859,(R Z6474 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z524 15),(R Z4148 u96 96),(R Z7252 u108 108),(R u15 Z524 15)⟩,⟨Z1362,Z5151,Z1362,Z1362⟩,⟨Z2138,Z5777,Z2138,Z2138⟩,⟨(R u122 Z3110 122),Z6631,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z722,(R Z4522 u96 96),(R (R Z7395 u116 116) u118 118),Z722⟩,⟨Z1510,(R Z5267 u96 96),Z1510,Z1510⟩,⟨Z2342,Z6076,Z2342,Z2342⟩,⟨(R u63 Z3271 63),Z6925,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z7058,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4779 u72 72),(R Z7664 u116 116),(R u68 Z1004 68)⟩,⟨(R Z1844 u4 4),Z5416,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2594,Z6268,Z2594,Z2594⟩⟩,⟨⟨Z281,Z3868,Z7176,Z281⟩,⟨(R u24 Z1184 24),(R (R Z4900 u72 72) u112 112),(R Z7752 u118 118),(R u24 Z1184 24)⟩,⟨(R u38 Z2033 38),(R Z5662 u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2935 u58 58),(R Z6527 u118 118),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u76 Z603 76),Z4246,Z7274,(R u76 Z603 76)⟩,⟨Z1393,(R Z5189 u112 112),Z1393,Z1393⟩,⟨(R u122 Z2172 122),(R Z5828 u112 112),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3175,(R Z6664 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R Z4552 u96 96),(R Z7469 u108 108),(R u79 Z747 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5298,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2359 38),Z6106,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3395,Z6971,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7107,(R u65 Z66 65)⟩,⟨Z1070,(R Z4800 u72 72),Z7688,Z1070⟩,⟨Z1923,(R Z5461 u96 96),Z1923,Z1923⟩,⟨Z2669,(R Z6338 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z343 79),(R Z3988 u72 72),(R Z7197 u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),Z5075,(R Z7798 u108 108),(R u24 Z1200 24)⟩,⟨Z2049,(R Z5725 u96 96),Z2049,Z2049⟩,⟨(R u122 Z3012 122),(R Z6558 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4322,Z7334,(R u79 Z658 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5210,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2241,(R Z5859 u112 112),Z2241,Z2241⟩,⟨(R u63 Z3233 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4644,Z7581,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5315,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2397 u112 112),Z6144,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3491,(R Z6989 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7125 u116 116),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z4836 u72 72),Z7708,(R u24 Z1087 24)⟩,⟨(R u38 Z1940 38),Z5496,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2767 38),(R Z6432 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4032 u72 72),Z7231,(R u65 Z449 65)⟩,⟨(R u26 Z1290 26),Z5120,(R (R Z7835 u108 108) u118 118),(R u26 Z1290 26)⟩,⟨Z2109,(R (R Z5749 u96 96) u112 112),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z6592 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4444,(R Z7360 u118 118),Z704⟩,⟨Z1491,Z5244,Z1491,Z1491⟩,⟨Z2300,Z6034,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z6899 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z913,Z4692,(R Z7616 u118 118),Z913⟩,⟨Z1770,(R Z5363 u96 96),Z1770,Z1770⟩,⟨Z2479,Z6184,Z2479,Z2479⟩,⟨Z3574,Z7009,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7040,(R u1 Z9 1)⟩,⟨(R u24 Z971 24),(R Z4765 u72 72),Z7648,(R u24 Z971 24)⟩,⟨Z1819,Z5398,Z1819,Z1819⟩,⟨(R u113 Z2538 113),(R Z6226 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7154,(R u65 Z232 65)⟩,⟨(R u24 Z1136 24),(R Z4877 u72 72),(R Z7738 u116 116),(R u24 Z1136 24)⟩,⟨Z2015,Z5635,Z2015,Z2015⟩,⟨(R u24 Z2875 24),(R Z6486 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4172,Z7258,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1367,Z5156,Z1367,Z1367⟩,⟨Z2145,(R Z5783 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z6636 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4530 u96 96),Z7427,(R u15 Z728 15)⟩,⟨Z1514,Z5274,Z1514,Z1514⟩,⟨Z2347,(R Z6083 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z6935,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7072,(R u65 Z34 65)⟩,⟨Z1025,(R Z4783 u72 72),Z7669,Z1025⟩,⟨(R u68 Z1857 68),Z5440,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2610 49),Z6280,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3876,Z7180,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),Z5058,(R Z7759 u108 108),(R u24 Z1188 24)⟩,⟨Z2037,Z5671,Z2037,Z2037⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6538,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z618,Z4256,(R Z7280 u116 116),Z618⟩,⟨(R u26 Z1398 26),Z5193,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u122 Z2182 122),(R Z5839 u112 112),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3199 u58 58),(R Z6675 u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z751 79),Z4568,(R (R Z7481 u108 108) u118 118),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5302,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2363 38),Z6123,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7112,(R u65 Z70 65)⟩,⟨Z1075,(R Z4805 u72 72),(R Z7692 u108 108),Z1075⟩,⟨(R u38 Z1928 38),Z5467,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2673,Z6406,Z2673,Z2673⟩⟩,⟨⟨(R u24 Z369 24),(R Z4000 u72 72),Z7216,(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),Z5080,(R Z7806 u118 118),(R u24 Z1205 24)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5733 u96 96),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z6563 u118 118),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z671,Z4344,Z7339,Z671⟩,⟨Z1465,Z5215,Z1465,Z1465⟩,⟨Z2247,Z5867,Z2247,Z2247⟩,⟨(R u63 Z3238 63),Z6885,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4656,Z7589,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5321,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6154,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,Z6994,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3764,Z7130,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1091 24),(R (R Z4849 u72 72) u96 96),(R Z7713 u108 108),(R u24 Z1091 24)⟩,⟨(R u38 Z1944 38),(R Z5503 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),(R Z6442 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,(R Z4040 u72 72),(R Z7236 u118 118),Z459⟩,⟨(R u26 Z1296 26),Z5132,(R (R Z7849 u116 116) u118 118),(R u26 Z1296 26)⟩,⟨Z2116,Z5762,Z2116,Z2116⟩,⟨Z3071,Z6604,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4458,(R Z7374 u116 116),Z708⟩,⟨Z1496,Z5252,Z1496,Z1496⟩,⟨Z2316,Z6044,Z2316,Z2316⟩,⟨(R u127 Z3259 127),Z6906,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z939,Z4704,(R Z7627 u116 116),Z939⟩,⟨Z1786,(R Z5368 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2515 49),Z6192,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3579,(R Z7013 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7044,(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4769 u72 72),Z7653,(R u24 Z977 24)⟩,⟨Z1824,Z5405,Z1824,Z1824⟩,⟨(R u49 Z2544 49),Z6246,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7160 u116 116),(R u65 Z239 65)⟩,⟨Z1171,(R Z4886 u72 72),(R Z7743 u108 108),Z1171⟩,⟨Z2024,Z5652,Z2024,Z2024⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6500,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4194,(R Z7263 u118 118),(R u79 Z551 79)⟩,⟨Z1376,(R Z5174 u112 112),Z1376,Z1376⟩,⟨Z2154,Z5787,Z2154,Z2154⟩,⟨(R u127 Z3152 127),(R Z6643 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4538 u96 96) u112 112),Z7445,(R u15 Z734 15)⟩,⟨(R u26 Z1518 26),(R Z5288 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2351,(R Z6090 u116 116),Z2351,Z2351⟩,⟨Z3318,(R Z6941 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7098,(R u1 Z42 1)⟩,⟨Z1052,(R Z4789 u72 72),Z7674,Z1052⟩,⟨Z1897,(R Z5450 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2635 113),Z6298,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3881,Z7184,Z300⟩,⟨(R u24 Z1192 24),Z5066,(R Z7764 u118 118),(R u24 Z1192 24)⟩,⟨(R u38 Z2041 38),(R Z5709 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2958 113),Z6544,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z632 15),Z4276,(R Z7287 u116 116),(R u15 Z632 15)⟩,⟨(R u26 Z1405 26),Z5198,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2212,(R Z5847 u112 112),Z2212,Z2212⟩,⟨(R Z3203 u58 58),(R (R Z6680 u108 108) u116 116),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z755 79),Z4580,Z7568,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5306,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,Z6130,Z2367,Z2367⟩,⟨Z3452,(R Z6980 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R Z7116 u118 118),(R u1 Z103 1)⟩,⟨(R u24 Z1079 24),(R (R Z4809 u72 72) u112 112),Z7697,(R u24 Z1079 24)⟩,⟨(R u38 Z1932 38),Z5471,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4010 u72 72),Z7221,(R u1 Z415 1)⟩,⟨Z1274,(R Z5084 u112 112),(R Z7813 u118 118),Z1274⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z5739 u96 96) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z3025 63),Z6579,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z691,Z4358,Z7346,Z691⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨Z2254,Z5886,Z2254,Z2254⟩,⟨(R u63 Z3244 63),Z6891,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4668,Z7593,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1752,(R Z5341 u96 96),Z1752,Z1752⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6159 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3524,(R Z6998 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3774,(R Z7134 u116 116),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1095,(R (R Z4854 u72 72) u96 96),Z7719,Z1095⟩,⟨Z1978,(R Z5598 u96 96),Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6454,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4048 u72 72),Z7241,(R u76 Z486 76)⟩,⟨(R u26 Z1305 26),(R Z5138 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2128,Z5769,Z2128,Z2128⟩,⟨Z3091,(R Z6612 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z714,Z4476,Z7379,Z714⟩,⟨(R u26 Z1501 26),(R Z5258 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2326,Z6060,Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z6910,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z949,(R Z4716 u112 112),Z7634,Z949⟩,⟨Z1791,(R Z5372 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2526 113),Z6198,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3595,Z7018,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7050 u116 116),(R u65 Z25 65)⟩,⟨Z985,(R Z4774 u72 72),(R Z7658 u118 118),Z985⟩,⟨Z1832,(R Z5412 u112 112),Z1832,Z1832⟩,⟨(R u49 Z2551 49),Z6256,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3862,(R (R Z7165 u108 108) u118 118),(R u38 Z262 38)⟩,⟨(R Z1179 u88 88),(R (R Z4894 u72 72) u112 112),Z7748,(R Z1179 u88 88)⟩,⟨Z2029,(R Z5658 u96 96),Z2029,Z2029⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6516 u108 108),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4232,(R Z7269 u116 116),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1388,(R Z5183 u112 112),Z1388,Z1388⟩,⟨(R u122 Z2168 122),Z5820,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3163 127),(R Z6655 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4544 u96 96),Z7454,(R u79 Z743 79)⟩,⟨Z1535,(R Z5294 u112 112),Z1535,Z1535⟩,⟨Z2355,(R Z6096 u118 118),Z2355,Z2355⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3704,(R Z7102 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1059,(R (R Z4795 u72 72) u112 112),(R (R Z7680 u108 108) u118 118),Z1059⟩,⟨(R Z1918 u102 102),(R Z5457 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2665,Z6312,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z318 15),(R Z3978 u72 72),Z7191,(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),Z5070,(R Z7777 u108 108),(R u24 Z1196 24)⟩,⟨(R u38 Z2045 38),(R (R Z5713 u96 96) u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u122 Z3002 122),(R Z6552 u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4302,Z7322,(R u79 Z647 79)⟩,⟨(R u76 Z1428 76),(R Z5204 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2236 u108 108),Z5851,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3216 122),(R Z6690 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z761 15),Z4628,Z7574,(R u15 Z761 15)⟩,⟨Z1629,Z5310,Z1629,Z1629⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨Z3463,Z6985,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,Z7121,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1083,(R (R Z4827 u72 72) u96 96),(R Z7702 u116 116),Z1083⟩,⟨(R u38 Z1936 38),Z5491,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2743 113),Z6424,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4024 u72 72),Z7227,(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),(R Z5091 u96 96),(R (R Z7825 u108 108) u118 118),(R Z1285 u90 90)⟩,⟨Z2104,(R Z5744 u96 96),Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z6584 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z696,(R Z4426 u96 96),Z7355,Z696⟩,⟨Z1480,Z5237,Z1480,Z1480⟩,⟨(R Z2264 u12 12),(R Z5947 u118 118),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3250 127),Z6895,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z887,(R Z4680 u112 112),(R Z7603 u118 118),Z887⟩,⟨(R Z1761 u102 102),(R Z5352 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2475,Z6170,Z2475,Z2475⟩,⟨Z3547,(R Z7004 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z7141,Z194⟩,⟨Z1110,(R (R Z4858 u72 72) u96 96),(R (R Z7725 u108 108) u118 118),Z1110⟩,⟨Z2001,(R Z5606 u96 96),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6464,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4128,(R Z7246 u118 118),(R u76 Z498 76)⟩,⟨Z1341,(R (R Z5144 u96 96) u112 112),Z1341,Z1341⟩,⟨Z2134,Z5773,Z2134,Z2134⟩,⟨(R Z3095 u58 58),(R Z6619 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z718,Z4502,(R (R Z7389 u108 108) u116 116),Z718⟩,⟨(R u26 Z1505 26),(R Z5263 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2331,Z6067,Z2331,Z2331⟩,⟨(R u63 Z3267 63),(R Z6914 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z960,(R Z4751 u72 72),Z7639,Z960⟩,⟨Z1800,Z5377,Z1800,Z1800⟩,⟨(R u113 Z2530 113),Z6208,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3615,(R Z7025 u118 118),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7032 u118 118),(R u1 Z6 1)⟩,⟨Z967,(R Z4758 u72 72),Z7645,Z967⟩,⟨Z1815,(R Z5393 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2535 113),Z6218,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R Z7149 u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4865 u72 72),Z7734,(R (R Z1128 u88 88) u118 118)⟩,⟨Z2009,Z5615,Z2009,Z2009⟩,⟨Z2860,(R Z6476 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z529 15),Z4152,Z7253,(R u15 Z529 15)⟩,⟨Z1363,(R Z5153 u112 112),Z1363,Z1363⟩,⟨Z2140,Z5778,Z2140,Z2140⟩,⟨(R (R Z3122 u108 108) u116 116),Z6632,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z723,(R Z4524 u96 96),Z7413,Z723⟩,⟨(R u26 Z1511 26),Z5269,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2343,Z6079,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z6927 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7061,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4780 u72 72) u112 112),(R Z7665 u118 118),(R u68 Z1010 68)⟩,⟨Z1845,Z5417,Z1845,Z1845⟩,⟨(R u49 Z2595 49),Z6272,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z290,Z3873,Z7177,Z290⟩,⟨(R u24 Z1185 24),(R Z4901 u72 72),Z7755,(R u24 Z1185 24)⟩,⟨(R u38 Z2034 38),Z5665,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6528 u118 118),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4248,(R Z7275 u116 116),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨(R u122 Z2179 122),(R Z5832 u112 112),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3177,(R Z6667 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),Z4560,Z7470,(R u79 Z748 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5299 u112 112),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2360,Z6107,Z2360,Z2360⟩,⟨Z3397,Z6972,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7108,(R u65 Z67 65)⟩,⟨Z1071,(R Z4801 u72 72),Z7689,Z1071⟩,⟨(R u38 Z1925 38),(R Z5462 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2670,(R Z6343 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z344 79),(R Z3990 u72 72),(R Z7199 u116 116),(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),Z5076,Z7799,(R u24 Z1201 24)⟩,⟨Z2050,(R (R Z5728 u96 96) u112 112),Z2050,Z2050⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6559 u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4326 u96 96),Z7335,(R u79 Z659 79)⟩,⟨Z1447,(R Z5211 u96 96),Z1447,Z1447⟩,⟨Z2243,(R Z5863 u112 112),Z2243,Z2243⟩,⟨(R u63 Z3234 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4648,(R Z7583 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5316 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6147,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3495,(R Z6990 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z7126 u118 118),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R (R Z4838 u72 72) u96 96),(R Z7709 u116 116),(R u24 Z1088 24)⟩,⟨(R u38 Z1941 38),Z5497,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),Z6434,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4034 u72 72) u112 112),(R Z7233 u108 108),(R u65 Z450 65)⟩,⟨(R u26 Z1291 26),(R Z5127 u96 96),(R (R Z7840 u116 116) u118 118),(R u26 Z1291 26)⟩,⟨Z2110,(R Z5750 u96 96),Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R Z6595 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z705,Z4448,Z7363,Z705⟩,⟨Z1493,Z5245,Z1493,Z1493⟩,⟨Z2303,Z6036,Z2303,Z2303⟩,⟨(R u127 Z3255 127),Z6901,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4694 u112 112),Z7619,(R Z914 u90 90)⟩,⟨Z1771,(R Z5365 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2509 49),Z6186,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3575,Z7010,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7041,(R u1 Z18 1)⟩,⟨Z972,(R Z4766 u72 72),(R Z7649 u116 116),Z972⟩,⟨Z1820,(R Z5399 u112 112),Z1820,Z1820⟩,⟨(R u113 Z2540 113),(R Z6228 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R Z7155 u116 116),(R u65 Z233 65)⟩,⟨Z1155,(R (R Z4879 u72 72) u112 112),(R Z7739 u118 118),Z1155⟩,⟨Z2016,(R Z5643 u112 112),Z2016,Z2016⟩,⟨(R u24 Z2878 24),(R Z6488 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4176 u112 112),(R Z7260 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,(R Z5168 u112 112),Z1369,Z1369⟩,⟨Z2147,(R Z5784 u112 112),Z2147,Z2147⟩,⟨(R u63 Z3136 63),Z6639,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4532 u96 96),Z7434,(R u15 Z730 15)⟩,⟨Z1515,Z5275,Z1515,Z1515⟩,⟨Z2348,(R Z6084 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3292 127),Z6936,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z7075,Z35⟩,⟨Z1046,(R Z4784 u72 72),(R Z7670 u116 116),Z1046⟩,⟨(R (R Z1865 u108 108) u116 116),Z5441,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2632 113),(R Z6284 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3878,Z7181,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1189 24),Z5061,(R (R Z7760 u108 108) u116 116),(R u24 Z1189 24)⟩,⟨Z2038,(R Z5698 u112 112),Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6539,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4270 u96 96),(R Z7281 u118 118),(R u15 Z621 15)⟩,⟨Z1399,Z5195,Z1399,Z1399⟩,⟨(R Z2184 u108 108),Z5840,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3200 u58 58),(R Z6676 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z752 79),Z4572,(R Z7484 u118 118),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5303 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2364,Z6124,Z2364,Z2364⟩,⟨Z3418,(R Z6977 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R Z7113 u108 108),(R u65 Z71 65)⟩,⟨Z1076,(R Z4806 u72 72),Z7693,Z1076⟩,⟨(R u38 Z1929 38),Z5468,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,Z6408,Z2700,Z2700⟩⟩,⟨⟨(R Z375 u4 4),(R Z4002 u72 72),Z7217,(R Z375 u4 4)⟩,⟨Z1235,Z5081,(R Z7808 u108 108),Z1235⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5734 u96 96) u112 112),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6564 u118 118),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z688,Z4348,(R Z7340 u116 116),Z688⟩,⟨Z1467,Z5216,Z1467,Z1467⟩,⟨Z2248,(R Z5869 u112 112),Z2248,Z2248⟩,⟨(R u63 Z3239 63),Z6888,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4658 u112 112),Z7590,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5323 u112 112),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6155,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3765,Z7131,(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1092 24),(R (R Z4851 u72 72) u96 96),Z7714,(R u24 Z1092 24)⟩,⟨(R u38 Z1946 38),(R Z5504 u112 112),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2826 63),(R Z6443 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4042 u72 72),Z7238,(R u26 Z476 26)⟩,⟨(R u26 Z1299 26),(R Z5134 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2119,(R Z5764 u112 112),Z2119,Z2119⟩,⟨Z3079,Z6608,Z3079,Z3079⟩⟩,⟨⟨Z711,Z4468,(R Z7375 u118 118),Z711⟩,⟨Z1497,(R Z5254 u112 112),Z1497,Z1497⟩,⟨Z2317,Z6050,Z2317,Z2317⟩,⟨(R u127 Z3260 127),Z6907,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z940,Z4708,(R Z7628 u118 118),Z940⟩,⟨Z1787,(R (R Z5369 u96 96) u112 112),Z1787,Z1787⟩,⟨(R u49 Z2518 49),Z6194,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,(R Z7014 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7046,(R u65 Z22 65)⟩,⟨Z979,(R Z4771 u72 72),(R Z7655 u108 108),Z979⟩,⟨Z1826,Z5406,Z1826,Z1826⟩,⟨(R u49 Z2545 49),Z6248,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3859,(R Z7161 u118 118),Z244⟩,⟨Z1174,(R (R Z4890 u72 72) u112 112),Z7744,Z1174⟩,⟨Z2025,(R Z5653 u96 96),Z2025,Z2025⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6504,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4210 u96 96),Z7265,(R u79 Z555 79)⟩,⟨Z1381,Z5175,Z1381,Z1381⟩,⟨(R Z2159 u58 58),Z5788,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3153 127),(R Z6644 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4539 u96 96) u112 112),Z7446,(R u15 Z737 15)⟩,⟨(R u26 Z1519 26),Z5289,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2352,(R Z6091 u116 116),Z2352,Z2352⟩,⟨Z3320,(R Z6944 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,Z7099,(R u1 Z43 1)⟩,⟨Z1053,(R Z4791 u72 72),(R Z7676 u118 118),Z1053⟩,⟨Z1911,Z5451,Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6308,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7185 u116 116),(R u15 Z308 15)⟩,⟨(R u24 Z1193 24),Z5067,(R (R Z7766 u116 116) u118 118),(R u24 Z1193 24)⟩,⟨(R u38 Z2042 38),(R Z5710 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u122 Z2992 122),Z6547,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4288,(R Z7288 u118 118),(R u15 Z634 15)⟩,⟨(R u26 Z1407 26),Z5200,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2214,(R Z5848 u112 112),Z2214,Z2214⟩,⟨(R u122 Z3209 122),(R (R Z6682 u108 108) u118 118),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z757 79),Z4584,Z7569,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5307 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2368 38),Z6131,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7118,(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),(R Z4810 u72 72),Z7698,(R u24 Z1080 24)⟩,⟨(R u38 Z1933 38),Z5472,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),Z6414,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4012 u72 72),(R Z7222 u108 108),(R u1 Z426 1)⟩,⟨Z1280,Z5085,(R (R Z7815 u116 116) u118 118),Z1280⟩,⟨Z2083,(R Z5740 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,Z4360,(R Z7348 u108 108),Z693⟩,⟨Z1471,Z5220,Z1471,Z1471⟩,⟨Z2256,Z5890,Z2256,Z2256⟩,⟨(R u63 Z3247 63),Z6892,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4672,(R Z7594 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1753,Z5345,Z1753,Z1753⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3525,(R Z6999 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3793,(R Z7135 u118 118),(R u68 Z183 68)⟩,⟨Z1096,(R (R (R Z4855 u72 72) u96 96) u112 112),(R Z7720 u116 116),Z1096⟩,⟨Z1983,(R Z5601 u96 96),Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z6455,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4122,(R Z7243 u108 108),(R u76 Z489 76)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5141 u96 96),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2130,(R Z5770 u112 112),Z2130,Z2130⟩,⟨(R Z3092 u58 58),Z6615,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z715,Z4488,(R Z7380 u116 116),Z715⟩,⟨Z1502,(R Z5260 u96 96),Z1502,Z1502⟩,⟨Z2327,Z6062,Z2327,Z2327⟩,⟨Z3264,Z6911,Z3264,Z3264⟩⟩,⟨⟨Z950,(R Z4720 u112 112),Z7636,Z950⟩,⟨Z1796,Z5374,Z1796,Z1796⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3596,(R Z7019 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7051 u118 118),(R u65 Z26 65)⟩,⟨(R u24 Z988 24),(R Z4776 u72 72),Z7660,(R u24 Z988 24)⟩,⟨Z1835,(R Z5413 u112 112),Z1835,Z1835⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6260,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u38 Z263 38),Z3863,(R Z7167 u116 116),(R u38 Z263 38)⟩,⟨(R Z1180 u88 88),(R Z4895 u72 72),(R Z7749 u108 108),(R Z1180 u88 88)⟩,⟨Z2030,(R (R Z5659 u96 96) u112 112),Z2030,Z2030⟩,⟨Z2912,Z6519,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z594 76),(R Z4240 u112 112),(R Z7270 u118 118),(R u76 Z594 76)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨Z2169,Z5823,Z2169,Z2169⟩,⟨(R u127 Z3164 127),(R Z6656 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4546 u96 96),(R Z7459 u118 118),(R u79 Z744 79)⟩,⟨Z1536,Z5295,Z1536,Z1536⟩,⟨(R u38 Z2356 38),Z6102,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3345,Z6967,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3706,Z7103,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1063,(R Z4796 u72 72),(R Z7682 u116 116),Z1063⟩,⟨(R Z1919 u102 102),(R Z5458 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2666,(R Z6330 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u72 72),Z7192,(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),Z5071,(R Z7779 u116 116),(R u24 Z1197 24)⟩,⟨(R u38 Z2046 38),(R Z5714 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u122 Z3003 122),Z6554,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4303,Z7323,(R u79 Z648 79)⟩,⟨Z1429,Z5205,Z1429,Z1429⟩,⟨(R Z2237 u108 108),(R Z5853 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3222 122),(R Z6692 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4634 u112 112),(R Z7575 u116 116),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5311,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2393,Z6139,Z2393,Z2393⟩,⟨Z3465,Z6986,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,Z7122,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,(R Z4828 u72 72),Z7705,Z1084⟩,⟨(R u38 Z1937 38),Z5492,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4026 u72 72),Z7228,(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),Z5099,(R Z7827 u116 116),(R Z1286 u90 90)⟩,⟨Z2105,(R Z5746 u96 96),Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z6587,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z697,(R Z4428 u96 96),Z7356,Z697⟩,⟨Z1481,Z5240,Z1481,Z1481⟩,⟨(R Z2266 u12 12),Z6030,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3251 127),(R Z6896 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z902,Z4682,Z7608,Z902⟩,⟨Z1762,Z5360,Z1762,Z1762⟩,⟨Z2476,Z6172,Z2476,Z2476⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,(R Z7142 u116 116),(R u1 Z200 1)⟩,⟨Z1119,(R Z4861 u72 72),(R Z7727 u116 116),Z1119⟩,⟨Z2002,(R Z5607 u96 96),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6467,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4140,Z7248,(R u76 Z500 76)⟩,⟨Z1343,(R Z5145 u96 96),Z1343,Z1343⟩,⟨Z2135,Z5774,Z2135,Z2135⟩,⟨Z3096,(R Z6620 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z719,Z4512,(R (R Z7390 u108 108) u118 118),Z719⟩,⟨(R u26 Z1506 26),(R (R Z5264 u96 96) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2338,Z6068,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z6915 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z961,(R Z4752 u72 72),(R Z7640 u116 116),Z961⟩,⟨Z1808,(R Z5378 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2531 113),Z6210,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3616,(R Z7027 u108 108),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38740 ok38740)
