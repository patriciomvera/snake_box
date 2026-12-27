import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842240) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 112162400370742) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998050958) (lf 828737104132898824) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3178761)) (node (node (lf 110511187370117) (lf 1080976070419546128) (lf 110511187370117) (lf 110511187370117)) (node (lf 16107552912) (lf 8855446079352376918102) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057755) (lf 882782500026875916) (lf 68725987057755) (lf 68725987057755)) (lf 3195205)) (node (node (lf 88520417976457) (lf 927827290380107804) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548349) (lf 1004410480183771174) (lf 1548349) (lf 1548349)) (node (lf 15638257831) (lf 7231970444888118886438) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 10537361547) (lf 8322023464) (lf 10537361547) (lf 10537361547)) (node (lf 113812943986823) (lf 1004418178912763974) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781943) (lf 945853785531105330) (lf 16577781943) (lf 16577781943)) (lf 13423370280))) (node (node (node (lf 1335435) (lf 131954818703472) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 13422788672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 74772696924168) (lf 14698602707) (lf 14698602707)) (lf 3424537)) (node (node (lf 10403029131) (lf 927825091356852248) (lf 10403029131) (lf 10403029131)) (node (lf 3557187605) (lf 1004413776705437704) (lf 3557187605) (lf 3557187605)) (node (lf 1008927827197264028) (lf 828755793682972692) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3178833)) (node (node (lf 29139004465171) (lf 918836589034422300) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311901) (lf 909832139498405930) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175145161) (lf 91266713518118) (lf 16175145161) (lf 16175145161)) (lf 1080971122617221136)) (node (node (lf 85837127663781805736230924) (lf 981902372551442472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127556839325892) (lf 122609640079442) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250171) (lf 909828287046959160) (lf 16846250171) (lf 16846250171)) (lf 112163273687086))) (node (node (node (lf 9463472261) (lf 981902379597906006) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 1080977173689270350) (lf 3959808043) (lf 3959808043)) (node (lf 47834326425623) (lf 8560036924712169029644) (lf 47834326425623) (lf 47834326425623)) (lf 3326245)) (node (node (lf 112709673787525) (lf 819738699360550936) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925142) (lf 882810539720867852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471083827036192) (lf 945859281344233492) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3318163)) (node (node (lf 12282159239) (lf 1008918477186793500) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1004423675128807474) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 882798990822244394) (lf 7584210991) (lf 7584210991)) (lf 1008895936929988632)) (node (node (lf 221207) (lf 1008908577555300404) (lf 221207) (lf 221207)) (node (lf 129207314784459) (lf 7305541231908302716936) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105591) (lf 7748524327043827548220) (lf 2105591) (lf 2105591)) (lf 100066497396790))) (node (node (node (lf 13356032135) (lf 918817896531165200) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265865924620) (lf 113263388885070) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133398212635) (lf 7231952416195958210572) (lf 51133398212635) (lf 51133398212635)) (lf 3424567)) (node (node (lf 9731956871) (lf 963882480644571160) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 105015977410580) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 7453250308979743342630) (lf 1925283) (lf 1925283)) (lf 3375473)) (node (node (lf 84628054252200188107210760) (lf 123151745187880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178125514752004) (lf 990896933999181884) (lf 178125514752004) (lf 178125514752004)) (node (lf 13577312605488510992464) (lf 828760193877082162) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 927831143905607708)) (node (node (lf 1826959) (lf 13422788660) (lf 1826959) (lf 1826959)) (node (lf 112713499443340) (lf 8117315064743311228936) (lf 112713499443340) (lf 112713499443340)) (node (lf 8658067569) (lf 8560280145480326545468) (lf 8658067569) (lf 8658067569)) (lf 112163273785402)))) (node (node (node (node (lf 155659) (lf 10939760704) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 1080976072969682998) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 7231970428395444469768) (lf 53331750412305) (lf 53331750412305)) (lf 3326217)) (node (node (lf 900799099506311300) (lf 702645107438092312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30240126951443) (lf 122609640030271) (lf 30240126951443) (lf 30240126951443)) (node (lf 1567320846489067610) (lf 8560199054298754662412) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3342661)) (node (node (lf 720655664502898824) (lf 85770228793372) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311931) (lf 1004418176765280294) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 8117414160427787976742) (lf 16577781927) (lf 16577781927)) (lf 878285499884830736)) (node (node (lf 14698111123) (lf 119860189937704) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 122608834936902) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798329) (lf 846777890384609336) (lf 16577798329) (lf 16577798329)) (lf 117660831105064))) (node (node (node (lf 7158066364012550996100) (lf 119860458971226) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 131955086458944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832787653) (lf 1044909887320686600) (lf 14832787653) (lf 14832787653)) (lf 3440925)) (node (node (lf 13624270987) (lf 1080947480969150488) (lf 13624270987) (lf 13624270987)) (node (lf 11363464596172608782356) (lf 1004423672310235144) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 778327) (lf 891810587452260372) (lf 778327) (lf 778327)) (lf 3293521)) (node (node (lf 10182836931262867980292) (lf 1008892084880932892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107741) (lf 1004423674591936554) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 828755795293700138) (lf 7315742763) (lf 7315742763)) (lf 89620398538776)) (node (node (lf 121506840682637) (lf 1008926169741606952) (lf 121506840682637) (lf 121506840682637)) (node (lf 127556839325832) (lf 122610311200856) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792364093) (lf 1044936275599687736) (lf 68726792364093) (lf 68726792364093)) (lf 1080971124630487086))) (node (node (node (lf 2617319431) (lf 1008926174237950042) (lf 2617319431) (lf 2617319431)) (node (lf 837765199679471754) (lf 1080981571735781462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 7231889365801174908940) (lf 135804116066455) (lf 135804116066455)) (lf 3162411)) (node (node (lf 7526974222789667537028) (lf 109961363849240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737953558581) (lf 1004418175020449804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 103361341259796) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473761)) (node (node (lf 13745439023113) (lf 8265105201110486532124) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 1004410481391730744) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194319) (lf 891806191956049962) (lf 16175194319) (lf 16175194319)) (lf 89620666974236)) (node (node (lf 1319063) (lf 113254932676660) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 828737101985120264) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056439) (lf 909830484191166524) (lf 2056439) (lf 2056439)) (lf 963877534855512118))) (node (node (node (lf 22541129293829) (lf 109960826880016) (lf 22541129293829) (lf 22541129293829)) (node (lf 11745452199) (lf 117661435396182) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357895706) (lf 828739303156154380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473723)) (node (node (lf 13892706443) (lf 112160387596312) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648923) (lf 122609103093780) (lf 103916399648923) (lf 103916399648923)) (node (lf 860261) (lf 8560054953404329705510) (lf 860261) (lf 860261)) (lf 3539313)) (node (node (lf 828750302635278472) (lf 109963377033256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758963909) (lf 122608163848252) (lf 13758963909) (lf 13758963909)) (node (lf 16175194345) (lf 8117414167024857743410) (lf 16175194345) (lf 16175194345)) (lf 1008895937198424092)) (node (node (lf 4362346525) (lf 123158993305652) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 6936741458422261956616) (lf 1695823) (lf 1695823)) (node (lf 8657969217) (lf 909834884116725828) (lf 8657969217) (lf 8657969217)) (lf 1008908582051905594)))) (node (node (node (node (lf 1204357) (lf 113263120769102) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1008916280176803898) (lf 1368103) (lf 1368103)) (node (lf 1513271052884099088) (lf 8560136001704948105224) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3490065)) (node (node (lf 1138699) (lf 8043483061248158040088) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 1004393985495842824) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977949) (lf 76973062357004) (lf 123709890977949) (lf 123709890977949)) (lf 3342663)) (node (node (lf 5570453523) (lf 112160655441948) (lf 5570453523) (lf 5570453523)) (node (lf 4094124061) (lf 105014501408806) (lf 4094124061) (lf 4094124061)) (node (lf 62129454243881) (lf 7453367402570055188518) (lf 62129454243881) (lf 62129454243881)) (lf 837759150552727568)) (node (node (lf 8043618171440365453450) (lf 113263388508200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 1004423676739420234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248886969) (lf 882806687403638840) (lf 17248886969) (lf 17248886969)) (lf 131954482479144))) (node (node (node (lf 73733) (lf 131955086876784) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 117661436018774) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765670596) (lf 801717702841499660) (lf 14765670596) (lf 14765670596)) (lf 3408159)) (node (node (lf 1155085) (lf 83567179104280) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 860278797688422412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 97863783038996) (lf 1827031) (lf 1827031)) (lf 3490135)) (node (node (lf 3691175955) (lf 963880281889751068) (lf 3691175955) (lf 3691175955)) (node (lf 12685099164) (lf 860288695843356722) (lf 12685099164) (lf 12685099164)) (node (lf 16846250187) (lf 7305757423382114566186) (lf 16846250187) (lf 16846250187)) (lf 107212584779800)) (node (node (lf 990879889489084556) (lf 123153624596520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 50033081278475) (lf 1044957723861254236) (lf 50033081278475) (lf 50033081278475)) (node (lf 114852675792889672121417788) (lf 1044936275868319800) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 13423108148))) (node (node (node (lf 9597689991) (lf 119859854671962) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 119860190216282) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553853078) (lf 765688908372852748) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359023)) (node (node (lf 918820095555379332) (lf 112163609051160) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737953558553) (lf 1044957718492545036) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 127550328799252) (lf 942183) (lf 942183)) (lf 3162467)) (node (node (lf 31337759285257) (lf 112161863352360) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 122607895183416) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 93465736773674) (lf 16040911055) (lf 16040911055)) (lf 878301993364799516)) (node (node (lf 1269911) (lf 131948912050228) (lf 1269911) (lf 1269911)) (node (lf 8634004080183119200394) (lf 6272640657369000624136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023663) (lf 909830486070214716) (lf 2023663) (lf 2023663)) (lf 1008913531129298998))) (node (node (node (lf 9740061023700435124228) (lf 927851484065415184) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 123158993535072) (lf 16040452263) (lf 16040452263)) (node (lf 138003407855819) (lf 846753701128798220) (lf 138003407855819) (lf 138003407855819)) (lf 3375425)) (node (node (lf 1187857) (lf 8855401009271242670104) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 122610311200788) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 7748434242956652068902) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 828750302635278472) (lf 1008908577555300392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (node (lf 8255332435) (lf 882803388868755506) (lf 8255332435) (lf 8255332435)) (lf 107212853706780)) (node (node (lf 6509830169) (lf 1008923970718318644) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806791) (lf 765686708812726280) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952545) (lf 1044942872938086468) (lf 17248952545) (lf 17248952545)) (lf 13423370304)))) (node (node (node (node (lf 1204359) (lf 119860190797914) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 117661166649408) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 50033618214931) (lf 882780299124572168) (lf 50033618214931) (lf 50033618214931)) (lf 3277077)) (node (node (lf 5033287691) (lf 819738698689347608) (lf 5033287691) (lf 5033287691)) (node (lf 837769598262853778) (lf 1004403881100640264) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101305037) (lf 1044912086612508684) (lf 15101305037) (lf 15101305037)) (lf 3359055)) (node (node (lf 14161240211) (lf 85770228891676) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 882810541734133802) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621357445551800360) (lf 891803992932794406) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 109964250185744)) (node (node (lf 85835946946058649289785356) (lf 131955086458920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 14965997648) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389615675) (lf 891813886658396216) (lf 8389615675) (lf 8389615675)) (lf 107214061174830))) (node (node (node (lf 4630618117) (lf 981897979403911246) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 13691846780) (lf 7046766601) (lf 7046766601)) (node (lf 48934106587159) (lf 76971182817292) (lf 48934106587159) (lf 48934106587159)) (lf 3178789)) (node (node (lf 9887580933094851559428) (lf 981868287690702872) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 860288693293219852) (lf 135802102669479) (lf 135802102669479)) (node (lf 70925010313297) (lf 882808885621522452) (lf 70925010313297) (lf 70925010313297)) (lf 3391835)) (node (node (lf 12282175639) (lf 109961632776220) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 1004411580500721714) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 8117414162626811232298) (lf 8389533805) (lf 8389533805)) (lf 927848735823216664)) (node (node (lf 990895282853224588) (lf 1080973873409556526) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12175328519691862294538) (lf 6124949611188743929864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1056879) (lf 8560172059089269456956) (lf 1056879) (lf 1056879)) (lf 119859854393396))) (node (node (node (lf 11208351879) (lf 123158389555296) (lf 11208351879) (lf 11208351879)) (node (lf 7315218445) (lf 963883583645859918) (lf 7315218445) (lf 7315218445)) (node (lf 189121973370904) (lf 7231925394598193938444) (lf 189121973370904) (lf 189121973370904)) (lf 3309875)) (node (node (lf 5301723147) (lf 1008916277895102488) (lf 5301723147) (lf 5301723147)) (node (lf 31339638497305) (lf 122606955347988) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925351) (lf 6789167522324991524902) (lf 1925351) (lf 1925351)) (lf 3309929)) (node (node (lf 48932092846089) (lf 13690634280) (lf 48932092846089) (lf 48932092846089)) (node (lf 1663171) (lf 105015709368376) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 1044928579286925354) (lf 1974385) (lf 1974385)) (lf 109964250284060)) (node (node (lf 1237135) (lf 117661166649396) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 7305658325498614562824) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958079) (lf 1044938474622943292) (lf 1958079) (lf 1958079)) (lf 102265520652346))) (node (node (node (lf 84122371432583) (lf 109960827469840) (lf 84122371432583) (lf 84122371432583)) (node (lf 1425552) (lf 8855401038958056620110) (lf 1425552) (lf 1425552)) (node (lf 9224371956933029675162) (lf 8560136003903971360780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506497)) (node (node (lf 10035389081661512728584) (lf 1008889887736987672) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9224227824150620029098) (lf 1004396186532397094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 828753596807315494) (lf 6912794663) (lf 6912794663)) (lf 3441021)) (node (node (lf 6107144219) (lf 117653516058664) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 107764958199876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023655) (lf 1044932977064804402) (lf 2023655) (lf 2023655)) (lf 100066497314856)) (node (node (lf 10805813401) (lf 1080987063388209204) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 7305712368694143107080) (lf 113813078204559) (lf 113813078204559)) (node (lf 3227907) (lf 127550328864848) (lf 3227907) (lf 3227907)) (lf 113262784528448))))) (node (node (node (node (node (lf 90117) (lf 123158389325888) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 112163609296950) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998018190) (lf 8117396129536604045320) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3211529)) (node (node (lf 110511187435657) (lf 7896134284241535614992) (lf 110511187435657) (lf 110511187435657)) (node (lf 1966224) (lf 1080981566635507798) (lf 1966224) (lf 1966224)) (node (lf 53332555816989) (lf 891789697402585100) (lf 53332555816989) (lf 53332555816989)) (lf 3227973)) (node (node (lf 9731940489) (lf 963856087935942684) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026805) (lf 1004411579695415334) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 7305757421183091310630) (lf 16040911047) (lf 16040911047)) (lf 3408255)) (node (node (lf 12550643867) (lf 13691846696) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 122608834773062) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577650871) (lf 990889780731117618) (lf 16577650871) (lf 16577650871)) (lf 13691543592))) (node (node (node (lf 1597579) (lf 113263389204558) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 113263388508224) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430134419) (lf 1044909887320621064) (lf 14430134419) (lf 14430134419)) (lf 3490073)) (node (node (lf 11476770955) (lf 963853888912687128) (lf 11476770955) (lf 11476770955)) (node (lf 4094107701) (lf 122604673957896) (lf 4094107701) (lf 4094107701)) (node (lf 1826911) (lf 846770192460890132) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 29139004497941) (lf 837755300919853084) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 105014769614890) (lf 4094074909) (lf 4094074909)) (node (lf 131957033582792) (lf 1044926379995103270) (lf 131957033582792) (lf 131957033582792)) (lf 89619862355984)) (node (node (lf 103914386186381) (lf 1008923970718318632) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514207752328) (lf 1004423677276291154) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846119099) (lf 945857082321141816) (lf 16846119099) (lf 16846119099)) (lf 981880387217866798))) (node (node (node (lf 13221568645) (lf 1008923977362178134) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601226) (lf 113263120449614) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 103367511432038939215151126) (lf 747674511205515276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 112710479126669) (lf 900819991233216536) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651826838) (lf 1004410478438940684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668572) (lf 103359999082516) (lf 140752589668572) (lf 140752589668572)) (lf 3375457)) (node (node (lf 14429642887) (lf 1080976071224852508) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 1044957721042681906) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449731119) (lf 8560172049193664806954) (lf 7449731119) (lf 7449731119)) (lf 1008913529116033048)) (node (node (lf 221199) (lf 102262903357492) (lf 221199) (lf 221199)) (node (lf 120410282221707) (lf 7453115184498247565320) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105583) (lf 8117459208518689669180) (lf 2105583) (lf 2105583)) (lf 107214598045750))) (node (node (node (lf 1122313) (lf 918820095554453520) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 981902380201885782) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 7305739392490930634764) (lf 50033349713947) (lf 50033349713947)) (lf 3506487)) (node (node (lf 11745239183) (lf 981896879154085912) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 122608163454996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128658297077922) (lf 765703201487142950) (lf 128658297077922) (lf 128658297077922)) (lf 3457393)) (node (node (lf 84628054252200188107194376) (lf 131948911951912) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1459221259480481796) (lf 1004423675799896124) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242064) (lf 8117396152626348228658) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 963877533110681628)) (node (node (lf 8191210140627507527822) (lf 113263388508212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120960038027404) (lf 8560036922513145774088) (lf 120960038027404) (lf 120960038027404)) (node (lf 8658067553) (lf 990895279363031100) (lf 8658067553) (lf 8658067553)) (lf 927843788759089210)))) (node (node (node (node (lf 9518817189505810874372) (lf 13087244352) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 434217) (lf 8265105215404137693238) (lf 434217) (lf 434217)) (node (lf 62127843434513) (lf 846751502105542664) (lf 62127843434513) (lf 62127843434513)) (lf 3326221)) (node (node (lf 900803497552822404) (lf 702645109048705048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 63225610018867) (lf 14965997631) (lf 63225610018867) (lf 63225610018867)) (node (lf 1567305453124927516) (lf 945832893065330700) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3162439)) (node (node (lf 1204243) (lf 837755296490618908) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 122606687289382) (lf 4094124085) (lf 4094124085)) (node (lf 15503777959) (lf 8560136018197622521894) (lf 15503777959) (lf 15503777959)) (lf 734172510832263184)) (node (node (lf 12550627467) (lf 123158724870184) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 122609103142986) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105577) (lf 846777890921480248) (lf 2105577) (lf 2105577)) (lf 119857706909736))) (node (node (node (lf 1089541) (lf 119860459233370) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 13691224128) (lf 3825541159) (lf 3825541159)) (node (lf 1810643) (lf 74774039166984) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 11476885643) (lf 83571205537816) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 1044957718224109576) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 97861903990804) (lf 778319) (lf 778319)) (lf 3342673)) (node (node (lf 10182836931263069331460) (lf 85770228989980) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685099164) (lf 1044957720505810986) (lf 12685099164) (lf 12685099164)) (node (lf 7181262891) (lf 828755795830571050) (lf 7181262891) (lf 7181262891)) (lf 107212584583192)) (node (node (lf 121508719763613) (lf 1080983764853276712) (lf 121508719763613) (lf 121508719763613)) (node (lf 127556839309448) (lf 127558314950744) (lf 127556839309448) (lf 127556839309448)) (node (lf 14020102025499227553884) (lf 101162318168120) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 95668451377198))) (node (node (node (lf 4764803079) (lf 1008926176385433690) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422562) (lf 117661166960726) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553951430) (lf 7305676342096147333132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375405)) (node (node (lf 918813498284261508) (lf 112160387104792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772813353) (lf 105012756414476) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752589668512) (lf 107757508788244) (lf 140752589668512) (lf 140752589668512)) (lf 3490145)) (node (node (lf 31337759301653) (lf 8855401011470265925660) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568800) (lf 891817741928415288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194287) (lf 8560199070791429079082) (lf 16175194287) (lf 16175194287)) (lf 783715955829489692)) (node (node (lf 1319055) (lf 117653516058676) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 846751500763037704) (lf 129207314768011) (lf 129207314768011)) (node (lf 2056431) (lf 7748542341442337062972) (lf 2056431) (lf 2056431)) (lf 981884785264377910))) (node (node (node (lf 22541666230281) (lf 112159850135568) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452175) (lf 1008926176989413466) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825607806998102042) (lf 8560117989505461846028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506491)) (node (node (lf 11745222791) (lf 7896134288639582126104) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 14965932052) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 765703203366191142) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 87971199107208) (lf 112162400288808) (lf 87971199107208) (lf 87971199107208)) (node (lf 13490495621) (lf 1004411581708681284) (lf 13490495621) (lf 13490495621)) (node (lf 17248952553) (lf 8560136024794692288562) (lf 17248952553) (lf 17248952553)) (lf 1008913529384468508)) (node (node (lf 6509830173) (lf 131955086458932) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 7231889363602151653384) (lf 44535523139655) (lf 44535523139655)) (node (lf 8657838145) (lf 107758045757508) (lf 8657838145) (lf 8657838145)) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 113263121031246) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1080973874214862906) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890756624) (lf 846751503984590856) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3522833)) (node (node (lf 1812045835) (lf 8264843990133075312664) (lf 1812045835) (lf 1812045835)) (node (lf 102266796662946) (lf 860280996443275272) (lf 102266796662946) (lf 102266796662946)) (node (lf 14832853197) (lf 945832894810177548) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 12013723795) (lf 963856087936040988) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 122606687453222) (lf 8389107771) (lf 8389107771)) (node (lf 1621357445551800420) (lf 882796791798988838) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 89619861864464)) (node (node (lf 1286173) (lf 117661435084840) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1044957722653294666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140753999036600) (lf 882806687940509752) (lf 140753999036600) (lf 140753999036600)) (lf 10939760680))) (node (node (node (lf 4630585349) (lf 131955087138928) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 119860459274330) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 828739301008375820) (lf 1761367) (lf 1761367)) (lf 3473695)) (node (node (lf 15944059559947) (lf 109961363750936) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 1004393985764278284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 846777889042399252) (lf 1827023) (lf 1827023)) (lf 3539287)) (node (node (lf 5838921751) (lf 981894680399265820) (lf 5838921751) (lf 5838921751)) (node (lf 1548444) (lf 1004403883919212594) (lf 1548444) (lf 1548444)) (node (lf 16846250155) (lf 7453331375972059414570) (lf 16846250155) (lf 16846250155)) (lf 109962102767640)) (node (node (lf 990895282853224602) (lf 131949717749800) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12175328519692063694914) (lf 122610311331932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 14020088513050138345532) (lf 7305793462074738245692) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 13423370292))) (node (node (node (lf 10134560903) (lf 1080987066810892384) (lf 10134560903) (lf 10134560903)) (node (lf 499755) (lf 1080987069293920352) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 8560054939110678544396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440943)) (node (node (lf 1171471) (lf 927851484602286104) (lf 1171471) (lf 1171471)) (node (lf 31339772715033) (lf 105012756578316) (lf 31339772715033) (lf 31339772715033)) (node (lf 843843) (lf 7248412692) (lf 843843) (lf 843843)) (lf 3309923)) (node (node (lf 48929945329673) (lf 100059182432296) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 1004418177973239864) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 945849387484594218) (lf 16040911023) (lf 16040911023)) (lf 837759151358033948)) (node (node (lf 1269903) (lf 8322023476) (lf 1269903) (lf 1269903)) (node (lf 8634058123378647646346) (lf 6789149491433807593480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023647) (lf 945859281344397372) (lf 2023647) (lf 2023647)) (lf 1080971125167358006))) (node (node (node (lf 9740061028098481635332) (lf 981894679593959440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384971407) (lf 131955086557296) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407790235) (lf 7748479264659274694668) (lf 138003407790235) (lf 138003407790235)) (lf 3408193)) (node (node (lf 44531361882121) (lf 8265123213309972791320) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 127558314950676) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 6936804525309719674918) (lf 7986815079) (lf 7986815079)) (lf 3375485)) (node (node (lf 101165808427144) (lf 13422297128) (lf 101165808427144) (lf 101165808427144)) (node (lf 47834057990151) (lf 122608700555332) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 7748515314347014651954) (lf 7718199347) (lf 7718199347)) (lf 95668450738216)) (node (node (lf 4362346513) (lf 1080981565829988404) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929465358) (lf 8117333079141820743688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3162371) (lf 108858899562566) (lf 3162371) (lf 3162371)) (lf 13691543616)))) (node (node (node (node (lf 1335431) (lf 123158725419104) (lf 1335431) (lf 1335431)) (node (lf 10847144912192706764806) (lf 119860189937728) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470404365078690807826) (lf 882780301003620360) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3293461)) (node (node (lf 5033385995) (lf 83567179005976) (lf 5033385995) (lf 5033385995)) (node (lf 3825639475) (lf 1004406080123928584) (lf 3825639475) (lf 3825639475)) (node (lf 15101304989) (lf 846767993437601812) (lf 15101304989) (lf 15101304989)) (lf 3457359)) (node (node (lf 14161436819) (lf 918834390011133980) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 1004410480452206634) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621357445551783976) (lf 909818391442309158) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 112161125957648)) (node (node (lf 85837127537679366701088780) (lf 13691224104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514274869385) (lf 122610311200848) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255332443) (lf 891813887195267128) (lf 8255332443) (lf 8255332443)) (lf 109962841055278))) (node (node (node (lf 172037) (lf 1008919577168183374) (lf 172037) (lf 172037)) (node (lf 57728185999369) (lf 963883583377424462) (lf 57728185999369) (lf 57728185999369)) (node (lf 65426915254343) (lf 6272640659568023879692) (lf 65426915254343) (lf 65426915254343)) (lf 3195173)) (node (node (lf 86321394720907) (lf 1008889885857579032) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 1004403881369075724) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555735073) (lf 891816085010481172) (lf 53332555735073) (lf 53332555735073)) (lf 3490139)) (node (node (lf 14429659287) (lf 927853683893977116) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1004413779524010034) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 8560136020396645777450) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 963859940656201752)) (node (node (lf 270363) (lf 100059853537332) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 6272523563778688778248) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007727) (lf 882808888305942588) (lf 1007727) (lf 1007727)) (lf 123156241842228))) (node (node (node (lf 13355835527) (lf 131952335093872) (lf 13355835527) (lf 13355835527)) (node (lf 499725) (lf 981897982155374670) (lf 499725) (lf 499725)) (node (lf 189122443157528) (lf 801717704855011340) (lf 189122443157528) (lf 189122443157528)) (lf 3424565)) (node (node (lf 5301723143) (lf 1080973871933161496) (lf 5301723143) (lf 5301723143)) (node (lf 35737953443865) (lf 105015306240020) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 6936741474914936373286) (lf 1892547) (lf 1892547)) (lf 3342697)) (node (node (lf 84626873552489231146975240) (lf 113254932578344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 1004410481660166204) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 7305739413381651562546) (lf 62129722695761) (lf 62129722695761)) (lf 112161126055964)) (node (node (lf 1564823) (lf 119860189937716) (lf 1564823) (lf 1564823)) (node (lf 121509793849485) (lf 7453232278088559411208) (lf 121509793849485) (lf 121509793849485)) (node (lf 1827007) (lf 103361341423676) (lf 1827007) (lf 1827007)) (lf 107214866481210))) (node (node (node (lf 110510650499207) (lf 927853683088670736) (lf 110510650499207) (lf 110510650499207)) (node (lf 1966254) (lf 8265123242996786741326) (lf 1966254) (lf 1966254)) (node (lf 9224371956933029609626) (lf 846753703007846412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522881)) (node (node (lf 79724190736521) (lf 85766202261532) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029082) (lf 1004400584578973734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040927463) (lf 8117396146029278461990) (lf 16040927463) (lf 16040927463)) (lf 3506557)) (node (node (lf 6107389979) (lf 119852807749672) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 122608700719172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023639) (lf 97863783284786) (lf 2023639) (lf 2023639)) (lf 102265520603176)) (node (node (lf 10805813393) (lf 123153624596532) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 7748434226463977652232) (lf 131405532717199) (lf 131405532717199)) (node (lf 3260675) (lf 7248478288) (lf 3260675) (lf 3260675)) (lf 117660831105088))))) (node (node (node (node (node (lf 90119) (lf 131952334995520) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 963880283634581558) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 8560117987306438590472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3260681)) (node (node (lf 684626317392527492) (lf 8265105194513416765456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 8855446081551400173658) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 8560181039900245147660) (lf 68725718605853) (lf 68725718605853)) (lf 3260741)) (node (node (lf 10805715085) (lf 981870486713860124) (lf 10805715085) (lf 10805715085)) (node (lf 4362575931) (lf 1004413778718703654) (lf 4362575931) (lf 4362575931)) (node (lf 16040911015) (lf 846767994779959334) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 14698127515) (lf 113263120072744) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497927) (lf 1004423676470984774) (lf 118210990497927) (lf 118210990497927)) (node (lf 2023657) (lf 7305757431078695960632) (lf 2023657) (lf 2023657)) (lf 113260637044776))) (node (node (node (lf 1335443) (lf 113263389466702) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 117661435084864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 74774039101448) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 13624254603) (lf 981868287690604568) (lf 13624254603) (lf 13624254603)) (node (lf 3825639445) (lf 1004418174752014344) (lf 3825639445) (lf 3825639445)) (node (lf 794719) (lf 93463857414164) (lf 794719) (lf 794719)) (lf 3244369)) (node (node (lf 10182728842672787832836) (lf 109961632284700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389107765) (lf 105014769680426) (lf 8389107765) (lf 8389107765)) (node (lf 1925227) (lf 8560280133385698639910) (lf 1925227) (lf 1925227)) (lf 734172511369134104)) (node (node (lf 121506572230797) (lf 1080981565829988392) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044945627757707400) (lf 1044957723190165586) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138004414546106) (lf 101160975990840) (lf 138004414546106) (lf 138004414546106)) (lf 1008901984982138926))) (node (node (node (lf 13221601413) (lf 1080981571400237142) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 981902379933450326) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215052822) (lf 6789167508031340363788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326247)) (node (node (lf 112710479093893) (lf 918834389742698520) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 1004411577950584844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 990895278289027092) (lf 123709958095008) (lf 123709958095008)) (lf 3408225)) (node (node (lf 14429905047) (lf 112160656031772) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 105015306715186) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194347) (lf 882798992701292586) (lf 16175194347) (lf 16175194347)) (lf 1080971123154092056)) (node (node (lf 86441664369572614215221262) (lf 13422297140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206375243915) (lf 630578719991365640) (lf 129206375243915) (lf 129206375243915)) (node (lf 2105567) (lf 8560181066288524214332) (lf 2105567) (lf 2105567)) (lf 109964250497078))) (node (node (node (lf 13745036271623) (lf 109960826781712) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 1008923977966157910) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104575551798932480008470554) (lf 7453313345080875483148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3359035)) (node (node (lf 13892722831) (lf 1008918476918358040) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550600218) (lf 122608700391444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 765703202024013862) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 101715094462601) (lf 8321925160) (lf 101715094462601) (lf 101715094462601)) (node (lf 1459221259480481796) (lf 1044938474622804028) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323209296) (lf 828760195219259442) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 981874339434151964)) (node (node (lf 2214830105) (lf 117661435084852) (lf 2214830105) (lf 2214830105)) (node (lf 990904631520952460) (lf 747672312182259720) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8658067521) (lf 1044938474891575356) (lf 8658067521) (lf 8658067521)) (lf 963877535123947578)))) (node (node (node (node (lf 1106053) (lf 13691846819) (lf 1106053) (lf 1106053)) (node (lf 827433) (lf 109963645550650) (lf 827433) (lf 827433)) (node (lf 62128917192721) (lf 846751502642413576) (lf 62128917192721) (lf 62128917192721)) (lf 3375377)) (node (node (lf 900803498022609030) (lf 900805697581842456) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 63225878454323) (lf 127558314950719) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101305051) (lf 76971720179724) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 3422724115) (lf 85766202359836) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 1004423674323501094) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266164902) (lf 846767996659007526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89619861667856)) (node (node (lf 14698111115) (lf 131954818023464) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 1004418179181199434) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105529) (lf 8560136028093227171896) (lf 2105529) (lf 2105529)) (lf 123156241842216))) (node (node (node (lf 872488965) (lf 123158993854560) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 131949717749824) (lf 2751782921) (lf 2751782921)) (node (lf 1728709) (lf 8560280116893024223240) (lf 1728709) (lf 1728709)) (lf 3522845)) (node (node (lf 13624500363) (lf 918829991696121880) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 105012488142856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 945853783786012692) (lf 1843423) (lf 1843423)) (lf 3162451)) (node (node (lf 3691192343) (lf 112163609083932) (lf 3691192343) (lf 3691192343)) (node (lf 1548474) (lf 105014769844266) (lf 1548474) (lf 1548474)) (node (lf 16040943819) (lf 828755797172748330) (lf 16040943819) (lf 16040943819)) (lf 878297595049787416)) (node (node (lf 121508719730829) (lf 119855089664040) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 12818677848) (lf 1663051) (lf 1663051)) (node (lf 14020102025499227553852) (lf 1044936275599753272) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 102265520603188))) (node (node (node (lf 4764852231) (lf 1080983768276009050) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981793255562) (lf 1008926176720978010) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999917328870719638) (lf 765688907835981836) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391789)) (node (node (lf 918820095555379338) (lf 963853888912883736) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772813337) (lf 122604942458892) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 1044946171204288532) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 48929945346069) (lf 8265123215508996046876) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 1004411580903374904) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 909820590465564714) (lf 16040943823) (lf 16040943823)) (lf 107212853116956)) (node (node (lf 1564833) (lf 119852807749684) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 74772159561736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2056415) (lf 8117477222917199183932) (lf 2056415) (lf 2056415)) (lf 981891933365026870))) (node (node (node (lf 79790579942186610048679940) (lf 112159850233872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 119860458651738) (lf 16040452267) (lf 16040452267)) (node (lf 138003542139083) (lf 828739304498331660) (lf 138003542139083) (lf 138003542139083)) (lf 3522875)) (node (node (lf 13892706439) (lf 8043708241229526974488) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 122609640030228) (lf 138001394393259) (lf 138001394393259)) (node (lf 893029) (lf 7305712385186817523750) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 101165808427158) (lf 109963645501480) (lf 101165808427158) (lf 101165808427158)) (node (lf 13758931077) (lf 1004413780731969604) (lf 13758931077) (lf 13758931077)) (node (lf 140753663541480) (lf 846774593728774194) (lf 140753663541480) (lf 140753663541480)) (lf 1080953531236483100)) (node (node (lf 2214797329) (lf 13691224116) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806795) (lf 7305676339897124077576) (lf 61028331806795) (lf 61028331806795)) (node (lf 2105585) (lf 1044942872669454404) (lf 2105585) (lf 2105585)) (lf 102265521143866)))) (node (node (node (node (lf 1597573) (lf 117661167280214) (lf 1597573) (lf 1597573)) (node (lf 30239321546759) (lf 13691846720) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 2885787659) (lf 702645113075236888) (lf 2885787659) (lf 2885787659)) (node (lf 100067571941522) (lf 1004400582565707784) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853149) (lf 76973062422540) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 14161207443) (lf 981870486713958428) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 1004403883382341674) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 882796793678037030) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 107212047908880)) (node (node (lf 51129237020685) (lf 119860458373160) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 122609103372362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056315) (lf 8560172056890246201400) (lf 2056315) (lf 2056315)) (lf 837765199141748782))) (node (node (node (lf 1409392645) (lf 13691805820) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 123158994157664) (lf 3825541129) (lf 3825541129)) (node (lf 48934106587207) (lf 846753699786293260) (lf 48934106587207) (lf 48934106587207)) (lf 3490079)) (node (node (lf 15944059559941) (lf 112160387006488) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 1004396184787566604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 101160438923284) (lf 1843297) (lf 1843297)) (lf 3277145)) (node (node (lf 10268893331) (lf 1008916278163537948) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 860290894866645042) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 846770193803214890) (lf 15772246187) (lf 15772246187)) (lf 112161126023192)) (node (node (lf 8117414157133615939724) (lf 112163609231406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175256455500754599946) (lf 127558314983528) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 14020102025498287898684) (lf 882808886426894396) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 13691805748))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 352269) (lf 123158725099616) (lf 352269) (lf 352269)) (node (lf 53332287348761) (lf 765688909715030028) (lf 53332287348761) (lf 53332287348761)) (lf 3457327)) (node (node (lf 3154255887) (lf 963880281621315608) (lf 3154255887) (lf 3154255887)) (node (lf 35737953542185) (lf 122604942622732) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 120952453791764) (lf 942187) (lf 942187)) (lf 3178857)) (node (node (lf 48932092846101) (lf 4295393320) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 105015709204536) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 93465736839210) (lf 16040714415) (lf 16040714415)) (lf 89620667170844)) (node (node (lf 1564827) (lf 13691846708) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 6936723444023752441864) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023615) (lf 103359999246396) (lf 2023615) (lf 2023615)) (lf 100066497888310))) (node (node (node (lf 9740061028098951421958) (lf 1008916277358231568) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8781505959233624260750) (lf 8043744299713359953998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 846753701665669132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440961)) (node (node (lf 10035172900632860393480) (lf 8855419023669752184856) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260044443) (lf 14966161428) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 7231952430489609371686) (lf 7047274567) (lf 7047274567)) (lf 3391869)) (node (node (lf 1269787) (lf 13690732584) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 1004423676336767044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023543) (lf 882803390747803698) (lf 2023543) (lf 2023543)) (lf 10939170856)) (node (node (lf 6509830161) (lf 117656066375732) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 8560054936911655288840) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3187075) (lf 1044943972449714246) (lf 3187075) (lf 3187075)) (lf 13691805760)))) (node (node (node (node (lf 1597575) (lf 123158725681248) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 123158724870208) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 891787500258377736) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3326229)) (node (node (lf 5033517067) (lf 109961363652632) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 1004410478170505224) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890863261) (lf 91264834125844) (lf 123709890863261) (lf 123709890863261)) (lf 3490127)) (node (node (lf 945853788618670227) (lf 837755296893321244) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362575901) (lf 891817740988891178) (lf 4362575901) (lf 4362575901)) (node (lf 16175145191) (lf 91265371340838) (lf 16175145191) (lf 16175145191)) (lf 112163273441296)) (node (node (lf 85837127663781805736280084) (lf 1008919572671741992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595147913) (lf 127558314950736) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255135803) (lf 891813888537444408) (lf 8255135803) (lf 8255135803)) (lf 109964250431534))) (node (node (node (lf 4630683653) (lf 1008919579315667022) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 981897981886939214) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106488855) (lf 6789149493632830849036) (lf 48934106488855) (lf 48934106488855)) (lf 3260709)) (node (node (lf 112709673787531) (lf 1080947480969248792) (lf 112709673787531) (lf 112709673787531)) (node (lf 7010591510958326464662) (lf 860290892316508172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 909830483788398612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3277149)) (node (node (lf 12282159251) (lf 963882480913006620) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1004418177570586674) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 846770195682263082) (lf 1957999) (lf 1957999)) (lf 963877532842246168)) (node (node (lf 270359) (lf 1008906378532012084) (lf 270359) (lf 270359)) (node (lf 129206509478091) (lf 6789032397843495747592) (lf 129206509478091) (lf 129206509478091)) (node (lf 115457138689183988937637950) (lf 7453376421863937851452) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 131954482479156))) (node (node (node (lf 11208417415) (lf 131954482577520) (lf 11208417415) (lf 11208417415)) (node (lf 892989) (lf 1008919579919646798) (lf 892989) (lf 892989)) (node (lf 1794139) (lf 7748434228663000907788) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 5301985295) (lf 109961364340760) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 122607492284436) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 7231889380094826070054) (lf 1892515) (lf 1892515)) (lf 3195245)) (node (node (lf 84628054252200188107210772) (lf 117653515960360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 1004411581171810364) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991999184976) (lf 828760193340211250) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 112160655564828)) (node (node (lf 1826967) (lf 123158724870196) (lf 1826967) (lf 1826967)) (node (lf 121509793800333) (lf 747672310303211528) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445859000902036996286) (lf 1044938474623008828) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 109963646361658))) (node (node (node (lf 84122371432581) (lf 963882480107700240) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 8265123247394833252438) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956382669815962) (lf 7305793435686459179020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567)) (node (node (lf 9731956877) (lf 109961632088092) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150619963546) (lf 1004403883113906214) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375)) (lf 3539325)) (node (node (lf 85232590957988797898440714) (lf 123151745286184) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 118211393167559) (lf 1004413780866187334) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023607) (lf 945853784188928050) (lf 2023607) (lf 2023607)) (lf 10939269160)) (node (node (lf 15100813469) (lf 918836590779252790) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998051014) (lf 6936804508817045258248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3326211) (lf 127550597431376) (lf 3326211) (lf 3326211)) (lf 119857706909760))))) (node (node (node (node (node (lf 155655) (lf 131954482479168) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1008916279908368438) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 828737105475076104) (lf 62128917192783) (lf 62128917192783)) (lf 3293449)) (node (node (lf 7379382255801213173892) (lf 8855401004873196158992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32439284441139) (lf 122604673818632) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 891789699281633292) (lf 68725987057693) (lf 68725987057693)) (lf 3293509)) (node (node (lf 10805715081) (lf 1008892084880736284) (lf 10805715081) (lf 10805715081)) (node (lf 35738222026781) (lf 122606687223846) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 846767995316830246) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 12550627475) (lf 117661166649384) (lf 12550627475) (lf 12550627475)) (node (lf 127007083520135) (lf 1044957722384859206) (lf 127007083520135) (lf 127007083520135)) (node (lf 2023609) (lf 7453331383668640809016) (lf 2023609) (lf 2023609)) (lf 117658683621416))) (node (node (node (lf 1597587) (lf 117661435977814) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 123158993305664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 990866690986934280) (lf 981902380672499858) (lf 981902380672499858)) (lf 3391773)) (node (node (lf 11476787339) (lf 1008889885857480728) (lf 11476787339) (lf 11476787339)) (node (lf 4094074901) (lf 122604674023432) (lf 4094074901) (lf 4094074901)) (node (lf 778331) (lf 828760191729549332) (lf 778331) (lf 778331)) (lf 3260753)) (node (node (lf 10182836929063844724740) (lf 112160655540252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570810909) (lf 122606955724842) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742795) (lf 1044926380263669798) (lf 7315742795) (lf 7315742795)) (lf 878287699444989976)) (node (node (lf 103914654638221) (lf 117656066375720) (lf 103914654638221) (lf 103914654638221)) (node (lf 1044945627757707400) (lf 122609640243282) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 70926889492573) (lf 990893079265935416) (lf 70926889492573) (lf 70926889492573)) (lf 1080959579020197934))) (node (node (node (lf 1105927) (lf 117660831416406) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 1008923977697722454) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 6936741460621285212172) (lf 135804116164807) (lf 135804116164807)) (lf 3424553)) (node (node (lf 702640716170477700) (lf 918836588765986840) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 1004413776973873164) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 1044938474622779412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440993)) (node (node (lf 1253401) (lf 7896134290838605381660) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241696) (lf 1004406083345154104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 8560181056392919564330) (lf 16175194343) (lf 16175194343)) (lf 107212585271320)) (node (node (lf 1319067) (lf 13690732596) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 630578721870413832) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105535) (lf 891816087560699964) (lf 2105535) (lf 2105535)) (lf 112163273752630))) (node (node (node (lf 22541129293831) (lf 1008885487810969616) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594819598) (lf 1080981572004216918) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 828739302619283468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391803)) (node (node (lf 11745222795) (lf 1080976070956417048) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648939) (lf 122608834625556) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 8117333095634495160358) (lf 7047258181) (lf 7047258181)) (lf 3506545)) (node (node (lf 101715631349897) (lf 100059853537320) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459221259480481796) (lf 1044957721713770556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132188991568) (lf 846774592386596914) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 981891931620196380)) (node (node (lf 2214830097) (lf 119860458373172) (lf 2214830097) (lf 2214830097)) (node (lf 120960037978252) (lf 6789167505832317108232) (lf 120960037978252) (lf 120960037978252)) (node (lf 8657969249) (lf 891820485607211076) (lf 8657969249) (lf 8657969249)) (lf 981886984287633466)))) (node (node (node (node (lf 1138821) (lf 13691846851) (lf 1138821) (lf 1138821)) (node (lf 1315106070263562244) (lf 102262903406650) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1513262256791076880) (lf 8117414143935113560072) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3457297)) (node (node (lf 900803498022609028) (lf 918820096091324440) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11289920813158069854226) (lf 122604673466376) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709890977997) (lf 1044912086343876620) (lf 123709890977997) (lf 123709890977997)) (lf 3227975)) (node (node (lf 5570207763) (lf 109961632186396) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 1044957720237375526) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 7305793449980110340134) (lf 1908841) (lf 1908841)) (lf 783715955024183312)) (node (node (lf 14698373275) (lf 13422788648) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 122609103208522) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908921) (lf 846777892263657528) (lf 1908921) (lf 1908921)) (lf 131952334995496))) (node (node (node (lf 1409359877) (lf 123158994116704) (lf 1409359877) (lf 1409359877)) (node (lf 7046766631) (lf 113263389507662) (lf 7046766631) (lf 7046766631)) (node (lf 1810629) (lf 1044909887589253128) (lf 1810629) (lf 1810629)) (lf 3359007)) (node (node (lf 7453250302387237781643) (lf 819738698689445912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 122604941901836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1044932977064558612) (lf 1827035) (lf 1827035)) (lf 3424599)) (node (node (lf 5838675991) (lf 927851484870721564) (lf 5838675991) (lf 5838675991)) (node (lf 12685099164) (lf 122606955888682) (lf 12685099164) (lf 12685099164)) (node (lf 16040943787) (lf 7231970447087142141994) (lf 16040943787) (lf 16040943787)) (lf 107212584681496)) (node (node (lf 846764701413228684) (lf 1080987063388209192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979639883) (lf 14966161496) (lf 58829979639883) (lf 58829979639883)) (node (lf 14020102025499227422780) (lf 101162318233656) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 13086752820))) (node (node (node (lf 4765048839) (lf 119857707188314) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1080983770759037018) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951382) (lf 7748398199865981878284) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457325)) (node (node (lf 918820095354028164) (lf 1008889885857677336) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558569) (lf 1004423672578670604) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 5906235412) (lf 876647) (lf 876647)) (lf 3539297)) (node (node (lf 48930482233365) (lf 109962840096808) (lf 48930482233365) (lf 48930482233365)) (node (lf 581699) (lf 1004413779926663224) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 1044928579018293290) (lf 16040943791) (lf 16040943791)) (lf 819744752848519196)) (node (node (lf 1826977) (lf 123151745286196) (lf 1826977) (lf 1826977)) (node (lf 8043708269824413548682) (lf 74774038609928) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056383) (lf 8560199080687033729084) (lf 2056383) (lf 2056383)) (lf 1008906383028650038))) (node (node (node (lf 9739988966106397196292) (lf 112163608985616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419407) (lf 1080987069562355808) (lf 11745419407) (lf 11745419407)) (node (lf 121510733373595) (lf 7305757406889440149516) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 13892968591) (lf 8265105198911463276568) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393243) (lf 14965997588) (lf 138001394393243) (lf 138001394393243)) (node (lf 827461) (lf 801731998506172454) (lf 827461) (lf 827461)) (lf 3187075)) (node (node (lf 101165338640520) (lf 112162668757032) (lf 101165338640520) (lf 101165338640520)) (node (lf 918844288368394372) (lf 122608700489796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986896979) (lf 7305793456577180106802) (lf 7986896979) (lf 7986896979)) (lf 89620667662364)) (node (node (lf 4362346521) (lf 963883575726948404) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139599) (lf 7453250292487068925960) (lf 44535523139599) (lf 44535523139599)) (node (lf 2105569) (lf 107759387934788) (lf 2105569) (lf 2105569)) (lf 13423108160)))) (node (node (node (node (lf 1138823) (lf 117661167542358) (lf 1138823) (lf 1138823)) (node (lf 10846928735012546469894) (lf 113263120072768) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 63228026216531) (lf 7453367386077380771848) (lf 63228026216531) (lf 63228026216531)) (lf 3195157)) (node (node (lf 5033271307) (lf 83566373699608) (lf 5033271307) (lf 5033271307)) (node (lf 102266595197074) (lf 860288693024784392) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733389981) (lf 990868891083964428) (lf 121510733389981) (lf 121510733389981)) (lf 3244363)) (node (node (lf 12013756563) (lf 1008892084880834588) (lf 12013756563) (lf 12013756563)) (node (lf 4362575925) (lf 1004406082405629994) (lf 4362575925) (lf 4362575925)) (node (lf 1621353597059760168) (lf 891803991053746214) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 109962102702096)) (node (node (lf 51131384569877) (lf 123158993305640) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 122609640030288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389615707) (lf 882806689282687032) (lf 8389615707) (lf 8389615707)) (lf 95668450885678))) (node (node (node (lf 106501) (lf 963883583041880142) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 131955087179888) (lf 7046897705) (lf 7046897705)) (node (lf 65426915254355) (lf 891789696731086860) (lf 65426915254355) (lf 65426915254355)) (lf 3522847)) (node (node (lf 1946296333) (lf 963853888912785432) (lf 1946296333) (lf 1946296333)) (node (lf 101717107859607) (lf 1004400582834143244) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800657) (lf 101162317971476) (lf 53332555800657) (lf 53332555800657)) (lf 3359067)) (node (node (lf 10268893319) (lf 1080973872201596956) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 1004410480989077554) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 846770194340085802) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 112163273506840)) (node (node (lf 990895282651873420) (lf 1008916279371497518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12175328513094792527882) (lf 630578715964833800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1056891) (lf 7748515319844572790844) (lf 1056891) (lf 1056891)) (lf 117660831105076))) (node (node (node (lf 13355786375) (lf 123156242071648) (lf 13355786375) (lf 13355786375)) (node (lf 892971) (lf 131954818121840) (lf 892971) (lf 892971)) (node (lf 189122443157590) (lf 6789203536828359393292) (lf 189122443157590) (lf 189122443157590)) (lf 3162419)) (node (node (lf 5301739535) (lf 981894680130830360) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542169) (lf 122606686879764) (lf 35737953542169) (lf 35737953542169)) (node (lf 13060808272824844976194) (lf 7248478228) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3211625)) (node (node (lf 48932092911641) (lf 13422198824) (lf 48932092911641) (lf 48932092911641)) (node (lf 1630403) (lf 122607895248952) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 8560280135584721895466) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212853215260)) (node (node (lf 1826971) (lf 113263120072756) (lf 1826971) (lf 1826971)) (node (lf 121509793849541) (lf 7231871349203642138632) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958111) (lf 990895278289190972) (lf 1958111) (lf 1958111)) (lf 107214598537270))) (node (node (node (lf 9740061028098951421956) (lf 1080973871396290576) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174669969) (lf 8265105228598277226574) (lf 16174669969) (lf 16174669969)) (node (lf 8191345281055680184474) (lf 8117414146134136815628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473729)) (node (node (lf 10035389081661512728588) (lf 981868289972715544) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7010609527555859234970) (lf 860280998456541222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 828753596270444582) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 3959660571) (lf 113254932676648) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512300269574) (lf 1044957722250641476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986667575) (lf 8560181060790966075442) (lf 7986667575) (lf 7986667575)) (lf 13086654504)) (node (node (lf 6510092321) (lf 1008926169741606964) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 765686710691774472) (lf 131405532717255) (lf 131405532717255)) (node (lf 3219847) (lf 1044946171472969802) (lf 3219847) (lf 3219847)) (lf 113260637044800)))) (node (node (node (node (lf 1204363) (lf 131954818441328) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 131954818023488) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 909801898767892488) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3375385)) (node (node (lf 9597722763) (lf 112160386908184) (lf 9597722763) (lf 9597722763)) (node (lf 4094074931) (lf 1004411577682149384) (lf 4094074931) (lf 4094074931)) (node (lf 14832738461) (lf 1044926379994693652) (lf 14832738461) (lf 14832738461)) (lf 3539279)) (node (node (lf 15944596496403) (lf 900822190524940316) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389140541) (lf 1004411579963850794) (lf 8389140541) (lf 8389140541)) (node (lf 15638257865) (lf 1044926379995037734) (lf 15638257865) (lf 15638257865)) (lf 963877532305375248)) (node (node (lf 85837127663781805736280076) (lf 113258019799080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595131529) (lf 12818677840) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250203) (lf 909828285704781880) (lf 16846250203) (lf 16846250203)) (lf 112161864310830))) (node (node (node (lf 565253) (lf 113260637421646) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1008919579651211342) (lf 1400875) (lf 1400875)) (node (lf 65426915254295) (lf 7305658327697637818380) (lf 65426915254295) (lf 65426915254295)) (lf 3309861)) (node (node (lf 86321394720901) (lf 83571205636120) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925158) (lf 1004406080392364044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 103359462211604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293533)) (node (node (lf 14429642899) (lf 981896879422521372) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 122607492595762) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 7305793452179133595690) (lf 7584211023) (lf 7584211023)) (lf 981891931351760920)) (node (node (lf 270351) (lf 102258876825652) (lf 270351) (lf 270351)) (node (lf 113813212455051) (lf 6936606350433440595976) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105595) (lf 891816085681651772) (lf 2105595) (lf 2105595)) (lf 13087244340))) (node (node (node (lf 13355901063) (lf 684626310882066448) (lf 13355901063) (lf 13355901063)) (node (lf 892941) (lf 1080977173957705806) (lf 892941) (lf 892941)) (node (lf 51133398278219) (lf 6936804511016068513804) (lf 51133398278219) (lf 51133398278219)) (lf 3408183)) (node (node (lf 9731956875) (lf 927853683625541656) (lf 9731956875) (lf 9731956875)) (node (lf 12416630936) (lf 122607894986772) (lf 12416630936) (lf 12416630936)) (node (lf 1925315) (lf 7305676356389798494246) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 84628054252196339615170568) (lf 119852807651368) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 178127595151426) (lf 122608163684412) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323242088) (lf 7748461271151486107698) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 112163273539612)) (node (node (lf 1564815) (lf 131954818023476) (lf 1564815) (lf 1564815)) (node (lf 120960038027460) (lf 747672310840082440) (lf 120960038027460) (lf 120960038027460)) (node (lf 2105473) (lf 103361341489212) (lf 2105473) (lf 2105473)) (lf 112162669617210))) (node (node (node (lf 110510650499205) (lf 1008918476381487120) (lf 110510650499205) (lf 110510650499205)) (node (lf 16107552912) (lf 8855419057754612645974) (lf 16107552912) (lf 16107552912)) (node (lf 1810525) (lf 882782498147827724) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 9731956873) (lf 112160655343644) (lf 9731956873) (lf 9731956873)) (node (lf 9224227823600260169882) (lf 1004406082137194534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 828753598149492774) (lf 15638257863) (lf 15638257863)) (lf 3359103)) (node (node (lf 10537361555) (lf 131948912050216) (lf 10537361555) (lf 10537361555)) (node (lf 127007486189767) (lf 122608834707526) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781975) (lf 8560235103986494619698) (lf 16577781975) (lf 16577781975)) (lf 13423108136)) (node (node (lf 10805780625) (lf 109963377115190) (lf 10805780625) (lf 10805780625)) (node (lf 999912930287337614) (lf 828737103596027912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 3350935) (lf 1044956066809086040) (lf 3350935) (lf 3350935)) (lf 119859854393408))))))
set_option maxRecDepth 524288 in
private def p23713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdde1a7837686f30d3c1bc441b86a6106a232c4a708c911a6253846887e712ac1f946258cfa189233dc67d0cf519b633e866c8c2719f430941c58d9a0712315c6cd0c551a76366869c8cdf1b3435d46118d9a1842311c6cd0c45002e337800a8c8319bc320460b8cde182a304c66f0c111afe36086be8d531b0435446df8dca1b8a34dc6e50d35195637286548c9f1b94327465b8dda196a357c6ed0d5d1b4e37b86f48d731bdc35c46678dee199a326c6f70c9918d638086348bfb1c042fe46b78e021ada34cc7010d31199638086648cbb1c0432e46bd8dbe1af235ac6df0d6905f6375817c8d4b1bac35246978dd61a5a351c6f10d45135e37784d68be71bbc2f946ad8dde1ab22dec7070b791b4638185bc8c6f1c142de46358dfe16f226bc6d109ad18ce36984d6838b18d40e2462f8c660712312c637038917f631781c482fb18940be400b8bfa002a2fdc5fb001517e62fc800a8be717cc0054eb783d6129425f86c50dee1bd42cc85ae9d6b0f9c1e942e3866e0b8a172c33705c911ae253846a88cf129c23344438952110a222c4a908890fd625583f4876b0d441da43b986a20ee21d9c3510765107e1a9841e897b129425e4eab840e3aaa4ffc1f713fd132e25684ca9d2f081474b4e7f896239fa74ec2071d393ace2f58e469cbb0d6472e43cf86b20f3a727c3591c9d390e19b8e429ca70d647294e3b869e38ea711c3551c4509d61a08274880b12cc2024249840e0922126c2070499092e103824a86df0d541b74475895e11d21eac35907a90f361ac83cc87ff12cc1ff43fd89660ff2201c4b308050afe19f82be85870cfc16142c5867e0b1217fc33d05fd0be619e82f885ef0cf417b4227840a089a111c205044508a61028228849f081c127429584120a52213c35b084d08861028220872b0d5c1ca44538962114a228c4b108a1113e258844e85830cfc160429984120a62149c20905250a5e104829684a3081c128439786ae0e5a1c9c35707250e3e1ab838e87230d5c1c843d186b20f421e9c35907a5112e258844a889b12c42264e0d8a92383223ec4af08f911e6257847888ef12bc23b447b895e11ea262c4ad0989130e25684c2899312b426440eb86ae03aa753c2dd1d4d3a2e1038e8a9c5f12c471741b9841206e2718c33f1c613ac636386218dda1882112c50b044918c631881c49d5f043c1b246478dda191a358c6cd0d61198637686609d5b01640f14eab84d6029c12640eb80c2142c1cb40e781d6039c0144ea989b6007472a4ea7867e15f409c82c093ff12942f584bc918727fc461889d05a225a2461c2db118527fe46489ff05a625ca752c18d01be078a316c67d0c593a7e0fb8e9e898312942604ea38a8e151427142bd867e04e415e4ea184e215a413d4365869a00f40938e7706c93a7e25285eb097a392c7044e9d86b214d427142fb867a0bea74dc015003a021274cc01901093a5e02a82269d2b142428285dc9187230c16788c89d271b64303c6c10c0d3a460ff81709d1f081428082229d1b035413342fd867a0bf2745c535015a093a744c4e70a2d154e2a9854f09c5116621a8458899717c42654e8789ce0d92742cbe71942054c6954e838b9216fc2c94e818bc216ba73fc13b089d0d8e01c83629cfb071c0e8816a8d0f1b043434e7b838e07440b8461b8d82186a73cc56b0ad2177273bc6890c3b19bc30e4e7589b21692707c50b1c1d39ce2a0833b01aa09921a4c5e3066a07dc18f83489ce317941a34e6f869a0d8e27583629cdb0d5c25984b1072d39ae2c485910bb902a613a80a901de0f4232bc6ef0cad39a60ff8e6781ca04220b9c235045a33d20b7c16f039205ca732c11b084d0abe19c82ae9cc700cc1b1806f1cc3180c3404e47866a391a72fc03306c50896102806104e208921e7c0a5079d39760c28181079d396e2588e15005205fc0f1487b881a101c43d4e598ce2194638086509caf07340ef81088dc31b14313c6f70c4d03463708698819b033400780d09cab08141124e53814a0f42707c2051c1d39462a08564880312cc07784009c9f02941e94e4d894a07dc72384bf1c9719e4365c6cd0d95392619c82cf1c8f07dc1a54e4583fe05aa721c59d02f60b8a720c33d0b4215142ee44c7895a126c2634e3f895e0cf42d185dc8373046c14a41b7836e071c0dc4a0185b60b4c5004e3d89d2083a71dc4f9009e0dea71cc0711c6f18ec301c6f10c050d7e1a6835e9c6b010408180ca86cf0d341b34e3383f205b2080c1a70202031a718c583028a0b02349c6930dde19fa717c583028a113a716c1eb038a12f431787010d8538ae0948e298c7a186636f86189c4f071435c86f70c6138962c2858b0bb9388e022836e811f028c063408d811e00340464e21895a132a70fc3590a6a02b41e846d7814609a412646438dae190a200c5550801387602f80288c8b12cc20045ff8bfe191213ec26904f91b8638086e08d171bbc34945f58bea1a2a36bc6ef0da9192637786488d1b1a3434a45f78bee1b5a346c5f70d19386e37786429c331b24307c6e50c1d385e0fd80bf0361385609f81430051384e0a0813d0051384609b81350051383e03082269c1b12bc1dd84009c17199438086f29c130cd41a44e07816e03d2702ca35081a21ba701c05900ba078a1b0c34d06c12ede018803b006e2eda700c1f7068d) (q (ReplayFast.packedGroup 6 0x13d428a468d8d1a0eda7f8c10f024d398601983671cc201c27eac5f50cfe0d9a4a9cfd512a53f26025807293fb00ec0a882351f910a3601f8f2d041d0a2e19e833f051a0a2c4fe4251867a0d0429a80ad04a12ac67f88ab09fef14ac1db4f4b89d23d2c71e4ff5867e0b7a714c10d054238a27f9c5cf03aa10b421784789fe30cfc1a08e8e9fdf00ec15281511c513fb67ad819c9fd705640394fd780ae0e52588c4b714c92bde1a08fd695632ac457b825716212ac67f28ab09fd30e7c7f3c04306dd3f9619e83411fc5242e486890b061224627f1c0a3049138a60938e291c793f8601d81271c52083a7efc4f51d113f7601f83609fb715cc088841c9fb3055409348b9917622e424088be95632c4412f8ab09faf15b413d4fd59faa0b3c16988b09fab225c16889549fa7076c0e6816a9fa30c6c3714fcf866e166431a4f178bd221d60f98f1690e33f3c4388a3f081621d2438c40d080e21c27e7c877148210245294fcd8b3216c27e5c5f11d7d3e5e24085970bc607ac72883271f2d06d606181fb03693f260398fc79c6e083a7e2c049006601cc73083609c3b078c08c8e1c9f87063c2d18478830306040bf8fc180fa01e40144ed19da20d2a171c1770b320b8a7dfc5e3090212fa7dec5ef1c413eee2bb813305613d0619482411e813ee66038153196d3ede20389368dc307ac0bc84830dc212f27dac5390b693ece0a284529d6307c4758489589022252738c5971ce13ec60f881608233046408a81e29f5f10842254f9191d2121c4474f7583de0c6c2f282d7068d3cc619e818303c50f060c283c108f53b3e24f8f2f1f3600a2766c5e70a72165c24085b08ccf04cc2bb8f310ce9193e126854d1ee9192e2aa80ef080516760998f9082f707dc12083050b3a05ec76682e50cce19ca132cecf04c106fe2a0830504820984325864f0ca219dc13281bf1dad396672c82649f5b07dc7664fab81ae079c2048e511c33386407b462f8c5e03da7d4c041018d3e9e210844e9f4b012410d4fa3884a10c27d0c533049d3e7e09181e503393e762cb85b08d371a6c3644f9b82fe06c2721c6651c853e660a284509f2f398c2d74e718bc639c27cac4210b9211e27c9c35b06b211da7c8c577055d3e3e36184be9f1b0eec7c44613816e184a7c5c18903c53a9675280f89f1316fc2e1847b1f0f074c3224f858c5a067a11dc23b0ac93ade2438eb69f0704ec3834f81884238ba7bfc5bb0b613df62fb86809ef739240424f799cc612f27bbc31d1eb93dd629a86449ee7141c1ca4f718406132a7b7c5f109853db61dd84c50986071c2df847a887319bc0bc8597038a10e42334f6b8c4e067a7b4ce0f07513d9e10184c49ecb1abc3634f6384ae34d27b0cc23045e2f727afce8b07bd131e0fe85f1098d3cf60fe849d1e793d76704819f1eb718ac33c4f2d9e5a0d9a7acc21d052200a272dc0bf1cb53cfe0bb8f3e9eaf05fc0c080289e7f0c5479f4f5583c60aec13a462f8c1e18ba7a9c17f03653d461b883f49e9b150406a86c30d92194430786df1ce63d3407b4f4f8a8609927a6c2590ac53d2e28b85f70c753d262d082fc9e8f108423c85c9089d3d1606a85410c253d0e0bb8307033d3bee1908efa9ca3121c2f184be8dcb1b2436f860f0d86194406a85411ca21b9411980f89e4b0c847924f4182ee3cfe2cc82e49e7b17c42644f3b8bca3ce67048f378b623cd636986729e670da41d54f318d5e1112765c1f71d953ac62608eb102c13cbe06281b09e2b17a478a4f2d8c821a22795c6510c193ca61a38ebd02c13c9e70982c29e4b07a42438f1a9e47168c23e4f2184220ac278fc42108f93c762bb813308893c6e2068eca9e33035478bce091da203da78aced91e271ba42b1462d8c5a1bf2626c25f18993c46628825f1aa93c3e24f8ed29e1b072c0ec816a9e1704e41614f098a023c0a783c3691e0b0eec1ef4f0380aa3952738ce71097d3c062a5856c9dff140472a4efd825e058277dc5e51c113be60c2847a9def142c1ca4ef5893a3bce0fe84c49de3074c084446982f212142cb84689ddf08e46124eed88fe1312775c1fd09361312774c0831cd13b9e0fc81b09dcb0eec2004ee384063b8624c84c89dbf0eec76ec18f0b4611ea76dc37d07fd159e1be84030ba211422b0c5670b72158276cc1e91daf17a47044ed584063882769c36907cd3b4630886789d9f193c33b4ecd8bd63822370c6e1033d3b2e2f58e091d93392c25f4ec78c1e03e2706c0e51c193b1636f85649d8705dc0cf4ec1814a033a374c67b0dd13afe10184c89d7b188c33c4ebb897e3ae636586e69d4b1a643064e8d8a023a5a743c59708cd39c62d88e638da61b1272fce1901f1393609c816c8c671a1c3194e4980a2014c0f1461381ee158c30986e89c5b15242014e07802e0212700c5490ad91c1e1be84508e0b035c07c47038dfe0b12380c5e3090e12f2336c66d0d9d1bfe08d82968def129471646f5869a398a054c35901511bc619a8e4c8ddf079c70346ed895e3a92375c0331d0d1b9619d8e8c8dc70cd473846d7869a397a366c5eb1c91040602081008d83081c36b434b866a0d2a132c33b04c912fe25284be86eb0d3c1ba437b869e0dea158c3390561099e19d8266876f0d441db46bb866a38021a3c335068d0d1619a834486870cd41a1467d807a0d8220ec3530839) (ReplayFast.packedGroup 6 0x128c1b1840715050856001821508aa1a5c344861d08fe189425884af15e610c41ad8e651686000c25684af1106048c4fb848513f5220e086862516ee00f41508128842b1a5c10a867e8d2f18945bb835f09d62ed210ac4af08fe189421884b1084e007c579835b1cca2d0c0868b77007a0d340ee84ad0ba612cc5ce84b714ee291c53e83a101d62b0458782c509b2282c1ea8b93076217cc10a89a28c4b000c2eb85c5085e10b45d88ba517562bcc0a98aab208a2e1c21a86250d2e0f645c9856d173a117c53a46978c4a0da42168ba51756000c5798153155641145c38435085e2ec425881cf03ae2b440d88195126118962168ba51756000c5798153155641145c38435085e2ec425684b116222e722dec3db079d0fb602784f906f10d8e2cb85e308aa07c43568353021e053420e80d90ade189436785bd07da3efa0cbc5f90d2e3ff206dc463172640e41ed8b2b176a0964568400395e6411c5bb80031762036c5d283631726117c5da8527007a043c737867f0d121a2c356861d0772403c092809d1686064c0cb8b2b11ee2d9a06dcbb5208e2ddc25884af06b639945a18af3007a04348208e6e8007000c2158ba480072bcc825800900064134344861d024a064c1b18b93013a2cac04b8ad101b6220c0ee84b1039e12cc5d5816b086a01045c380570722020c047504ba09a19fc3458bb506c62e4c29383b908562e948258b9ca09f015c736504d976a411c5bb84eb06bd412e5da904716ee13ac4418419082e412c555904d0cfe0d7a826cbb5208e2ddc27583631726149c1a8868b076e0fac5c380571cda13c426b504b976a411c5bb84eb06c62e4c2938351096212cc01986d70cfe1a2c1db83eb170e03ac58780490be50ece293845f0765411625884b32089412625b83eb14b9411e06d888303ba12c40e784b3085a2e945d5816b086a2e1c822c05707360e4247ac0f104f10d8e5798bb506c62b4481c88f495b72b6c3444363896212bc1ac8363174a39945a1810d09660f3c5da83d916ee13ac821c03d06ce4106344861d207f0a840934363910612bc259836315a20f3c05283d907aa13647a7c4b109662eac5608f4e86c70d8c5795039895e12cc47cc0ad0a6a0f521b1c363176923b62b6889486c723b401a810f06a6036c44181dd039e2eac0b58435170e049447c861907361a141b18b7691db043c06d888303ba12c40e784af096606545d8842f175605b45bb843509d62e1c1b28ac109b20f5400f82dd05420a545a140db81b62eaa22dc017018d036e81c842f16ee40e4441842b15e62e9421a8b870cfa19fc34286b508b6036c81c84b1095e12cc4768b9307b62b045da8ad109b20f5405688f584b22caa476c4b309622ddc1a688830bae17142578b9d0ada2b045da84f109d6149c26b841711da101c47a40db973a175c2e284ad0ada036c472903d880e239a06dc4b311bd036606c80db0be540ee36985aca0732ec425684af1122073c0eb81b3176222e41968bb515e6095c1508b2b05ce2d0a7e2c4b1095e40ca47cc4b1095e12cc1c7839109b2005c1ea48f785ce0caa479c22d1f89224644888f911e6121c47b48f98906121447c48b9895a12bc45c4f4f886a2e1a75cc0dd1e9d22160f58885097d220e81c88829c8f17ac7238e5981ba150c72c4a81896221f425884b311de102452c48ef895a12c45324883910612b42588a65110623bc25884b3173a29fe2038a5891df12c453348879d8a0d2a442ceb90ac9220e47781e10962073c2598b9d14fe22144418a790812292481d88869107078425881cf0966101c2068a3b2076220a442c1e1095a12c40e784b314ee2a042058a47110a40ee041810894ff2e7425684b1096629fc53b8a810816291c44280831e6529fe5ce84b1096629fc5d883dd07b62ed45bb8b9309d640f4203840d1476220c041903b074940f625884b314f210241f58a49110e2e1c041903b81d62aac58780490de929fe25b8baa94eb12b425884af096629f453f840714e923c62f4834491df12b425884b311d623bc81c88f1080e2e7281cc5d70b8a15b2762cec50ced3f460fb85eb0b2e120418d8fd1206f3cd42d750358742022a819c35b1cc940c6155828e958b2b140758ab2a05f015c1c8502d8bc616d2815c08305053ede2d1818f05f93ce62f285971e713bde0308ef6912b3edc49748919122225444950298bda164a813cf7d0a293bc60e38ef0a04b080c7de5023809e0862810c5011e59407e1348e54a03b09545fb501b89fe0e4a80cc4090915405e126901589b23952809c53507a5404617382969ffb025c29383b69f67012c1bc4f2d8566089a59ac4f71f492c6627a851695c30acc14a4adb8c3a049a569c5831f652b061c7839700ae0eaa55ed00315822c6455e8ad320220a7c1508ae095a713bc01f8adb166a0a9c7964abd95a62af2796cf2d1ff940468088ffd89de00fc7fe501189de00fc7964b19867a0cb2560cac11fca2c6412b8b788bfb3bec2fe86709ebb07a47ae500f822215cc20f4ad384ba2b4a806c15300e53ff61a0820f1ffa09e2805c193065540262ff8688a00f004400f80caa00b01247305003867a0cfc1494ffd9fca2ac411681031ff92bde27a804b0a2a01c42058378956317642e38ab115ed400627a855b0a293ffe0388e930a293ff6549825715593fee2ac827a9ff3))) (q (ReplayFast.packedGroup 6 0x1bac26983710a1e0e82480c03b1c56083a476c25715691a5e4808407120d03160628b0a8cb3175c2e284ad09660da44768934818b143c32c80c516021a5c29440c58a1e14a401f84e706ce1a042fb80c5161a19642698111095a12c4259851313fa28ec5238407160d27f621a842b1611031601f84d309ce0d9c344861d0cfe17d432c8111095a12c40e781d7095e11fc4fe8a45148e0dec2418007008e012c5188931024a2a440d880c50186051c04349fd807e134c27383670d12187432c84ad096212bc21a8b0906b6399457d810d084e004400c89fd20862ace22a812313b927f60868125028e054c0458a908cb3134c1b8850f0cb20e82452c01f0022031a32cc659085e2c3232cc8a5160a196426948a589a60dc428788a5085e0e82452c50f09a60dc44fe8ab3114a105a4fec6250741229626983710a1e0e8458684ad039e075c3128ab30362065458384b706d2250234bc42f09a612c40e781d7161a1a5c2168ab303622c240ca843512611a5e3128b05096212bc2178b0d0cb210b4584843508be291232cc4ad09662c1c1f584b706d2297230bc04100862b0a269c50f09a614a22b9c4b109661a5a269c46309a62e4c30b8573170d185e11c84e9054a3fbc00389fc8ae7134c5c981530472073c0ee816b058e12b425788a7114a226c44b8fd11155134e2b98b030cb22b1426984d90d82185a32cc57304be2e222b9c4b3096203ac08890451602143c29484e7007a0d9c34085f7160e15cc5894617963e095c5c444d3a09e2c0c28784d30c2e14a2269c50f0a52134c59c8fc5174a19645c3803b046e13a4107863f0c36118c477c10f1fb1134e8278b031e06134c581805504d22c7c12a8ac511070104375c1030111134e28882a1095a143c5bf8463074210bc5c284b706d227a2088c50f09e213dc27a84d31726413c08885288cb3413c32c411189ee13d42698b93022213c4581861785420a9459c8617170d134e11c84f709ea134c59c81110a1e0a8429444d38b8a174c28785930a22044415384f709ea3f145d28511021e2c3c0a9802f09a613c425884b3110603ac7368b950dd62bfc02380190c022b142f98297012a0b9c57c488396060acc14a80191e591bae27b84f51f8a2e940878b0f02a600bc26984f1096212cc0758e6d172a2bfc02380190c0218242f982970d120b9c3758af91106027431288ee967312c42598baa822313d427b811108c52a7e021841a929b08e410746599606185e02a8f2c8a23143c294411189ea13dc26684d109e212c42578111174a0d6c732842d129a220c213803d021600641b383651cda19fc0a98b03153e2ce432b8bb482232ec427a84f709a213c42878511022214a4087803b02a62e4c8228b031d2e0aac1598b39051e2d7432c861b0252064c19941118a22044474c46038c06185a74cc4f709ea2e4c266850f006208e4107863f0c36181c03980071d3104465d884f509ee1344278850f208a2c0c74b80551e5a0aac59c8111051e196430d8e998a523a2601d8126976b40c474b4b5d828e054c5c9904500862c0c5ae805504b602140818ac48a2313342688883129a043c01e836506ce19fc356841d08aa175c2e284ad0a1e3a242888bb49d1312b44b04bb58ada27e25d8c5d30a1e17142c94bab967203ac57d4ba5896212cc58480eb17012e76020808a972b39b40238072972712c42598a9f01d62a425c3c4b109662d340758afc958b12c42598ac496ef386c3004b67845e08e45484af5814609324a4cb9912922e0a560c103010914a62948af48ae7156c28945298ae6149c2948ac115d115ce00184e90ae62bb4215842d15e22b94577835f0d021a8c5b380f115d6156c25b841296cf13a41af894d04ae2b6434085f71d1208bc56b8b4384d209e22b9c417155e000c2eb85c5095a12bc2b98ae5085e2bc43128ae908be15b4575855b150a12dc5774625895e12cc1ec83ce8ae713a44a68353007e0d9c33f84d70ae62b7434085f715d6156c28a825715b208dc117823915be2b5c3128a8e965f12cc5d38b97171a2e042ad83eb14812b1e55a9039158d2cae75e834696232e5422f8ba6961f13dc27a846295e70da44384ad1a0722aaa560d03915b12aae12f8255165d2a361f583ec95073df41b34a7589ee01241198218941707dc2f5834b1c9627fa4a6c4b1096613dc27a8ad701d62b9a4a4c4af09660fac51e48ef896212cc27b84f5160a03ac5be4883896212cc27b84f50d2f2c040758b6a8c4b015415982690441118e25884b3161603ac5c1441b80aa022a20bc25f15e9000e0018ad104be2ed21b1c0111d31000e0018baa842b12b425880db948e101c5244003842a2ec406d849f082e23bc25984af079e2e4c3128b7715e600f42158ba500062a3425884a30d2e298c5348a590cfe118c1b14417896612bc10a8bb101b6127c1e78b9300062bcc0a98aab0c4a2ddc01e842b174a0d342568455086a2e1c5da80571cda13ac29384f106ce29ac33f841709ad036e001821517622bcc3128b770d2e19fc5da84eb08562e941a685d70b8a12b425784a107b62e4c5ce856d0a4e036c22a8f4f09e2135c20b894d024627da06dc4af095a12843128b770d2e19fc3568af308562e94087803d00062a34258841b01b6282c4418949024627c2505c4b10966251c09189ee9107043c356841b0962) (q (ReplayFast.packedGroup 6 0x3ca275bc0a11d6d3df61ef80ca9eef014c2294f6d8a7228e27acc45514913d3e0c782fe9e87018472a4f2f8a72266a321c4f714ea190c28a4f2d85d20a5a314c65b0c513c6e215844a9e33003c00b808a9df7015402982c488b7003422d4eb78346031a756c0a10346033a732c00f1cc906660ae81c103313a664ff8e4b0d753a0674980709ce30e7402b901a8abb1b2436f855c9cdb028c0654e65802e021a728c2b51c5b044c14a4b7796ee01c2715c041019538a60fd81ae976b015c1c94bb1a04e0d9a5d5c981065223ea5d2c2091eb12e56273828c972712047384b89807638a25bdc5e11f692d760f98f1896730c3c75b40a9868202a259ac117052d10f6241843c929b13a44a64b2f82063ea258fc03906cd2c4e2729000961f127c7974b0783ea3c6a581c23316690b8e18a82e28783125c1e04aff83d23bea57dc1eb1ca11aee2f586ba95f303947164af78412081c562c32d156f0ccc55ac18305fd2ace27386d6954301141ec8ec0952b0efc07483fe9523160c7cc44fd89f613f42ee4a8b8a02407a544c49515111a6e25f869b07e92a262108a8690e72934439840914792a1e0c28478950b07440e481b094f314b41ea4a698a060e4a4fec05b03c5252e2068a3681c307ec07081e292932f144a3c25f1849235674a8227026e3ab239ec4b301ca078a39dc73b0e7a138a378c54d09c5123e2478f6c8cb307ac2f58f768c5f17ac37846178a7217842b1459b81ae102c29f83f48ae3028c127456f83fe1bb47e084af1f1511960fd80c31ccd11064a38407129510f60bc83b087e707ac0ce43b183d6067a1d7c1e91e850486367867b1d65031625684af149a24cc2438a50809b073c0eb84af009a10b40628121159a2e8420b842f03622ea40ca83af07622e3c81c8b2704b22eba1d8c45f127d0ebe20b8ba9032a143c32c8b988243013421780c50242053e567812b84be2eca090c4d3018a013425684b1039e075c23f8121086a04ac0d8814f14ca12c4257848314c5053e258893c825710d423f84b1039e075c0a781b10255053e21a84ad096212bc1b48a450906291a095c36912610486062804d085a2b2412f8ba6818b013421684d3095a12cc2878625085e03140908e23029e04ac5c69049172d085624088e8825710b42178e23029e14a431284b1095e10d41d7812b042a2e2a1d7c1dd0962073c0b583af1542054c47043af896212bc10ac45f14c5053e5d1843506e20ea45cd812b82062a02090c6250bae171425884b30a1e15b40908b9b17462e445d9855b07d610d453c412182420da42eb85c50a1e15b41b884b109662cbc21a845f147608545c54121896212bc090843506d22912090c5d70b8a143c2b684ad095e2e9c5cb855b096e2a12062c04d085e2ea43128b8f085a2e8422f84d306e204840628b98824318945c783691291031625784b307d6296a026c50f009a14a2059c4351fb5013630b84e7018a00f41b386890c3a190402680b31f8a053c085810f0256048471e823715c22d4a0a7c4e7007a0d9c34085f70762134a059c4d306e2143c1f983a1009a02cc30b84e7007a0d9c34286b50d1218740a78365029e031402a84d3054210f20a7c10b029e0eba21ec125087a116459e443d8856053c5a08011032a02240818ab687e7013430b84e707e60dcc59f43f3809a185c26984e7007a0d9c34085f71f8a2e8408783b186ca082c7ef43af821e043459e4373821a410a095c12b024a042c086814f167a0a5415282b316a5053e25884af084d013606280b309a60dc425884af0a1e051c02684270022015481a404d8c2e139c01e83670d0217dc02681110a2501360268b990ab62eba026c4d306e212b428780d9009a115421a8ba307422acc51a849f1269013606c80c50166015430b84d306e212b4258850f009a0e84523404d89ce00f41b386810bee053c33f85f502220dd41bd804d0862051c1a784b1095e143c289853f080e179c25f86c30d8a1a6436983f3075e022c522804106e6276424f812312610ebe1b883a086e712b425881cf03ae12bc1d784d70b3629a42508e81060206ba06cc47f086102ce30b84d309ce00f41b386890c8218741b8850f074e02cc06c847f086212c4257835b1cca0dcc5538b3f054225321b9c4af0962109c085835b1cca12b40a98a95054204a455989d881b302cc06c842b1752054c55440d98166134c1b8850f074e185c273803d06ce1a042fb86890c1219fc35685f5095a12c41b98153154a10d408780d9148d0dce2fa803d09ce134c553823915ee2e6206cc1f10222128c0a984550a262a945438375083a14fc20385e70ade15c431a8f8e8167073c0ee816b09a60dc428783a70c2e139c01e83670d12182430e867f018a171425684b10ba612bc25988d511ae234c46c837313fa2a44059810b021e043459e8ae10b2502ce1b9834f0946049406c85f303d605e41d8843d15162a9c5d0806f08821024059862e887b128c21e84351512389c2324a91839e07740b584ad11b212cc46984af11ae12c401e83670d12182430e842b084e2aa4085806f06ca04942048f9711b927f625884af08fe120c21881250216109a30bc4d306e2077425684b1039e12bc2878b730a22185c54e83a702d6054c46a88d711b210d45b8842b11ba12045ba46178c2e1bae12f8b7a8c2f031402a8ac30c2e) (ReplayFast.packedGroup 6 0x57e16b815ea23317bc26151179cfa06c288ac20504e9109e0f98cfc8723109c218405b80b60e42889c1f31c11444676880f6a21f0d641aa83dea20f441c1fe506989ba41a2886d10d138a0c7c4f0510d862e0c94510510b86b610c2884c08900a2015c2015107872a016c322510580ae0222881c1e7065202dc0b151018636179481b8f748e0705145488e2f1e861c0a72cce591f5943fe0268002a1fb08047de4f138bd23c4c1a250fb89fe0e7429148858bce2212516c5e70bc628b287cc9b1090a241a87bce110add43d609d816ca1e700bc1b3494d80622532818c58320613d0e2858f428783167c1e04e1d86ae387221cc4a708713d561a08f549eef015c7bb4da98aaa152413d4cf7846e08ac69146dd9b5208bc67b453b8a761a8c36e41b5830a06d2694cc6704aa34a2878c0110032022a6a3c2571a8d434662390a2989b3134868825519213b061ed8ec09893097c12b8c488c8f191c33a50ef845e0a32623c25d188d42be8578c98988f097c12b8c46a1db34341178de4a0e341c471750eb8026006c04550e9880e207a873c05714d143960b281e2a1c70df45484d079bba08bc68350e19a0a08bc6ec50df82c23af675e8342a1bb015486250db83a211e2146c4ef05194366680822f1b71435e689822f1bd9432678890c8a1ab28545058a34a1a742c484d50d1989a3542692c2031ccd2f865f08239045a3492282c50504453b5e76b909c944b232c22a8a249d77179c75d85628abb179c2ae84be989b095c626496b913e25d4168896aa19f433c11a822b17c9433e603822d19fd34b663682551a5930a6614822f17bd42c68588bbb84be2eea858c25f045a42c2866cd21045a3092865c999132e101c4c850c99aaa095464a509ba136349c1168c2ea13708e41178be4a13326144c5840713193b5e374855e99fb33f476b506da0da236a7fbd09b146d33f63749098985b02747fb4c0598ea095469b4be197c208bc6164b7780922dda5f1c99308aa227a3c3c7290f0e11543c64bd399fa2f4c11b822b17c52f4e5e98c0499fb08d411c822d19f9431e27484ed09de37c2862c5051ca9430e28282711ca92f4e1178bd2a18308bc7a550ad845a42b285fd0bf182208bc5ea50bf845a08e468550bd8d260eda855c22d215542ee600822d19f142a618390a8984308e461050b9984208b468e50b597ba42d285bca1505b623425eec23517b942d667b822d17fd42ce2a68e4f20fd3d868598f6097bb08ac5ee50b3847208b468f4bbb84ae2eea858c257187542be12a8d58a03b40745e350ad809238e2788c2571e2142ae02484ed1c7300c471c820e9db3094c6ef4d178096012468c4ce989da083a5f3c25719d1283612b8be6923f012c0248d169127247c49283111419155e29785569117224c4454ec58bd23b1476c491f863a0c1448f50a982ee3d72853cddf04be31d2467c25f1b61222e44588cea14b097c63c50a398f6095469e50a18b863b52067c0130042033a1f9c17909060fca50bca1d142e287a84fc76d0906213284ec5e90695426e2038a2ea13317a42b14a17880e285a84bc1f70bd613047258fac8abf17a42af509587760ffa849c5e90abe1ba476b509183920764084508f86ae0d541d14893911607bc0f48892a11b165c0bc848508cd19b657d866d1e7d422e7d384a0861f07440ec80af1c21086e027821a861b0c34187892a8343048c0d0508983ee1302843c40d145142160208086a107178c34d419983ca048c0cc5059984241646d250518b961744828506da0da2362796c5d90bae174416281e31e5a17642eb8113208d42062f483468a07140c1cb507f81ca0ffa83ec423089d222e0fb81eb03e2222a833c9e113ba12044ed505982a2333a502c503071d24a6097812d1409248e82e905886070c0c18c831b1245233e46781e51251068618c90671eb60682511ca29144e101c511507b89d63982050c7f10eb20c643d9409f8142027c0f15079808a031a83bc52f049941d6143859c82d338440b450738652058a838c14520b60b12837c0170725279e24089e68def120c0bc86f6a0db101c469506b89f6148a834c01b0725419e0f48319068d41960fa840909813ed62f18123090e3ed21d3c44b085a0e9a831c20504120afa830c52f15e93ed60f284bd0d8e1b1431086271f6a05727e7cfcf0b320c54368c6f30b5d1ae635c86d08de31544378465b8cea196c154505f89c641761ad83570895416e104835b09c5416670a8450a0af08042655055830a06c2829c0a70499414623e81d108a518b62cb81790b5e18b40ce502d828a0b127bccf792059110e099844290cf07c40f68866a09f1b4c816504d80ae0ffa39ec1fb0e793a6624383211d313ca620381f11e51412e24c84c2a09307441624ec386223b0a764c5eb1d921aea7e3c5e7098101b67e3806c9ff313d47a54e8180963a047fc4f298bce15742604b2b8bca3ca20afc1ef02460c64595815ea08f045c0f15043821e1072820c03f006e3202818c1450585408e01f820ea03f00c401b8bc6a01f00c401f8beaa0033f746f44fef89f2408a7efc1171e593f6e0f48fd986421b8a7c2c6b90ce506f624f8ee682c705e47c28f9c82b7048c0ad415f82c606f40af4fb5838206727ccc48715f6398c5bd4b398bc62ce27cbc49f07c93e3e2f386e09f1701741134f2983de)))) (q (q (ReplayFast.packedGroup 6 0x4144161507191fe3a644cd50518a0e160c7eb504f880e2612823c3091f9940f603e90f6a05b141c2bd8fd6a02b1524873496785ae0b344b34fd9890e3f64190904f0ce5402e1ab838309c53fae2c190709f9310045544faf823638ba7cac2a505193e262bd907c9f0f17442e185929efb081c02b8357008244fa7bcc39709b20f527b3c57d05893d3607280df07a13c4e27384f717613a9681290fd01093a4e2bd85929c9703948a94e218af6113a640c23515451ade35b81c308cd312609c8f8a9767160c8164bad86fa45425d4c1591f9108c6024823095532aa4075423184623faa5d1ce930a2d11b6298846d07a52e6e056853504992c962be8f0a923b05dc18a819e921712140b1430d885e06ca181c90b06060c3448e4acb975a2b2c7f28b2504ae2eb2565c25f159506260c4842508ed2e460fd81b2970b09a480a86c096f323945bad03d11bd2d8e2f28179090a3d725a0c1f301ae3a942cd4b298afa164a586c5e7098210347a64af18fea1fcc01447378e6e1cd40144acf84a6315252dc3eb14b52af61039114955338bc7074a7b95223d0c8184a77867e04f48238a638afa0b02475cf57035d20ee6248d4504aa3202352cabd04be2de20a7c4f70a2904ae0a78b9b02562aa441d8a7711d62e4435284b109660f7c531820b045a2c340758b8507d6278a53bc047009243fc5458b0c94c71a945ba8bb3051a04ac554825d16c620ec83d80f1200e2bc41509011168123ae81c883a825704ac5678bb300821a9412b8b292072028c0818f7c8d4b2e6c25884b317660974276825f04ae2d8c5678b290146298c554803111d62e140758b0d045a012457886a51752054c0398fe10c0a0a8430c8b41024a0b9c80548eb9766097c56782571652028c531862517220fac5788aa9085a2e8c5d481dd0962073c2598153086a05ac4754a638c4a2e442168ba3096212cc8228e35170a2ea41f5843506d228ea41dc83b1651296e85e8fdc9077095c5d946a5821e04345a08fc5174513162f28539224a3c4a261c5e31ef104760c4811c89231304725909c879715ec225438589fe0e3a0efc38503be12ac25383cb0922126452d4491a2320e121e5c385079610841c281df091a1a921fcc4911de50f2e26281c7091a11e42df84c2870b077c25584a7094a29ec41e883b095229dc1e583f9070645541c2842114c610bc1b5847914fb06347d74a65808245021e5c4ab094a077c51f84a503be12ac41e883b095229dc2538a7b14c60dac1e54a6383be12ac25384a514f612a453b84210862124c52e43f983be12ac2528a3e83bf077c532912114c629f425283f9077628d21fcca6303be299489084a514fa0fe47c44a6594fa077c71084a9094a298c5324e2189263e3253ec1df1c42129c25484a50bde29f2710ca6303be170c25384a522462932531c5ef03bd128e24c8f6687f7455c20143f9892628d20efce2107f60fe453184a3094a077c210915f06fa206a1fcc35b06b20d5c82841df8de245a48b2915509c60f1c32281df07f217721fdc3fb1c42298c25384a508563e1c8af43fb9c42298c25384a507f63e1c53183fb094e129452684a714c612941fd884b1092388437891589f0f0df452643fb9c420fec2108f8687f7388453183bb229e074c1fd8f9522d9453e1dd8e2114c6453c2e591610805453e1dd8e2114c61294210847903a2453c201837d146938867108a63094a12a42538a7d22b60eec7c3842d07bd456e53184a9094a2992710ca63094a12a4253916714f9298e2618e21091a298a710c4c31c4207240e58567091a456a81bc18f0b460bea1a3d037068d068616b81a08e0f13fc7eb44478af61c1a1fcc5c9088e0fe28b6c1df03b2128c2ee916d22c30df48b0516d88a611c41fe516b8aa20e2420151218b861704890516989ba0e248b244c5891a13128b3c49314c93ebe0c48028879710847d7844d0b9215fc0e88e1509c60f2c23e51658de20ff420183c703b244c427151638a9241aa8b0c4a514690fe60e983f908f9457e226844b03b21744201515d83f6399a79bcf37068d298e25484a70932298a8adc499094e28ca8acc40303b229ac89887070ba20ff41de84e2a2af07642294f8788ea11dc2e58f869e47063c7915051a0a20ff28aac59f09c5454e2a48644a2a30394201514f8ba20fdc229514d84d23d0a352c4ab0952129488c8a768d1f1a9434746958d461a528a5c5ed0ad9452602b839b0115451e021839b2209451605280caa28701545455141814a00a289fc0a300511aae03886090d5544f62bd8e7ea27708b48024fc780f23a427b2c02d00e111167e38f6508893b260fb8ec890df21bc51a8409145d44e619f857d0bb9404e0569012a267018489951378402131289ac51d09c5380e0098021019508a67018228a267142c1c951318afe11427d0c2ed1f4144be28082269c17382c172512d91a221bc03589828827104c341c6a50d0544ae0f38329016e067a894c1f316af0c7c704461383ce184a5aacb5716aa078a893c57909c544962dd85ac8ac714fc20585629da307cc7684f0b85ba3c2a891c57b22430df438381d90805447e2909028a23b07cc0358ed19da203e2157c289055d13062f384c0a2370df432544c183ea10342604b2d957a446c12f8b2ca237095455e40778a4215b203ac57b08a1000603b800100e9) (q (ReplayFast.packedGroup 6 0x1d9c33f86890b2e0ec4345860b03ee02e47658f3b08123ff2250c47f03f2127c24a882f105606bc2f18597030616bc3f08e430de50c560138315052a0ec418d874703f242f220fd0251d350b8e1d8831b0e99080682e82e3040212644134315854e1fe2100c20105c612641d8832110690806171905d0356009c00e8023002a1264246883510561ed418a81230e6e08041d890bd0f8e0ed616486f8862b0d5c1ad8cbb086a3302171d05d08fe0d641ad84a1076a210c4208f230fca211c2cc82e30bc60c5433286d0876b12840d583b50e7e008c26f835b083e10d418e825302c60934627441f8046137c1ab8253063a1bdc62543b584b60d5c1ad865b012e1ee401c83610cfe1a2c35683b9076a135420f8dc107d6374a20fc435083e043c65d47b986aa0d5c1ad8db7086a36ca37dc35706b21bec83f871e8df72c1c37d88448ea3020c847473f86ae0d6c637843518e5197e7f6911289431b9c22e81930941196e1ab835906b636f421a8dca868f126424d875e835741740d542a98bca0d120cec1e902f206720d5c7b9058e0d1c0d582a90cbe0c041d8865b108221443e6859d0cba19c435d8fdb1096126c3b3465f868e1ee40d582a9058e0c041d8873f0df2211c32f859c8df311fc7e886290df21bf4330867b0b3a3f6c421849b0ec51cfe23f87d71fa218a43e886fd093619ec7ed87508cbf11fc32f865d0da619c435d862910b2126c3b881e9068518a62cb85e50b5d0aa6163830108fe3a9c1d8865b0fe20aa424d87270c521d1c22a88588e4f1cfc22a884a8cb70d641ad8f23092a0cba314c47f08ba3f442cb82a92202126c3a141ab858e0c0423f802706b20d6c14a829705ba3c8c1d887f1055206ac24f849b0fb6115442587bf10b10aa632d87710e8e21440918179055218a47cf465b8e4e165c3b3873f0246196c7ed47278bca44042d787270dfa19ec7ed47f189be136c39d8841108e1efe2cb91008f730ccc3dc834709be136c0d5849f093612543ed87bf108e1cec4218841217a1f241d882c91fa11f6e013801d0046005414a90bd0e6d1efe1ab835b0ff20a946ad84351abd1ee61a3847f0f7211543ed8eeb092a212c3df88588fb711543ed87f902461fc424c876a8ff30d5c1ad8cad086a32a23f8c1230ebd1f6e23f802706b20d6c14b8f230fb6048c3b387bf0ee11f6e1ad8359004e0a5c79182950afa0c0423f87db0ed6212c42c881d03ca18b488f85e110a91f6e24c883506020ec47ba82d70cb51ee61a3847f004e0d641ad87b9052e3c8c42388410f7f165c88083b08f730d1c3dc8763093e209a3dcc123194e0b643c4471586aa0d641f08826883302dc7ae4347860211fc013835906b61efc38a8295052e3c8c17387b90b2e106416382dd0e5e0ec42f281ef068d10661ad83591e461ee482e87b70fb610d420c87f120ba1edc21a835709de1fe46318c3706cb05541b247f986ae095412f8d488fe30d541ab8c7d04aa34fa3edc35b0fb6313c12b8c928fb70d6c12a825f1aa51c563ed801d06aa136c1ad905d0b1e1edc3f884351ae635fc5ca8239045e2fec38a8cf08fe3163c00e835509b60d5c6b78d77172a08e41178bf919da1c5638a82268fb70d543ed8c5904be35d23edc7db0fe230c412f8cb08fe3043c3f847f59cee0d823f8c4ef06ca055462b825f1ac91f6e1ad8c5d04be36023e1c1d70bb91ebe12f8c688f3313bc81142bf8afa0afa349c3eb163e1a4c7fe475783060bda398c2771d511c5600e8355002a0d5c2c782dd20691bde0b1824c8dcf0d541ac83e08acb08b469144a585aa1e0224ed08f0f66082c3c0443f8a8214fc202c7a1227e209210dc4f904350f961ab835920fd0ec6405843f07ca101440183b10eae11fc2409120887f1014401835506b210fc38a849d07c21fd221fc40d0812201c37d87f887cb0ec43ab9159080a200c2f181630f320f94058849d087e1c5224ec3b122ae1d5a233c521074110fe06a81f51c3212fa202c3b10eae1fd424e910e87630ec40b1879906762bc440184a50bc607ac243905d0ff610143ff81790b2e1bdc21c87f10dce15943fc8543086f18dc21b843f1c4e119a2b2c35506ae0d6483f83a107fa1c5428785210a7a201c20685648def41743fd81630f320cec37b812f02661cc43e1857d1d523c2a1d8c1630f320d5c1ac80d501ba0ec438a440595e2200c3fa835706b20d6c791849308ea3e4c2e581d3080a1fe43ed8315090e064c1ab83590f5e0cbc59c8dc307d63732578c7f50932442a37dc35706b244921d8d07f0ff1058e7cb880b02c6457c8a08807227e1fe41ab8359066214e46e38dd107d6376a0b1d15f1f2e202c8a088070bc21d5c013801d00460d5400a835906b63c8c3ff8179090a2bc429c8f9d0df618ac1f080b10762058c40181e521fa1cc28afcf9710160ca43ab514184ee45028adc4071d753e5e7cb9140a2b3127c3fa4f978fea0d541ac80c31f2d455e06187f487cb0d541ac83e50fe9454e22a905d106d3ac622a8eb09f9b14e47e64e9b9d36423a885c3552215453e22a8726a2831fd41ac835522820f7a890d1210ffd450624f802306aa00541ac80c707c141762bd905ca27f15541ab835901de1012892c54907f944860c28f92a22b07e40d950f7997a331422f8cc0a17b0b747265071a0e2265a83ec1f91e611a0e3418410a0a3) (ReplayFast.packedGroup 6 0x120c0f58eba8b6f080c31685b68c53427c429443d899610f4429876d109a05e432c443d8996080c25485e90c523eb47658679080e18ac3b0843d107118a642486290ed118b6061861f0162008427084a907aa194c1ef847f0c59194e061861f0206081426e83690a460ccc85f45b78406008427084a907aa0f8c21783e08997080c26585b701c62af42e18ee28c5b18b44028539101118b6316876d10b62d8c426462d8bd214e43b7884f0c5305e47ae461f860217f430f875506221f6230fc305063a1d4a309c2070671182e40483130fb116de10184cb0b6e0a0a2fec209040e0bdc17c81d30b962af22dbc205040e152c2f8827503963b822dacc3d045a2ef2265c2030996038c8508abc8abb081c62644cb8e36080c10282071dd61574418854b04ea072c265455d8aba17a43f9455d8eb6080c2548823081614fc06b80b70c26097478b87f28a2f0b6c88e44a981de155455e420384061e7a250c47f1da5080e25487a30406125c28b84a08953080c3d584a909023bd43d244a98f561e5c2f284a90aba150c70444db893e0f8a101c74b0f56136c19882010f461e5c25485e502f2121420c870f0aba080c2d9c25f1e71145e2ae84db0b56145c2d7c201066116ae06182788abb1e5c0fb81e90f4a3bd43a545178f561e8c3cb80b10952145c29c87a70aba2d8c3a5455d8f461e5c2f284a901863cf438787a5222612042a1c6730da618a228bc7970bca02c4254890b0e96030c79c84810f4a3cf413f44df8a7e07dc67e420389521e5c2f28b630f4608043ca90a90406121c3d244db84f2081425484df04ae343410390d10206136c60944df840e12a486882790952081c1028cdb02062fa426dc22d0ee512a63cb831f0f55129605890a889433b4c3cd449d8a42380224dc5e10a7216b2183c5e11f9908060c78200840707a41838e090ce219940bb87ab0b323cfc1018f5d04b23cea101c2031dd912662a7827488cf16d42db85b2887f13bc85644378a662bd220fc1f7080e14fc06e43b1802a020c77483ab1c8a02940228e1086b709a413d4359917a14e445f435794aa24d42428a4c86ab13dc274822f0a2d0d0e2bc850c8637010c04442b18bd63b42133c0150b4244d211dc33305ed080610482070b460bfa0b1c4870b6103762f48886802b127400a855906aa0d6406e913f02c60a0c08381031f7a0f844178825080e0d6a06ecffb002902866d782571a55008e0fa840d1e890056011831b004600541d8823b04020d5c3e2871915f209dc409879d01ba150c10982670ca619847dd905d102d008e41080150e4208ec3e983b101420804011905d0ea24094422874510aa15dc0998fb10c3e188432e867506860ac200ac0f1002a0c6c141434384261ea43668162803b183c1a14015802a0074078841e87631e0418d879086b7080401181208477005421b801d06b608ea1a1c67706850d6e18d835a824317ac090435b876210dc1ad4439941a301a1adc74506ae0d6c5698845025e008c24e806304021ef418b8b2b10b910de2be801d002a0b745928437093a447c3988088886f127481588208477022c24e4201803a00541008ea509390806100801d002a08ec20fc089093908ee18d823b2056127211dc41f00461cac3a187090e8a130420681f50bce1b2437286df0e5a44fc39c84370a7e08ea100c3b104021d4420f872b05aa1cba21bc0d70812397c832441f87620b5c16d8776880b0cd40bc85fc87cb15f416141bb8376382a1dac1ef21390d1e2f1831f13fe398c7ce41218242422219ccbbb203903260fa8b0c8143018c24e4027890607ac2f1862c8047442c0648023103a008c01383b1016207dc2f58201069619e4315880f093e124c3ac80a1087a2062100c4a50f65008e10080270ea2008c00a80cb0046005424f80c684030c6c82e8201068e11543a280c91d360f9419c853f080e11fc1aa835709420e842878884868f032418d885501921d0c82e8201004e02c423f84a1105e079424988590e4e178429c9072867320f48a9873886370d541ab84668193126c24c80270046005481280c8862b0c845b142018762080418a847f092a1fc43db4315908e1d8c26f84db04021cec0f78027016211fc2f281a10f6d080687e802710861edc058847f108e0c6c10087c906721d8c18a8816867306a485e42018402205a18ac3210df6423c41b80831f561c7a05cc1d102d9009e3738347062a12a405c8285004e00740118015105e115439b880f1d4e1f1c2bb835506ae0ce42338832867320bc41a85e3050a3a9c3e3833908fe10fc1da882b0b2e18d437985390b550ed623f835906b63c8c24a87e11f9e1d7a1a3c6e7068e0c5420f83b50dce415c41a87510e3a20cc21f85e1091a20ac2cb8405095211fc24d875f03ce05e421c8436880b035c06a8404883f107c1dac499101d0d1e19a833b02c61e8218ad05d0e290b8e203853f0ab9080637d8837211e020c38f878908120b3c76441ab86423e7c7ad8f748173417410080b90ec61edc24a884708fe06ac3f883b083571edc24a884103f242f41d887c906360ed205cc20101721dc424f8834817308040d58347094202e417181ab04020d1c25080b9028e127c18a87b48943009c00e8023002a128424f882f08aa1cda250d14f0ed502e63dc873f0072196c04b847f09421dac3af849306c2))) (q (ReplayFast.packedGroup 6 0x1ccc22a8814837b20340618ef1037906ee848816a82ef131c10587ba82c7031c0d680c31f9620b207ac82d080e208a067c0e50c89008e2f38022818f00741318279019e128c0bb80c702c6177c00e82010406090407a81ba84071d4c24387e884031d54243880081eb177c0bb80c70992033c0b185fd01e9033e0bb85fd040e033c86841bb82ee058c2fe85df040e34f429c84a510a503d600e85e501ea19c432886651d7238343f18f410ec105de00e82070bfa05dc13185ab21a105de00e81bb048217f410390d11a7a05dc70141bb82c61f7c00e81630fb2177c2f280c708fe17f4131820721a202c4061871104fe2d7479e87e9068a10243f18f070fb9031e0b1801d04c6081c06381bb0402311c2d587de8403058c0dd85fd041235b466482a10f5906ee06385fd003a081c1208d3d003a098c13c8177840e17f400e82410bbe311c08180c304060af43c140c782c617f42ef801d0042081c00981770eaa1d4c12081bb188e031c0818203057a1d220ddc5990bca411c0dd8f3a82ef058c2fe85df003a081c17b87d9048205dc7a08d390cd619a4332862b0caa1bcc89583070e262014254820085ef177c00e8aff0ce219443328f4105ee095c2ef8aff0ce61b4c2fe8466895317f410380131c963b0486842f782c617f400e82071a723ae43f18d3d02c6177c0108207002614e462387eb018e3b0472542019d721fda0b1c5fd0bbe0824103820105ee132c0c184a902c61f2c3a781e9090a16cc5b141638aba082410382f90b7e0bdc0c182010bbe058c23f8ebf0993183c243860a82c7082410382f70306058c058801d0952177c2f2817505f216542fe82051eba13243a4821309b5132679d81f703de1da487e872482c712a42ef85e50412081c17b81c705f216fc2ca8183040217f462381631e7616c40f486fd0e9219ec16782a882c7179423f84c901ea19cc36981628abb12a42ef85e50412081c17b81c705f216fc2ca8183040217f40108013018e157462386730da616c423f84c902c7058c307c76509021da20b1c5b102c6182e24288488953081c26587c10bfa0814254801d04261df22fec5df0412081c18f83290c161d5c3aa45df8412081c40485df060a0c743f687570edd177e2ef8723003a081c3c985fd04261f5426587ed04820af45f4810321a117f610282070951177e00e826311e915762f2911315fe1c2a29ec01d04c609e21a2c7ed09021f9a07ac209040a38241a28fad03de0b1c3c680f50e81136e12b8cda89970824102820705f20bdc2e490488953336c12b8d0c857b0814103822d19b5080e00e8207062609045f440f5859e0af43e740dd8412081415f4077827601d200ec203003a01dc07a84a901ba102438644a9895209dc3c284070f1d03d603b801d040603d4386827701c62af43be878f0a7a172c0fb84cb0ef60c1467e85390f25132e10085fd09b61e2c180874909063b2a07ac0f5003a1df207ac0f50406007403b80dd01ae17ac10383050c2621d207ac01d040603d418085fd0ef503d6101801d00ee037406b85eb10ea02c42ae40dd89521e1203bc01d09961e3200ec4cb0406081410380dd0a9609d4069801d01ea177c40081f30c3e183c33b80768c3f081c07b8613816231322efc0f5003a0814103820301ba152c13a80d303ea177c2f586130c5e12fc5ee86c900c63b1a309c277040e00840098613018e3132309c47f040a081c2a582750bd6034c0e581d3040e31340588875060206ca2efc20301ba125c29087ee892f152c8a540f58406037413b87170a9606d200ec20301ba152c13b801d036a1c5a00ec20301ba152c26584a9092e200400e80778c5a215a00ec20309520374102854b040e09d40698497099620b440d801d100207cc33c861100ee1d0403580f50162184a03bc20309520374102854b040e09d40e581d9092e132c416881b02d6007606e8203040a081c265880103e6152c13a81d90396074c06982770036004c031808500ee127c0de81b302da02c418082c7003a03d203bc203040a081c265880103e6152c13a80d30c3e1da4377860f0cee38242ef80768c5b17948944497881220440dac5ed00ed03760da862d0996080c41680dd1c06157206ec8310952208c29f82050fe6125c2ae81f7058e040c06e850f1ec118b62658203095220b441184071061125e10290b50206157221ec0d71da106d614184cb040610f410081b5092e214c32d84a5900a17ac42d87eb040e0cc43b690d1090e129224bc203036a080424b865b0662080c0718abd0a7a132c2548205040e311c29c8103101220fc42b876f217e101c2878ec4836b0c040da44978cba18b40dac61f092e06d232ec2010662196e06181fb092e4152329ccff045e36c2316c205040e34341168c130206428a2dbc55f0dd223c226dc209040e2ad221ec2030b6e10f4061802109c212a41ea84da8c5307dc8ad443d8406038c55e853d0c3e18b421e862903d2194c4268f3910b5194e0f4820301c62af4265865310923ce442b46538a7a07a478a82030952101c41c8f39107d18a6265820309521d843b4876d080e3b2a21ec43d01620084270820309520f5423f83e2887b080c0718abd0a7a132c254843d0c52194c424876916c6215a329c5e903ee33f420384b70ec21b8441c462d8996080c25487f7100a1d543fe8801080e) (q (ReplayFast.packedGroup 6 0x180c74440d981b22b7c1518ae281b30a941538b46818b12c4259817081230314396809106d2013423f81dd0962073c2e984af01b23f14160816d07220064094819515ca2cdc0aa829d115e0ab48978b00832b04a4258872d01220da423f84af0722042c06c8fc5018a065456e82a508610656062829b032910c60aa803d15b619f20cac12909621cb4048836908fe12bc1c8810b03ba01342e980d91f8a0b0406284ef051a08ac11a836515ae3a34547412989621cb4048836908fe12bc1c880190216004402681cf03ba05b406c8fc5018a2dcc59f8aef053a00f40948361032a1a24566861d024e2b043a440d98e5a02441b480d882e313fc1cb40c5812201343968369169207740e78adf0cfa1a2430e847f08623f1459984b1095e0e4400c810b002200f40b680c515820f9a062c04d03ae07840ee81cf16aa1d2c81f4091809a12c425681d7039e024456f8385169a1cb423f84af018a419c0d882a1166640cc21883d90eae2d42048c091009a11fc0ee81cf03ae05b40b8815502b22a3c0468103036203120b8c38508fe075c0e784ad009a12c40ee816d095e22440d8872d11720a9414d8ae715ba40cc21883d90eae2baa048c171070a2e0c5858baf15de0a9401d822b009e0d3c02684b1095e13b467486390c7e386c30d821b055a2cfc8198ba1021e240409385f3032606543a48091165e2b323a6c74d05b20b54464474d913a0b5c4b9474983c207740e781d70e9905c6026872d03c2077425681cf03ae12bc0629067161e05b420d817116aa1d1e1528aee82e301340ee81cf02e212b425790670e8e12dc46c898b0e960b6456f474796a22a8c0ac8c8111391cee0618f0e8c4b140429145d794aa1d3c46e45118422163c87f404d809a163c0014385896212cc1c2404d8e7614443af872d08fe12b425881cf03ae12bc259804d0bae276c5268a450246115449981b1018621cc5cc45d7885a143c396847f0bae171425681cf03ae12cc06281b107b2030c2b68871172e117c5c5404d8ebe1cec026822f03ba073c3a38625208a05ac44e4747895e2622312c75f0e7610b4312876317021d1c3ab8b968c4b1d2481c86251e222eba3b1c45f0ebe1cec216804d045e1d8c21a8b7d0e8f18943a347638962261a39dc511009a0d5436c86871fba044423f846b08620a8439d4761890224123afc72d06d211fc1ef858f0e5a0da423f84b1095e12cc1f383ab0742029402b8f78825300f43fa81288eb310d471d40c5895a12bc1ab80c50906120449c4757895a12c43ab83eb171e2e3425b8435148d1d5e25684af096628fc51e84b70e911d5625b8a3e8ea72db481c8b1a8ea321c45cc474f88aa292a3a6cb55154e0544577474580061d1487f474b82a6055454c474584222d9a35cc3eb171d11ae01d90c087e310d41f5843b07e21ae4235472d8e5a12b43a289e88e8f1d1c568825f16211d1e56a8ac904ae117c56347458e5a12b43a2472d8e5a12bc10587468e932e3c22f8ba08e8f266c2408994842b085447147458416265a3a1c74314e229ac24289408e871d0c4a28481127d1d0e241848714d91cb625684af0e5a27b23a0c607005d1cfe024804b09a51cee7e28b36888715dc2214739801e005c055808502ce439239bcfeb1e862a42399ca3b08aa234a398c1a7011d1cbe1b48a548dfb1bf409f844c8e5b279c4f4472b922e12144fb40b983f202e4773470d890a1c32393c0130f051c965d983968e47004c3c6472180261dd238fc66902d51c7602f89fc8e37147c2714719890a440a38bc6f1036116fe2df85cb04ce15b238ac2111d2a140487f471381da00a2388c0bf1c5106be0fc81d1035e02ec05f86688e1f12540c291148e1b05e47438f851fb51c2e7a1840122651c2602283d907320dba37eca910529146e1ec83cf014a011455080cb1cba12545c8419184ce1be40c842ef85de0cba28cc51b099a1462017c02f2019005600a903c8df7005453246f9802a455237bc01514f91bd600a88ea8de7005472d46f1802a3d5a377c015224d1ba600a8f268dcf005489a430f802a0c3a0b4c01502d11b9600a86f08adf00542b746d1802a3f020c0c01503011b3600a8ece8aa700542a946c9802a2e92349c0151d4519ae00a8e128cd30054708465d802a3852014c0150051138e00a84e28cab3cd4233461f825e17ac7584613802a389429984e28c1f0eec067449d8bda1272305c81121d2206a2fec4eb0de9177e24186588b6733ac12a8c42802700741318279003a098c2d9801304f516ce19980c68b6307bc86f455d81063f9a0bbc6a30821058e08183e68027058c2ae801b0026022c29085ed02ed16ae290857b205115760b1820b01061ec21e8cc3d045e31aa0dec1d50f85058e2f6816302ef15b42e584ca82c7058c29081bc82c7081410381770a42058c06190d2840308241028f6682c705dc29085ed1c02031c00e820900421384102820707a2426c2b690b10b96068c0d6816305fe3be43f987df02f620a20bbc20102ed0c1e189830685530c7c15444db89d61a4a248c40b16810abe0fb8490826304c415744cb95ee031a264c5ef209512a609b8fc6894b17ac516434581463e82073c01504c6007407342f7a16645420d0c1ef03410af61938fb484ff14fc794420386523e62100c4dd0036081c40680c308ca42441c980752192) (ReplayFast.packedGroup 6 0xa8e001907c851f000c53b409f8006027a114c0030451090e00191388463000c46a40e180060382101c00309f9078e0018e7883c3000c70e41dd80063cc208cc0030231073e0018f54832b000c724412b800639aa08ac0031c4904460018e4081b3000c2ee40c58006078a059c4010c9d01be1f5804b009b1aac208403d80061c741c94035800614bc309402f80062e6c0718e8b04a214d405682070212078c13680431c9219a4014808b022a0e6c7e1915107a9009e0018e8b173614d40568207008a0f647278aa11cda387c7a68fc3031e07ec70e864a8013133c1db40038012105c013806f006a13bc0048003005e12cc2948ae91ce22b9c1af83eb0cfe17d43458a8d185a2b5c8a18ad8804f2abc004c009207201bc55588ed15a9002601a8009096600bc0888e71007a009c1b0867f0d1217d4356861d009a2e3c5be88ef0eb202cc5a78b05032a2cea026c027006a00f400483610d121874259802f022239c402688ef018a163c5a640c5806a002401e83610cfe1ab434585f5000610d41f581272085013601a803d06c219fc34585f5022212cc0178e7100062e0c1f58a8d185a2c2c8a18b26801312cc01781111ce200d401e8003004e013409581dd09d639bc33f85f50d1603142158b81171a0fac5468527024e0edc58481cf00123a3459e82b301b20d945a940c580de0774026812b085603120eec04d025610ac5d3412789aa134409341cf821a12cc01781111ce22e0400180270bea195c546828f16120aac7464127876e00141bc40d9809a04ac2158ba080072e640018127086a03645cb4003839e000c2698035004e43ba0e7c02f096639c45bf4127804e013409584ad0962174c4ec89e513e2127c48989f515f61b3c33d8127223e080c4f94127804e12c41638fdb1395031612f8ac8812b281c10989b6806b0a8c01a8ae50b1e044201ac243054600d4561806f16da0134095842b16e200bc01385c50962174c25985931ce22dac21a89ef07d62dba01ac04d025610ac1518b71005e009c25884b304862b9401a81111ce2163c5b58b49086a055445b4035809a04ac21582a316e22b940878035012a0d4c01381dd039e051c0b681270c2a1864356863d0be6031400190ff045e38f2062c04704860134095842b05462dc401784b31ce22dac059804f01890446001811121fe009c2354095812e02543a9402f809a04ac0f0802f085e2a72017c03f03c200bc5538027009a04ac2158aa506c21a2430e88ef151d0786026812b085e00bc11a8027051a2dcc026812b085600bc11a8031004e10bc146802716e2078457286050c3223ba0f0c231175215ca037c04d025612bc25985bc805f01bc01781e104862a9c013835d07460dc4231822d05190786553804d02560dd431f81e10722009c3cc822d16162ebc12b8b43164d07865cc8aa705c2000c1c28b830062013409581e1095a073c25784b301e2042405881d716e613bc1b386810d460f3c06183db175e2e3c12e83eb147a28fc4978f8f08210f3e25784b3079e1ae4517437597322a9c3038375045a14445854391975e2dcc0eb825f15990dd61708003070a2e0c0258031004e0134095807101e62b3414681d716e50b8601384ad0966044439f8239129a13a471c863b01e217dc28a85590ea100be037802f009a04ac2178a9d004e0a342c78744805f01bc2c7852902a600ba156c0311e950a7650c84551191075e1ee8e2280df073c0ee8adf153207840eb806f0e962d52037c031004e0a745a4806f0c0a18641568ff116a50ab60268429025501be018804d025607840ee81cf03ae01cc5c3804b00de03c45aa8b5101e62aec1ee8a81085210d45a9429d804e013409584ef1d5e10ac5a9402f804e000c87f802f1299031659b9021160100be71b8072804f009c151802f0dd62b0a013c02721fe000c27480c500760d9c34085f706a900be017804d025606b4199402f804e0a74017804d02562da412f8257157e2c5c0208103011e127c73642a3809a10bc095402f805e2a6c1538a8e805f009c0178b5f053b0a9c294402f804e000c87f82330e7e0134095842f0a5200bc304868915660a9c5ad40278b1e009a121c04d025610bc5b9419580aa4082039c031009208b403940d9809a10ac0954027832a009c25784b1053a2ccc8198b5315be075c0f081dd039e2d540b6810f009a04ac2ed85cd0b8a174c259842f169200f406c82a31ce22d3421a83610cfe1a1432485f50d5a1ad43ac841d08b2115c57e84d509a2048c38a837b06ea3c0c002826304860a5c878911f16a21104203849f14cd090e17082e704862c52151c4ef15321d2c87986850d6a11644798b86853b0a84062c02715be163c29440278e8e0134095842b018a009c11582a5096212cc14e80eb15da10d457340c5804e0b5416c82c703ba12c40e7816d1199009e15284b109660b1c2e981dd018a0b0c075804d025610ac25684af05462bbc5768ae7086a268c4d389a1004e240c24f8992818b031487f804d025610ac16381dd0962073c259816d053a03ac74682a515de2bb45738a8f086a0564451429d854a2b5a062c2c7009a04ac0ee85d304220b0c21582a5053614a45778aed15ba0a54217801915ca0314277803f15ce3f543ac4091939a273c24089d2809b013404881958b8a174c2c941718e56121c24089148253))))) (q (q (q (ReplayFast.packedGroup 6 0xfac3468a8c8eaf1d5c1298d491a9a1e5e1f587958d063f723abcd3d1b8e1d5c6e8479199d6094c686478d82062fda3c1c21115621d1c1774751809208b483d472d84ae2fc228ac25717d512be12b8bec812b040c00ac521002a02543288ef10a3a15ac28a85890e5a12bc1968e288a2b1d4428a8095212201d400a90c91ee20ce429087651d2208d43b347518a42194404a801522ba39a4257857d0b12230c3b245158a42194404a8ef11cae424400a851d20360e3c070857b095d12c61688778895f14742b585690e5a1d14109c30321a1025628e85210ca20254738902d1fae392c1098fe7077a417a109c213012a39c472580150a4219442b48b2d0a2a04aa109c0951ce2148428e90251c96194400a81070ad615a413b8765042601f425840958a42194400a851d0ad615a413b8af9005e02542c48f710e5a1e0c3c684af03021d44714478d9e3215cc59680d88f07432478483e10f2228d45928a910e6f234422a8a30812b00bc2908651002a09dc78481070a3a15ac2b48765012a084c03e90fd09633c24290851d0eca084c59284b10f211946009877e8963092c1e286e6849719a40b64213a1d6230c2588242812b0f8439b8982802b09dc2b4856b1736392c11f82070a3a14842878651058e16247b8872d049614cc12180d91cae005403183e10f1a02544da82131429194613b85690ad62e6c725875f0a3a148432890911ee23a4403a87951d1e230c3b187830ecd1e5610382430a66138a3afc2070a3a14843af838f0af61372328c02f17360f842908f09047e28bc4c189b5142a3ae432886710e6e0aa451c4737942a42dc1678b2514051c0e2c1873702221c0a3c8c0630a1e260c4da8a15146a084e1098a02837707fc0dd463987d618e23c6c975132e264472389508f1314cc06c4785846a30aa20bc4171bbd1e0e3c190cf045a097c61e4783977a097c603478184b631b23bdc25d04be317a3bbc25f1b2d1dce633877184be36aa3b7c9730242262a3b6c9570ed725cc4c58985129e0c5c72c4769815600a23b3c98b113a11544c347659a5a097c12b8c448ec71ebc6d74311946a3b2c50a430386060c741948311141d1d7e125824909b241ba191c31706460c944954757813a14ac52d475383b2072c0b647518bda162426e832c8e9f0b9c149474b884611323a4c89b08aa25e23a3c1fb034602fc07086468b43168438d474589ba0cc239fc6b505fd037e06f86cc8e733ebc718472f89fe44c2396c11109c51cae2ea81db08a116062e485808c9319a432446f381761bca2c0c5370b01168e2d18f4e8e3b151427143bf877e191237ec1fb03611106131801d034602fc22046f785be3e1a33ec67d196d19b647f866d12dd1bae38a82268d9f0ae406c46b983721bf21a3c481068d1ad62d084e282a305445e7815518551ab632588f88b03160427142eb84c600741a0824505d619a406246ab84ae2fd2350c263003a154a347c53101b119f61508d648caf161c2c680d8853b0a7450e4441868219a4220444980be1122327cd891b0e2a346c2415182b2054466b422984222ac4062866b045119260c380c48c8f089c378866b018918f63788b908c7717ac0d0463989d6187634186d68c27074c0e581b289af135c309892489af0c7c18e8938824f104435085f50d16049c26b461b97560c7418f89088c2b1a3c20841778d020fac0bb42a38cd20a8a309c3291441059e2738bb0813f059c0b2809e8c0b059c0b280c48c07139c8138b1e8be7012427b8ffe8bbb027c06545db8de203122e9c10501fa0312028c051209907561b481d48b9b13a42768c988b8b030c19945bd83f6060c0d84035806a138a2b9c6f9047914a63348e3288d70f541cfc6f708f107562648870839b19742264053817a00a2017c42f005d005600a802f1fd2127c1ee839f002e0cf41a08249095d00be00a8053020e07340ca8103073e3fa40d8833d065e0f8c017846a839b014c0818015073e11cc00d80171fd2075408a81cd07c6145629886e6839b148c26c81cd07c5064600c801b002e14740c845118a22321c12a8d488a23095c12f8c4a88e715a4835423d8a620f52029c58f00a5073623983d480a70a0c1cf808d002a01540298051003605b40e682790a3a15a4170827484270b3c109823c89fb21e452184090e5d137619e826701b112b612e841784b6325200ac4ad0a0213741cf831b0086022c0ff8fe9085e14742c7816d03b604d400a86688537105c152829b1955105e65a82a11ab90f0e1e18476802b02f426e83e3002a105a26ac2a1054a3582269c4b706ad13464ef89d7080e277220bc41704f5133e2438481126512ce0c58187005112b6021839f01160c6c2918fe903fe040c25683d70b1e16140b680b90666076c06381e3096314c427144af865611aa256c39f06363fa4081842f07c511ae44990d088c70e7c8b18043086111262248f7288b30cfc09c80c485f32adc17c445783f60772220c1ff01c6031211ec23d0c8e3aca218d1512211005608380ff015a23e400a808b032a063c7454429931a21944c59151209d107674e83e0882f154c1e7c0e704e90ede1348b9a80b3017402c80c48723041c062437389de0dca04ac341067e02545584385815603120adc1e905ae056a1bacf6d146d000e001871c86cb000c7bd435380061ce2170c0030c25) (q (ReplayFast.packedGroup 6 0x594328820d01890176301801504ee17b42b690dd0ab201746fa8c871a32379c01c864e80bb180c00a8559218e0174857883b09ea144c36c868720820d820b9c413163d017600a90c70c0603fc08385ed0ada176413b855901e22e6c02e817309ea144c36c86870d5210441f590008c0700542f6856d0a8e180c31c85108ddf00fc327c4f702cd180e7b8801504ee17b42b690dd0ba22be42ac85930c9e180a0c8c191191d1a3600a85ed0ada193e2a38639840e1c7230ec25704be314a301c25709da097c6298c3b09ea144c11786d50eda386c041821b05560b7a0b3c22f02cd17ce34a8df68b9f1a5460f45c589d201322c0c1a30665049e1a78bef0f56149c093457384ae13b412e804d1a7514de12b825d17d114ae12b8d4e809b00c402644d380621122256cdf70c2a349a237c6391849112611985f2887f13a480f804c871f13947404385a1a2096c56742679922096c6ed4241895a31d2106c079030212cc19841bd84ba31c20c8cc410c2a32220bbcb9b189905ce8578c991be22e6c58f81771bed01766268c911be637bc6fe84f50c0608dc11787731a4201541109017056e0e12026c2391d0100f61ea846f07cd00562b48015007a01743848277009a14842ac80f1020605cc1f4879503220cfc19e8ab10d4a400c116843f168a25a4143896c832303c42ac80150a3a013413b805d1e8600f438485ed02061484328817307d21e545cd81910b9214c437c8e4f01861d143c841918a4217b412181e3025615ec22490cf1d223dc43b388c31b5d05ce290865117360294384851d071e15cc2bd8b2d03c502561298c12807b017413b851d0a420054725901b20d205cc04a8e2301861b9c3498537020a173c0c8803c812b15a413b805d1c9605cc7a1804d002a03c40828095037a2ac43d286a4837b148428e838f0af6406c01e81e30322068c3c84095802a041413b805d1c9605cc290901b1ce2013428e8aad0f1a025401e82530322068c60941738a42406c00b85ed20ee1d7a02ec521002a14ac02e8173165a00542b4852100ba14740528af903790256556811480bb0054082856901fa0134269852b012a09dc29085ed0ab203c4328805d008a388c06180bd041a18e43b5879f045a253c120896d09ba099c327420d8a3a17b42c0405d8a42194400a81050ad203f402684d30a56025413b851d0bda156407885c504a608347478eff0486003400b805d0eae1e0c114420d8ab20134269809501e208322e2cd491a8a2fdc6a684ef0c3916067478eff04520644121452b84ee00547f280a320ee14aa269caf9009a09dc28e85210bda00540788df3173e040c2b48c25009619442c080a502e615cc6f784d3048604ac27790cd12d236ac4b982c91c7116060268521002a09dc08185690b8a1e84328810501fa14742f685811c46030c3a285c90c9f14dc3774581973e03c42c08e8f1dfe0164121801700ba1e0a2e2cb9f0a572bd40b4c5330229013613b801501e2095c0b4864f0e122e6c34681030a561c2412b8b9b0206403c7a1855901e217141f4868319ba1454116804900991a0e3418e6e8d1b09dc3278b9b002a05a43848f4304ae03c46a08ce302061d44396464f82d209dc29085ed002a392c83485690ebe17142e785370dcd17162f685690ebe0414290851d071e15ec80d8e711e86097412b80f10006078c0c881a503463f2c5f4868d19b5134e2f68e8f0ad2090a0b4c0150a4205a40b98257012a03c413b8b9b09a614ae5588a930ea21a92269c0150a422be40b480a50a3a15a40dec6510ae604520b9c3d91c4505a612b809504ba147429085ed002a156407880fd04ee15a4082817302d208147478eff0afa090c006801700ba016426e81911fc6030c0d1836f037a34d20b9cab11fca2c745908615164505a63278015020a15a413b8257012a2be412e84ed0a3a14842f6855901e23dc432885c50a5600c43468173008a388c0eb80c3017a05a4672879b0eaa339a0b4caf51fc614cc76e8243025605a44618cf909a633ea0b9ccdd1a02343c688834500de04ac0b9452b81e21e9c0228e2303ae030c05e852b15ea3f8c2998edd048604ac0b488c31802134c60147a7982e2f5c30a8c148b8b097407887a70d1a344c68285c51c451e9e39682e1840e0b82327c56904ee025457c8521002a15640788f7104ba095c7ee86810d461ea4208876d0c9e08d4116879b15ea1e9c299812b19e51e6e66f83eb19c1193e1ae8fdd0d021a8c208867f0bea1e6c11587ab15ea1e9c299812b0c9d1eae5f783eb17d91ea612e84ed04ae1ea4346891f19c634147308345025642d23d4c25d0e5a302c3d3c34502291e56612879518351e463d382530f221e946dd47a79a8a33ac3d2c4ef22751e8e76c8d548f4335441298dda8f3f346468d869587d6104434a8c2c8eaf1d5c6dd4797984a307460d8797183d083631c80311a2e083403886090d123f746f38de90c2a3452106c20d045a345468c8d1b0c3b0fac30e463997ca307430a8c1e8b0337bc6f990cd1a423094277804f1cc106f610280f10b0206f43c18be91a5e34c431c8d328f3b040c5e84615951a0fac30a479b97ae2f645ed803f02ee39ba3b5c03119d635246a6822d00dd1a3612b90ab045a1daa295cbf117da2fcc5f7852707d624bc29d8487147d0276295809c8a7714ec208409d813a) (ReplayFast.packedGroup 6 0x148a380d0b713051bde3258e1e8deb21fc52e840b14dd1ba67fb8a348d93225449a45f38be625aa2a3c53d010a151c271465f8dca100a30fc9431276101c4a0429f8c3e0a9c14f8cae8c3f35ac1508cc689bb271c4f289e90c3e22d2202c5ed09b9009e1288026855b08e415641e983d21012272c0c70de9110605d8440835f031c0d74463892a3e8a0f5c1eb0e010f0e231802e831b06341e144a7873a1c1a09fc13f1f11084610884e483cf079c32f4405894e1012262c31f098918a629f862888330c7420c46ab83d63f62354c1f9222d190e11986428d2b38c410f905a86a7003c70340a7814e0d4a01ec03d07c11a361f083d509260f9a301c603132d17ce50085f28d0f0b6c459466d9192048c492464f8e9a255a324d0630dd118e608b80c48c0719b44cd44db9b26366c6348daf1b4a136c6cf45f391960b3c46245d9890e28e20afca5511b2287449a815f13b9173e2f28f368b9b330c1508d66889f197422745b383e2232a2d8cd05045a302a2c0c0bb017e00a222bc33308ae0cb22b9c1fb01fe01ec03f85da8acb30a411c85648a8f01541a1454583f6030c084453b8a7608dc11a8c108a77363411c8bfc887f10fc11b822b1a1514ae5e5822d1935061e0c386d082bf17940af4519845e33fa289cab10456144a28ac5ed1f0e15b2289cab1045a2a5a1e2c3c509c514466d682391801141611a822b17bd1396558871489a7068c2e944cf8b7a0cb2257c6930ad912b62f285ad1e6a3dd2237c041173a1924014444985f60914364435786ae133c49c848314a110fe679822f1b19104e60782391bc110460e880af0cd50e3e191890d063e24621b0c33f0cd600a4062811705890ce6602825b04a63142070c8fd113a263c4ab82bd1315037e06181fb1cae4244778810901c2037a17cc4e71506144a096c12d0b610ace5c9897a84ef0a545624229944a289a106c74912f905c64d388ab08aa26c20b3c21511c9049e021914880df04fc3a5405d99ea08bc6ca4047815e1bc40c58330807f41c44ba402d867a031200ac0150bda15b42a3802d018e1c72016c0150bda15b42a38e0100de00fc016804700ba16042e94047807e00542f6856d0a8e3804037802d0b0204142e98003008e0e5a04ac25d04ae34ea036c03100d901be2e385d90ad9017602f813b072d01662748448809b02545fb403f805a00542f68e010ada00fc80a8083009900fe00a85ed0ada380401f8277005a3d0c2ac80f100b2426c85783390a321b64303805d009216ca02ec03100e101662a28058809b151c2a285ed04ee3d0c02b85031d263fac16f403f802a09dc0168f430ab203c401f8547009a424434690b11776187428c86d90c0e00040a38f8705be080438e4059840e41dc00b8a692016140a026c03f0a92151c2e1801504ee00b480a80570106140c7c3870305bd011e0a286f6807f00548a5402d802a09dc2ac85ed0ada00b4081805d007e37d460e80f1006213a411c84491a32431402380710c121b6c28c403f802a00b4081805d0bda15b413b90610a8a2be42ac80f1007e064402680590b8a17cc6fe40598b9e3092026c0f10f1a17146ac403f802a00b4081805d0bda15b413b810501fa151c2a28af90ab203c41d28651007e171483090c7009a17640788dfd1be2094c6f2806f0a0a43140a0801700b21d1c198818f0d2a29e46fb406f8096426c730403fa0c2431c02680f1185e306c27a879704a602947298a791826030c060803f06622f940c78228809b03c43c6804d1ab1017600a85ed0ada09dc0169061020a176402e806f218a016412b825d0b0234c2037c0150bda15b413b802d20c201746a38103095e156407884e504ae00c42248cde80bb005401681030bda15b413b9061020a03f42a385450bb22be42ac80f100ba14148628141002e016403784e509ea171410285d901e214dc39687470662063c53c812680df156400a827715f217b42b68545005a040c02e85d9020a431402c8017001a14140a0820520c203f42a380f10d5614ac12b84ed006215cc0b387471d5a064419883dd1a96063c7e58d570a4e0fac037853b041605c20b3c2050bb203c412b80310ae6350c341874707d60cc46a5818f14f1017683080f100ba139427a816703221714078872d024f095c093416780ba13d407885c520c21454106803f807e059a106c2570f39017683080f10a562f9c02e819104ae18546a5419187b2394a02ed06117ce1aac07882570ea2350a016c01500ba06442f6856d04ee1564078820d1bea321c60e8511005a13a483b8449002e431468c420d802a01740c885ed0ada09dc2ac80f1041a431400b9077067210fc857420d841a0acc21f8338856708345cd843f08dd08366fe90af173612b20c8c05d002a17b42b682770ab203c40c8851120ee005c862820d09ca097c61f84d31781083612f8c848323156400a82770bda15b402e8ef1212217642e580f103221414862801701c241dc19c8c470c3a0cc417f82b30eca2edc11a838e8323156400a827700ba03c40c88b9b067218748588bb7071d064612f85cd0322083417c8615009a2f0a17cc04d178908360268bb880bb005413b85ed0ada180c02e90dd0d1a0be462a8253041a31ea17cc25b21a208362e8859301fe041c2e5820d05be0cb417c82b51e5908362e88593008603fc08385d90106))) (q (ReplayFast.packedGroup 6 0xa0c13c835b04de3a14129853b08ae2b1408982bb05290a1e154845503e2144c105806b0a1e147c14380dd0622433c0098279068a154c08a40dd81ba40c453d8e310e7238bc34a82970a9e168408a42a9841601ac45d89cf13f60aa433a86730cc21b4c1d089f90b56447c29089f10aea15f45e9812f1e4226f21d0c5e913f614e418f84670b5a11fc2dd85970b3216dc4fb89c10a1e3f0c21683aa8623383c7c58074850f1a3c4e589f51d6614e418f86771dae1b7c2dd8385096e3cea13bd11f0a4215f47b48bd283c7038c13c4145a0520a0a088c3171d3d03860888ef680d7193c0a280e108fe01ac4c58a0b12e501ae60090bb0a22082c28088b30a4601ac00a8868828b078c3b3857b131e04fc4ab877f01c210ac71783cb1c420a540ec81db028609dc0a284a7131909de2c584ff08e6406c271852d0c89086629c82039dae16ec2e741e381c2078c5e9820b0eaa10ac08841e38a2616141018015041622cc434806b03c60c4460341119c5e383c225844d0a123e2a070c64f022203842ac80150bda051460085111b5a227427488670432190c1318278828b40a42bd876704161d52070c1110c9e0514288876f050603842328982843333e44ab85c71d063e1c2c982430af625a44c389291f761bac33180190c460a5426a815c819300c41aa804909ee1b5436c8e1b0c0e08640648070828b0444741864f028a1d9c4ab898b131a263c4b985391fa21aac4c48a8911f905160888e8317a6082c3aa813f050609e41ad910d04de14ec22b814504ed0446327858b0b0a107410180150a3a14f41d0876712ae262c271813f02220a5c4b68e3112d20a1c6b184b71ab90e8600a820b11662774434806b180612dc5ff42038b16148c280850d0a260e8410183458622097c12b825d045a16d466c834519e50c46188843904be0d145de450d8a46140420e876712ae263439790311c5a263c253c5390cf9107656584730837045420bcdaf04be095c12e8c691a560d146c543a18a4614048674341864a0d0430b43858a7215821a0c5bb09350cae27f852286232ff412e8c0685f3175414b42f598be097c6c742b79e5e2662086c10d021e35f2015c02b04f70d0413cc79b04f1045e6c182a119a9039e7e1874c8157096c64c402b85be02ac0469025002a09ec08380ff02063c64875802b06020ccc22b81d102820adc33586cd1c2e1d7c23f80e708021554809827481cf1ba4188402b85be02ac046801504f6041c07f8103070a0be401581451c420314195835b17660bc437f402b81560e1402b808b00560be4093808d002a09ec16f857d204a03fc0818f19058e129c7eb8ef70e8e136427882751d16163438a8e3f05ea0bcc1e98eb50e22039c26b8116870b02ac046801504f60b7c2be9025020e03fc08190f11e3243ac1c280430d4200a420d81951df609d41788296870b192c0de82810dd210743464363a14a3792195c2df065609d217ccda921cd057e1508d78822f1d5414e8767053e045c876855b05f1039e031835702bd02ae0558363002a039c13c4241882e097c120436384f602ac2c7858704c600741b1871d04da0d6c28684e286c70a0c07f83630d4209d21b1c28301fe040c16f832b856e115c14040e78b1e0e84021808500aa0d8c073858f0a7a154c32b82750a66151a177c0e70931099e1338a6e85db323c12f8dfc84cf115453f8a66837b099c12f81bc8503311c1c2422589b23a5c24c420185da0cb204ecca3193632ec04e8cbc81d708bc6f040ab815616341ce80eb1e020a0a075c53d0b1a12bc14040ab8b1a161c02b810301fe041c03f82df01d605147178201018a04642b980290eae02ac0c582250dd60bbc10940eb85be01fc08380ff0206015c075832b0f361e5c55e85730cd60adc3c844dd8b4a195a195c07f09c903ae16f807f020e03fc02b879b0f2e2af4075827506c2091419584dc81d71e5c55e858d0b0e142c07584010a5a138a26ec0570f361e5c07f8abd020e0b7c812807f020600541ce8127058e018c392827506c20dfc11f80ad048a0f8426e83230f3a4384301479d8416432a3cdc01504f51da6430887f08aa21f2174c2b505d2031226ec74b09b91d5e00f875701891c961b08275015a1da4200872485f30a7c17c90d88f23005413d832d08ae09140a2879104e91e5e2aa85028f2b404c20047919b52140a3b4c2b50baa1da4062476f931626344c284070edd0d862be83608f1b10b41e541a3834e068c06247839f923d0a31cc0290bab044c31c45c78baa171c2c945ef8bde2ca2164c8990592226a3b6c1850ebd1dae38e84e28ebf125437e42d985b2259a347c9f9117a11544f941ab8d1e06aa3abc2c503160a5a3aac9dd116611544ec41ab916a0b6c4e3411788fe127c249862f13ba295449a88d9149a05e40d5402d852a045c089802d05251d36543832e85970b6416a82cb11811a3e16c82d5119514b6296868e8deb14b42a884e2857b1d3437a415f82be282c4e28a2111920af4492474d90f622042048a5e8e97278c4f5840713d11d264b0895b080e258a343c1270785193e327874d0d0e27123a3d02f1fae154406746eb84861baa194c329063a274a39bc73714691d165f189968e3b14cc29786568e2b3fd432b470990c2239c20688e48e0f27ac435840d13d11bde37b8b9a883b136420e470389b2) (q (ReplayFast.packedGroup 6 0xb1c217810d014a3b9c2c0801309ea1df41438792814b020c73e8f0d06d610bc21681ff02523f0c23b832f018e1c7c0528108825312d4041836b06d20b1c21787430b1e163408b8959132a25d47e8899a822f3c340ff8e7d08b205ac09a8295026e3f4c0098be10e3e312411882211cea091411d410d896a0da4217842d01063c340ff8e7d08b205ac09a8295026e005408681171dce160410382050996172c14c41179cfa1d0c7e18479065e0c0c2cf858f018e30342718ddd09e21734156410d81063c340ff8e7d08b205ac09a8295028e03c4613858f022e37fc11c8cd5184e043409480008a0f121424389a8889f113c2d843978a0e0e5a227c25d2199108e00f8423089d14ee54886b8871f012410b432986520e3a1c2c31f1e7501d61c280748a272f2c11c8cc681d703ac684447b8b9611ea288ccc50a1b0a846b443838afe0e0a1b7c49506dd14262f28b5684e714bc13945058a7a005441844fd8a7a005440f44f58a7a00543c74047802e011a237c33d08dd12ae102864687e312ac1f8444989fa21ba17ec44905f904b6168812c884b0e04256438583a207642124325978a08e4647431781ba0362185c31706160c9450742c1870a0b0226fc7950595112e843886c84e709cc82943838706112a26ac3031bad0e5632283ff0aa20e52262c93512621154446431b80aa0c6a253c4011e86129a074c0e90dca1912261c03b006e30e2256c0e908050efe01480e9077d129e1ff83fd01da4312252c33d0605119e50f8a57064224da22bca5714aa101c521444d8a8218da074c0e90e2510e67028a36884b02bc32e441f830a11da20ec295026a05aa20dcdc5045e340a20bc9c513ba243c35589e08823192c70782ca87cb095c652433985e60ce21d3cfe50f1215c21d0c3c900510e160ec841086b30d644c0831712c90dbe2128a8686b30c9418f8954868b121c3b042c9857e0722154c4c906dd072615482c912a501ae03590fd00d63bac199806b068a09e48128fbd1dd607240668281048609a41f285f2868b13240354341a04a0a0a19cc5330b490c464678c6a85eb175414a42ef90ca2614204898a80d705bc03542d98c9609e2029c0c100a50b2e2aa82ca85a71e8c12e82571a6d0b2e0778274857709a413c42b3880209e2123c24705dd013629b804c853309e414180e304e909fe27384eb1b6109be29c88e882d314bc0b442438ef61e0417a421d91b614e446e41b583f604220acc5d50531054629c8a5481a3158c068859a822305640aa8bcc819f14e42f0871881932ffc0a98cb481230da44cc406b80d6033c7c381b502a2033c7418f87012201ac0888961112e258c0f880c912aa254c12189650a720c7c1a384c3212e257c23f89591f1a1d22064c7751b5a300415680c909ea33e46cd821d1c1d044608880cf012201ac13782d71e6625d2137cf33113d04460a880cf012201ac0888dae82a3033c048806b02a225944b0889708aa25742d5857b12c60e9c29c895506fa0c7c3a484df12b5055e123827882a3054403580cf1f0e06d20a8c06b012205440ab88a71152226c4558317069219cc33b86d30dbe2dec25b834082af0b240ab82d7041a25fc4be898121c60c9429c8977080e3e0415941518122054413788a682a3033c048806b1f72044679982b6819f024403580cf02222584287852112c6225c3ba8acb0a3e259429c827f12b625546d48347022a1be44af41118576033c03585210a1e0244164857d20c6054445388a9113622ac18b8111212e121c206889f059622220a8c2d702a225fc4c083250a7209fc6ef897512ee0a0c232833285930b6416442cb81be217a0a8c9af136214e40a842bb819e09de56584171b5e045412f825718d234ac0edc0a301bb09b483b40cf80d6148404881db019e258444b895308aa05644ae90e315221d241cc828d1831033e28f85210a1e037439488a71152226c18b8fad0cee1b7c27188ab019e0e1206ec2d905ae0cfc06e820c83b701ac290809103b6225c4b182bb12c9076e13b806b0a4202440ed826f9152226c14388aa83b709dc2c5858500d6147c290809108aa09bc3c7897f136626942718fd113561be47d381d103b614b478f426f84ee143c048806b0576260420f899f0f2607c4372826e857714e47dc427780d614842878091114e26bc4be89b103de0c5c29c84ad0b763b5a067c40d080e217c44f88a1077a033a137c521094a143c18b841f04de05c44cf8bad050509be75986770dbe19cc3698539070a3b5c25b8f7e812301ac04882770a222f4c00982a9043b3a0c2be8279223e0874134826f05060aec19c8105051e0ea41d58581085a2a843c142a985960aa445882cf115d0aa616d82d3137509de048806b04ee1414102852115960d6c75081150b421e1419682350a6d09de85d8ea11596106a129c5450665033e37280ce812301ac13b825300d60aa47418bd3050609e41ad826f0416024445882cf115e22fc18f853b05772b1415d8456812308dc04842a984a601ac287851304160aa445d88bd116217a40fb88bf06b20c7c1a4909305c719cc2dd903a85530b6c16989cf1376115406e89ca81230b6c1698157139e27444dd84551396274c8718f810a72272404882e284a701ac13b82a90416094c45e88b1117e0a1e75986730da60c7c26284b716f5094e1438e8317a6) (ReplayFast.packedGroup 6 0x7240c58103004203146358c6718da30f463081598ab61bba062c18b015e07240108159018a09fc01c83670d12190412f80211b6233fc117867d0f3105660c581030392008411e803904be36c467f85191e2502be0c58103020e03fc03d807f015e09443b240c59b22365c2ad8d94815f073c0e4807b00fe0acc10480ff020e09ec2ea8029020603140e880af05f2091413c40c584120314259815920620e5c16141cf839e07240c58103020e03fc03d807f004203c4143821f18cd0a1e01088cf01fe041c128825f1b3a36ac67f8da1151a17d436a835484a3082412880ad0c71087e1048c6b18c62ae46368c3d0ab6175430a8029015a3192108c55b0a31073e0c581030ec90726081818b04f209a43b2418b808e084413c827b058e041c07f807b00fe062c0e7826d03920b241b0828705f1073e0c582c7004200547c382988317011c0e4801506b6062c081828a831701fc023821100f6041c07f82c7051e00a413c821f002a0d6c861818b039e1cfa145c32d0501084616382050412004c394877d057e12c20ddc5c90b8208440dd4287803e003c12283ce84e303c427b84e904e1021e02b839b010d09c65d1807081e703cc3d2425580420a0a127c0551105022604480470115027e04f8352849b451c1e1424b81fe0e42123c53d002200648038716837306e47e182928463011c141418788fe4462052c06300d501d60c380d88043008400a90fa8043041c07f8047002a00841188fbd0e4e01d4548802b048e1cdc0528da4848f011c015807b00421c9c03f8075020e03fc14780290a3e15f419f81030b16138c0b4852d015e0b040c58b3480eb008439381070462011c34380ff0206091c125822500ea3ef402387370a3e00b42718525049a2ac43528b4b16620d34277835f09f20a2c319424d82d21d9203ac225048e008439381071f7a03fc00a853b0cbe01d4374829a80eb162c2bd872b00421c9c38d816900e9092e1188047020600ac3b142478042041c7de8231008e03fc081801500561d9437b83ff0e961dca11ec77718c108c60108223808e058a03ac10300fe1c6c296807483ff3e8418b4163835625d444f82d712b10086023868702060f840ff81630042088c28f83c503fe058c13d8a79047a0452010c4e100420f52111c047002a088a0b1c493008e1a1c0b142239e321c0c1ea41ff808e1a1c07f81030c96100c54a8f0909f61534111807f00f608942e886490b863b5402382310052081c00987290ef21dd416683e703fe3c6c3c34231804a138a112c0470055088e07f8403002a41aa0fbc1f7144e07bc47241f783ee16ca110ca2711ca0b5c4f442138b5e031a0ffcc6904aa34aa0f1c6e5224506ee15c82228323291c50390751421036e06d8a3a830f14cc1264181943a0c7449a4165943e24dc527831514ad04e615a8079018904de19c80d8826b097c690411d8a3e155c09540b99bb234141198c0a814b197c3744083840a0184014407d84e21b3a03cc2f105f1011e09b8103026e020c32880a502ca1db405c849f03fe05b409b80ff00f201f427290f5010600543348139026a09e41108047065a0bac123811c82cb04dc0b280a503fe03fc13d80c504f2078c0c04137814a04dc0dd40a5830e040c052806a82d70c8c19440a5814a05ac2c783aa82d702940ff816b030e0ccc0638225028e00540c88212844b02f406086688427135c1ba8cc91ada0dcc6dd40f581ea14120c3c1870426076407f8e908427061c0ff8e4d030e07fc87a818703fe12a4109807d0666031c125808304f208840528015037a0a0405683e1204a1ba2110c395015a10420d1c0150345084e0c3806a83c7098c00e418785ba09ec0dd8333018e05940ff80ff04f203142b786a1030e137438e8224835f3bdc13a82cb1409068e73386e8832305ac09c841c831b40bc5da857f1cfd04de0ff816b035e110413c412984f6068a08ec3cd061d011e3348c4906b613641e68046822f3f0c745824f0b3e11d2086c1e3021103ee30e90ae814b10bc052816f0aba03ec06180b881f70054052816f010603ec2ae84a303fe05b409c813503b2074403e84a9085e10b47418f87052a11e419982fb0606031c1df83571bae04dc26840fb86560f0a052c42f014a03ec09480fb014a0b1c21781ff1fce01e403e80c30946196c38b872300261c843c9878b1fa21df207dc0a5085e07fc16e9137022e059407d8333018e0474086413796c2331417a850c821b0d5c08684d70a2103ee08b807902ca02947f3842f226e10b489e82dd03fe00543908333023a0d5c09b80fb07b202f41ca846f09a2135208ec42f085a3f0c149811c826f1c840b282c7026d0436801810c826f07fc07f8137094a0c0c06281878316061a09bcc7704be105a08bc0a503fe3c3408b8e230211045e0ff82dd083a10bc89b842d0b1a163c052814706da045c19980c70e3e06341918357026d045e0ff81470e421c7c0c6833306ae04dc08b8358826f104c6b48cc51712378208ec42d1fe607fc376811d0da104a635480c31c45043607f82f4814b10bc0ff80831cfa05ac09a8137014a44dc0868ee70e461602086c42f226e02940418e7d06d210b40868fc308f211dc2cf858f0e460cbc1d881911c3e084a086c369085e44dc3a180a501060dac2c7858d022e265a052c1ff010605ac09b81351cfa)))) (q (q (ReplayFast.packedGroup 6 0x9ec269416984f6195a0a7c27b0955051613d85d2800709ec001412b84f60d92053c27b014d047613d81e0823709ec0ca411984f604aa08ac1790bbd00d67d3842121b5007e13d8035164a3a9c16e80470a7a045414b8011003e046428084e30a5205a44528280822b00d459282dd008e14f408c8501022a138c2a9852f1e923c2473d411985ba15f40238144822b09ec28086b5022900d6196803506650446088905881ef09ec08c40f38dd2005443740dd83e207944a040918cd2024204ed0810d7629ba048c27b03f2176a03ac57b1f4d013e021821e804f1bc41864005823a013c65c8005198e09440228cbf004e01d4048824f1796129c15482ef046a163c6594091809e32e41b480f280eb013c65c8251008a04740394027809e32e41288045023a009c039c3d92289009e0028cc7009e32e4083852b04a232fc022811d197a009c1cc8cc3197602741f58e6d011e02441ee8ef5198a12dc4ce4027800a331c0278cb9020e14ac1288cbf008a04746648e2303ae095c65180a3011e0374309864503aa131c1774005997e01d46628073179600c428785131992013c65c811d04be30d402282571946009c0478cbd0326149c07b86d50db21a2c30386bf085a330487b83b30772001480c807081ef01cc28785131992097c61a82571946028c06e804f197201d40138045023a023c30986451cda156c2768b13029e32ec64d8369226501d603a80f39992013c65c811d04be095c61a8ca3008a39b203ac04f197203cc6644073809e32e4664807300ea03ce1ee824480eb013c65c807506d201ca03ac04f197201cc6628075186a0f6465f8043023a33242168cc321ee12dc12b8ca3011e028c08b8ef5149901d612f8cc880e73324108804f1972010c08e8cc904be39b461a404f9992013c0398c3504b20aec6514073999201cc5e5804f00aa095c5c28ca2809f326c03a8cbb19923f7433f85f507da0fa465f8a8d197a013c70f8210809f01d465d8c9b09f2013c7ee867f0bea0dec2198073179632fc5468cbd19861d6466086850d7a0d7408e80c7085633141f384b701e6046c81986fb08ba122c0c9845a81e701d465d8c9b1fba19fc2fa8cbf151a32f46648257045e328a03accbf1936332403a8159198d01d60398bcb023a33241ce910500820912039c063199213ac03a8cc70a26097c12b8ca3156619fc34486811c3618242fb8b191976453464d86ef043a29d4039855b01aa39cc0f68f2b01ed01d603a811d050501d60318cc9018e15a42b58cbf00d6095c6518075193603cc61a8589080a0e9a03ac27b151609a400b81bb00e9047665f805982da002c02c83ab02da002c2c7806a80b309440b6800b179600c40788059073232ec025811d193614ac27c80710c0217d47d98a8d0499047613d816d04a201640058015199201ac08e821080b3002c5e5803101e23324663855b00b2171464d8cbb04ae065a128c245199109361f4851b197905b6664816d0206091612f8c3482db0054664816d198e156c289898c82db0054312801520d6148c035852b0b2213fc0b6421184ae328a0cbd14d194505ce13d8244819f238c473888f10c2033c47440978676113202ec351012e065a01cc1030042017436e83d1049a139c01c802101e2194c108868302e60fa425a803c849b00840818310849721c41b482bc848b38d4081809e810b002c042423d844a0a0a117ce8b173640dc356421f80ae0e6c044421d809208cc730421b87ca334a07dc3b701f5058600884228037006c0b0420980163cca043c043010d06460fd86f282c30034212415b875a11a2093c04705bd036e51c8481146500f606d808b0016011c081827b007a3c6400a86e907ce050c2bd8f1b07261364346403d8206022c06d801500161ba4125857b0016011c78c812708a63ddc1c984d90079049e21583e68117002c06d8043008e022c06d815b008e049c228415b8af6036a045c1430115036e0058015142e005400580db008e41b416d909881b7011c01581030016011c00a906d142e07bc06d812f0dd2018c0ad86c903f6134410486750c4219840b08455093e16f45428f9b052e298c0c8415b8016011c00a8a1700c641b406d812f02b61342104c3b51d66294a0adc1ef06323af40ad41d188fe0f8c3a141cf806200ec5e641c989d213bc6f641af835e17a42f28a72835f28a42f08a2a8317127c309416d81e23b5421441578cba3d6208ec3b70d8209a4253853302390466095806a820f008412640d987120f2a062c6fb00d5002634585f500960fac004837880b73bdc165805b035d02be14182790a9609d2056c047002a087203fc30b00fe274c18289c280ff0c4c18f89be806b01fc0fc858f02da42f40ec802d00fe060c023853d006a14741414035867a00d439f407f83f242f4023853d015a05b474181d900fe08c4814857902ae138a03fc18300fd02b611880470a7a17b419e85870d2616fc06c409187fa09cc1ff407f805a0bfa03dc00b00d500de1d5800b844a02bc0e4818b008e040c08380ff00f601fc01080c5024e02446b28d9d069e33fc0278dab16b231b46d887650486194c2748037015a368404b8a8d0d2217fc320800b04360a2410740ad840e02b429a8b9b0dee00a47d0864b07ae04642354091818a07240c581030042005412f8c6b18ce0f442ad8090818b) (q (ReplayFast.packedGroup 6 0x8e05088e711d214e406481f711960284473802311be2de429f80af19f9008e05880c903ee232c47288e90142239c39a8061115a008c43081fb017e02ec072831f037e1424463867303ba1b4c3358ecd11c63edc2d181ad037101860778555059603340fd80bf017601848a840cd81420a0a064ceeb006a40940508861030e239c47480cf019a14e405b848d192d02be18f88e881431cd434985ed0ada1484468403b84ea00ec0958f87229601ac005839b008610bc29e9119057a1c1c32f84ad03961d4c38480a1085e01ec0918247006902862f985ef0e0e088416b844a807702bc7c3914b046202bc2168f87229603240508df9199e17cc0d5803b054a17bc71788b513ca27a44f58ff91e9607dc0a584f3088903260b180af1f0e452c095807b1b46039c064815300160e6c217853d0f1a366488c8769086a08a40d78ed1087a034c32f8a5881cf01ec74188b5054e10bc6c491191b4e039c0b340af82563fa41cc80eb02de02bc0b1853b014236644708435085a368a075cfe9019102be0b780c9053622d2053c0a320f1027e144825f04b6304a048c7a104ba3d8a046c2bd04960f7a045c52f0a66046200fc58f004202343a9801f1d1a02bc239851d032d01a68a8803c80af15f4324405188724494437400d802e003408081031d6e046a017c057085e01a4028802f044a06dc2168281014e045c0488de304be31da034d137005500be081842f085a015c028802f0086031c0398173009e027c1b481cd20f20c6c046813303161c3c15181ff02ea01a41778873089243b420d8d0701d612042cb85a7147e291c508833707e101a66e98dd71b92438422f898880af0144017842f2232015c04585150495015e028802f085e4464002842d1d06010c0638dd51b12375c0aa81310736015c0c68087073e01a4448413180a200bc098800480a301441cd82d880a3010c02880c7009e1bd421840518086014404441319bb236fc6c48131054a00ec7fc4133a1fa00aa098cdd9046e3622088cf87068502ae1b1825d0155021604280888193416408880c882573f9c03540a586d20bba050c1311b261d8c6d780a51802010c09580a1011e39b405180a51802010c29e83690a520a1c12e8d8a826309dc6d68da5014a30041ae8daf02b233e402a82571a5645341db8b8509b504ae0528c0102061d8a092c4cf036d02a61e9846d08e2045c0544121817619ac09440dd83c206ea068c16d034e0752049c1531871024647c81d080e70114039407d8e8a00fa003cfe10c7e001c3a0407b80fa30cc03d8ca10146081c65b825d196602945e4804102062cbc0808eb7023604ac3a9809080fb097c65b407b84ae32da03bc2e701461d3c12482971fbe06ec008813d028a1cc2030c50b00c2053a037c1a5017e02ec335814480d307ec7a980c70b0206da033cf6b04a100d603b84b500ce01bc03d8069111e115449e892d0eb6024c2bd82c7006a18bc493407b91fe01ec431806f058e01dc0338927125a002c25a81210c3e1d6c2c6858f07520e041bf85651caa383c25384e30a6201f203dc06f058e01dc0338943055e249a037c067128601dc034888f00de246c49382d1076a19e436580d1098201ea068c92700d2223c033894300ee01bc48d82d1076a19e4365892d096a03742f3875b08aa24f42bd8035097e024e0f1861e806b11fc3a1803508420e0c37c406f80ce250c03b806f081a01ee496807b10c501be493806f00d2223c03b812105b623fa037c077096a01a444780dd00ce250c22a893d125a2a447178f8121c60dc420a893f1276187c4a287430b2e14fc7df90830d6e1b0a034c23100cf019c49d849d1259019e00a886301ae01dc20483e9124e17ac19a81f50eba23fc28b888f125a01bc290893d01a2018c033806902763acc31782450cea19e4330891102de0b7448d81330aee3eec2ce9075026207141198285124205d404985f90bf605f430c823b08c2049470f8ccc82770b1c167911f0afa246a068c0d700ee102415882d5122101de4a080d100ee2512068c3411281020629c838480ef00547b7886308fe1234493893f063e150c316406f924e011c431807700c601bc48d8a910b06438c1b8839d1276084424882c72052250a03bc92701a201da037c04710c614f4031808111fe0b3c108893b1f060df42e8806f0959034682b894102de3c3473e82c7124e04ec068862e8277011c431813b0812159c49d40d1a0ae04ec23f8f470e8501de4a190fd00ee0dc4023886302762504068893b088e24b2068c40d03e617a406b853f0b36034434d869f0cf6444c2d48944842307cc06b8211087a1c142dc860d0d323d4403b421187d203c4108840920ae2502100c20102d10a265e3825d177d05de0bb83e2850f399402090851d6e040408d427f81463ea213dc1230632001209cc139005909d67f4806a849309ac124427381fa06420efc10300d5025e0ef809684a3077c31841c583be0712127c1df0c69093602388c2848b07cc8884235882a4232117c1230009087e36e822b046e347a10ec22b046e349a108c8631276102c4a141ff84f618120fcc27b0e79027e13d809e83db09ec0ff413984f604e20f0c27b05d101e613d8078826f09ec09b41d784f61daa03ec27b00f9075613d85dc837709ec17c419784f60b820c8c27b0321065613d871c82db) (ReplayFast.packedGroup 6 0x961418009801200bc08d8de509da02540128009005e30440788e39215a012c685914d1b8900260238009006e304400582250e023632033c08d051900de004804700ce008a004cdb901e200246858037182201246f285fd00cf00140a98ddc806f040c1b14009806e0024608810307c100de01b800b0012304201bc0fb020630440338de4801337940318099006e1c2c004409980c6019c1d2914d0129019e0318009018a45346f08d3b07b6096463c40099bb236e460880331cde1a04351867f0bea03c46e2804b20f617f485f800907d2103c1bb84551bb900260048c7907c209641db8d3a801337646dc80f11822012c2fe80331cde1a04351867f0bea2d9405880c1018604246f08ec11b9e0fac004840f125e0ddc04d809903e204bc033410988fe0f7c1db8094818b44cc23f83e707be36e460880f1077a095c3a88d3b0d82342a046c095004b0314002829f054a00946c6808d1ca20512046c2a51b1a082c04681951d5502360ed808d086e05a2046c13903b6028c276826304d2342c046842f035236e44528fa9052a0a5c608812b20121b5a046c1391bb2028c0928db900e641e4065864503fa02341b48108824b028c1ae8fdd0cfe386c09283df1d160bcc0b4412b9fde37141558291042e3df40248c10824b401c715829518220aac1c7411ba17e046c6f241239b1a007c7ca827d087d046e15d8094803f007c28a410f84f2010405180150a7a09ac01581ff054606947af409383b6452a043c279018e125a03cc09300d6024c633808704aa323c03c8c388127024c043835d0b1e08f419283ab04622272049cc8d0126319c0aa8c388127051c049802b1789021e61c808718720a841538c5b18e2046c6264087810e043c63f408798fe130c0148123028e04945e28c8d02aa319c2c78087191e3fe464141258052048c0a98c8c82473f8427480c7191d021e1128086821f043c2168c8a82370b9c19641198576313208bc65b078214f414186e70211042e29c8346821315648a584fd0d25041e0af8cd08203000c74f40ef8cda271203fc16b030601fa069c5391361022622e90f9068a120c4844085824a0cca02ac2bb1ec100a613c800700520154083802b092e08c202ac043020e098c00e821f00aa021404480d3205500a613c80c71ec209a4014825701db3bbc6fe40299a9e08e45f8400d845a3272003c0ef1a82031c00382bb21ad001e6f7810101de3504003800d1b6a01dc6b882a1199500361538cca800f37bc0068c190062332c0038dea801b00346da825d1bdd00360778d410206332c13f81930146010406381c9040e003407680288203097c63f40ef84ae37ba076c10b120103ae0238022802f14d424c400f802e003c04240cb808a032a063c58f00d6007c12a4027818e011401340cd819a423422f8f3881d330846fc40e7864e08ba06dc2d70c7612dc0cc400789da054c0038ce881a717b425740d185060344035800b131903464c689990b1e0822067c2410ae20b4a064c3690191033657f8f8508d103262498f04818b09748524079846e3e5200fc521003d00960e98078803700940b040198032006a057c21d0ca502a616382c880f3071c03c4097840e075a03dc3bb094d014603d82370456327a01dc53d10e200461dd818901d20db41ef4003800617644964003896a03cc008800322a211fc06d81850b960dbc40681f900a205045438415151212dc5018a3108861acc33d8a3906922852001c47f096a03cc06d801101ca00ec25c84b7101a000a01dc6450b963be2001c015146e07ec0c2800306e203cc0fc83c9078e0fdc01d80511dee28c41b7813d0b2a280c0548f1d0aee26d4358809680a3160437e403b81ca064437e4011896a03cc21c853d01b612e425d84b708fe28e42438035015e28c4008803b06e20b1c50a834b0cea18843578f1d14060b741638023225a3bf201dc2d901e50046079853d087202bc0c285490076441c0648011080500ee079853d087206142a4803b08060144008c1cb01da06c400880c4807714f4057803b1dee0e34035846300c606140668041150a06dc77390510602008c501812d142903361d080e88023072c0ec8613002203447cd40c99fae01aa057c54908422a242e483fb07121be2050c6c70d8a1884313815d0382066a040c6cb03d62bec337862b03ca0fcc0bc8469029a0fbc0e2406181ca002c1be8edb0ace0e8c55090908047028447388e90192239446581f7004600d47c88f2515fe0c8443086730cee3b2c36986df16ea23440058539060e0204766889f118e16542dd88e30abe063c28783ab07520e041bf909b04f2089c1b5833305f9008e47488cb063e02bc011823f1196032447288e90142239c7d68b071d9619cc4308b750c9a07ec0728061016214e413040af804608fc46583350192239405088e711d2178423f8215015e0fa429f84071c3e3be420f8edd0b2a108446388e106123eb484b86790ce21a74332824f05ca10ec0e183f4815f23a405088e70a72232c474831f0192028446f80af0e12218447488e51196239c2f08fad05c6109a057c0c911ca008c11f88cb03f602bc0728fad0ce6193403080b104c1008e06488e5004603340fd80cf08fe415410a40cf819a07ec06780230192232c47280a111ce18a446f80e500c1033e050826f11cd0186084800b11a1))) (q (q (ReplayFast.packedGroup 6 0x6c06180bf0176000c86a80370e6d006e00385e700622854492801b090600f450d401b8036003c02388c9124a222c05882c7097a03bc050401b942a02f4060804700360a72018c0070bce02c400080470062008c001803503422752018c00f017a030400380b101ca0b1c01c80310776183c2e5803d141600ec32c817508fa041408e403d8c1e1534000847f096e3b7c19880ce8073003c1638007007200ec1ab8a0a807702f406080470036131201cc00f058e3acc33c862b0cea18840588001008e0c7408a88d701b6276a00dc57b0036248c1c58052800f02c400782c70016011c51a88d9143a11941da85e9126a19e4338862b0cca001c526831514a9001e1f4800101e2103c35386bd001628d42328935143a011c46c81ef08ba3b944db803908fe3b7c5088f41000d00e60d089dc806f09cc2bd838b124500c60729094805b02244d68345135100ae00080152131007e061801e805303f405f806f024218f2012c0c7004a2efc12f8c12804b0134049802518160134014809f008a028c73680a700e60f7430980b31de62bca012cc0b002a0024609855b004a42fc0684029982630240048c0b02b22f54012c2bb0a6d008600580de801b0a0c50f8025149e011c46d8021001a295a010c001001600a45298025149e13f406f81fb01e6068c17b80bf017600840bf81830106284c26f817b13710086014800b09fa037c0108b91060200b2010c029004a293c52b8021008e002c00088db143e003424f81fb0346069418f802c804328dc0148a5310ee295c2f1847f004a293c24f893702f2106450f400d801a00845204025946e132450f8025063e295a012c02514a607d42f58e090cf21b2c0158a5715f624dc08b8a36804b287c0128a56805f0eec23d860e804b21dc02388db0002002c27e802503f6037c0c2849503660c041fc802d83f6011c46d8001001613f452980f3034604040fc80bf0176055a015c0f11296124c01d400d926e079424281790bca00941908aff001a19e443b861101ae079c382814903d10086012800d10ee07bc2f284671c1219e430889370cde1b2c57d8a53146e00ac07c8065004202d431583e9091e293c23480cd090a067408f805c8057035c06a8a411372123c200815b149d008601285e508ce003443b8a3710ea008406b8a40804b07bc2f284671c1219e431586750c4224dc012802b14a6036c4ef402b804a05942469118804b0094014c4c9146d009652981ef0bca119c70486790d9624dc0f58455149202c419a80b710ee28dc00580252122290403a8081149d00960f785e508ce382433c866f0d9624dc01080b1016e21dc00590911a4a294c0f58455149201d47108235149d00860f785e508ce382433c862b126e05942478a53090e24742498edf1425007e000800b075203ca003c4891d8500060008021004a03f4102800f008e0b7c00f83328003005c0058f610002347c0058017184601240108cd1005213b400780f101fa0414003806d02a637e2003ccd1054e041c01680088003005c0058f61000e008400b800b1ec2003c014810501fa073c27680f100563274017820f0c7e181c00081531a3900be15382a11a0a33bc016c0dd005900ae024800b039e09c2014c02b00523482015c00f0056008466982a71bb60a846bd8fdf15c2044c0a240298056008466982a11af6005c6fe800b184a00c407680f1005203f41558105005900ae669800b184a00c400b80ed1bfa13a4107863f0c0e03c46fd815300010086005801500f2251c62682bb026a012400b82ed047203c47b286090db60d5200bc58f001f01ac005c225001e040c11182430016040c00b800f04f20214199842b0eda038426f802a801f040c00783e707c210ac01583bd0776002c00b80e10042003c812802f006602bc01c8cf700a205540564033808e0054068898b131e26244b98767021500be005804721d60364271402b802e409401e8aa90042018c10f8006802f00847c3902500d2018c00381030042046410f400f808e03fc00590eb020640940108a9f009e10bc7c381111fce138c03483e3002e05da003c007005e002c11281030086011c0078a9f0056015c126402f84f2038c61280150066302c12982b6800f001c017806b000e049a017c00b02060894126802b802a1dc403c40078056001c13c80e3005e00dc03b81b511ed00de13c826d002a0d6c02380a904022ffa015c00b044a040c003804712ae43c4327829b202234a2003c007020606f2003c0c7004a00ac003803384ba3092003c02b000e0aac0788033006e347c02480710c02386c7d284cd200900de01982ab01e200a412e8d208057001c15580f118160024019802501723414014cb771605009600a835b012100360638015004a0034023802b005e086c068802906ba03a4023801502a60eac46d402f8e5a3092006c01501a200340818055001a028c00a8103004a03442c4859106b607b4227400d804a0054068802901e201e411e82bb219a252409a800d009242e40a985fc804b005406881df189a0aec10f80212169007e05f8120801302ac6f2801f004a00bc6dc8009012a048c002401f803e08f4012401f804a010401780091bca0254736808f021e007a012c0251bca00dc6dc811b00cd00de6f28dd90012046c04a80ab03b6028c039856d019617c413c84010149) (ReplayFast.packedGroup 5 0x3f4094865d0602011c011800f058e0ed433986d300be140c0b48595093629842038a70800f000c393800503f6002c733800f008e36a400c802905bd0016199800502d6005c0044005800e266c8128005000e005406880b1000226c44848981080e0454001899f019226b2003c013204a001c016847f002a034400782c70002186c10980110d2e00ac29c848706d225f44ce853f0b6e143c00640138026260a003c0030036001c009401b802a14e40684007802a0344000800f058e409400280b1000e08fc023888b0c36006c20380a30bc2007447d8977121603f405983bb12f5007600280b1001e0b1c1328eb2803725f406982650dc5001e00180050162409400782c7008e222c003897d120e0c8437186790c560ebc0cf897102f226a41998fb6800f001c13c4013802a409400782c70002011c865806100f9001e000801501a2101c0239025001e0b1c005861b003a006c29c850f0752001c009401d802a034400084070bc200140589025001e0b1c01f8a0b11f625dc37082cb00f625ea00dc61b008e4094445801501a2003c1638219041a01844bb4013841a0df44bb4005a04a004c13c801b003a008400280248043000400a80d10006101c00782c7008e26044cf8a0b223605c200ec02f0942000a002c00f000a005400980d10a72000400d84070c36011c812888b0a1e0b1c00e820312ed0076001827904c60074010864a805f000400780150026000c13c9025058e011c865911b00f9006e007800b000a004c30d8047204a222c00a80d10a1e3bc416380d312fa241c4d885b70b7614fc2e7899d0a0e006c4cb40138006004c00283330502003c045871a804b0ccc1404021800a003c005827909fe09b404580f70b421be42d240058666002c006800302d6009400290a702a60da4075400980160022006c00b0756000a004c02504720022001c015001a409400140078caa23c2001c001002a000c003840708ae0054000800f142e011c30580f3058e002c010892f1d321ccc09f802f2122050c029402f9c4201d420a870d1479001e001800101e6005430580210d92285c023906d13ba0ccc13d4003801e0b1c0058047000e3bc48ae888b0006287449a909d0cf219bc0c08a5502a203345268a350037124c01740038016001c8ae80470036000c49288c9138a039c51040038016001c8ae801b001e135c02382df0afa09e4200909100063b941ab83bd0c9636a432880e5058e282c018916b09c500c62be800f0016011c77b803300b6175c16281370a72164484d40038002011c00a8a15000604041ba8de321161cda00dc00b22ba0cca003c651001e0b1c0008047000e)) (q (ReplayFast.packedGroup 2 0x1c07a800501fa02ec05f80470046000c00782c7001600540fb8a23002e0ea41b8800d060204a40908009013a19741338a670cce2822006c003001600140fd8001002e0ea4006800f008e008c013830d070e025c03f804d05a6054c02c4009800e001400780090b1e007a004c007000a02fc00080f50176) (ReplayFast.packedGroup 0 0x8705060014775800300021cec0024001800a07ec005810d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23713 : (runProg 6 (evenMask 217) (s23713,get4 s23713 0) p23713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u106 Z2994 106) 122) 124)
  have u126 := (R u124 (R u122 (R u106 Z3003 106) 122) 124)
  have u114 := (R u124 (R u122 (R u106 Z3005 106) 122) 124)
  have u90 := (R u124 (R u122 (R u106 Z3007 106) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4538 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),(R (R Z5599 u38 38) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2027 u104 104),(R Z6824 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3351⟩,⟨⟨Z182,(R Z4873 u38 38),Z182,Z182⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5857,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2351,(R Z6999 u118 118),Z2351,Z2351⟩,Z3633⟩,⟨⟨Z390,(R Z5065 u84 84),Z390,Z390⟩,⟨Z1500,Z6256,Z1500,Z1500⟩,⟨(R u113 Z2624 113),Z7343,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3881⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1798,Z6580,Z1798,Z1798⟩,⟨(R u127 Z3062 127),(R Z7621 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4580 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5716 u36 36) u96 96) u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),(R (R Z6864 u104 104) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3434⟩,⟨⟨(R u65 Z225 65),(R Z4929 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1296 18),Z6000,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2398 u126 126),(R Z7070 u74 74),(R Z2398 u126 126),(R Z2398 u126 126)⟩,Z3689⟩,⟨⟨Z465,(R Z5129 u38 38),Z465,Z465⟩,⟨Z1516,Z6318,Z1516,Z1516⟩,⟨(R u124 Z2690 124),(R (R Z7381 u104 104) u118 118),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z4040⟩,⟨⟨Z697,(R Z5298 u84 84),Z697,Z697⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6656 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7665 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4676,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z5765 u36 36),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2204,Z6929,Z2204,Z2204⟩,Z3496⟩,⟨⟨Z286,(R Z4980 u96 96),Z286,Z286⟩,⟨Z1390,Z6062,Z1390,Z1390⟩,⟨Z2479,(R Z7122 u74 74),Z2479,Z2479⟩,Z3756⟩,⟨⟨(R u79 Z555 79),(R Z5161 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6436,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R Z7446 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4106⟩,⟨⟨(R u15 Z731 15),(R Z5528 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1905,Z6722,Z1905,Z1905⟩,⟨(R u127 Z3249 127),Z7699,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4742 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5795 u38 38) u126 126),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2304,Z6972,Z2304,Z2304⟩,Z3575⟩,⟨⟨(R u79 Z331 79),(R Z5023 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R Z6126 u74 74),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z7299,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3826⟩,⟨⟨Z590,(R (R Z5231 u84 84) u90 90),Z590,Z590⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6518,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2882 u24 24),(R Z7573 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z4158⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5550 u36 36) u90 90) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6775,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3266 63),Z7727,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4480 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4550 u96 96) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5622 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,Z6829,Z2039,Z2039⟩,Z3359⟩,⟨⟨(R Z190 u84 84),(R Z4904 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1238,Z5930,Z1238,Z1238⟩,⟨(R (R Z2369 u38 38) u42 42),Z7013,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3641⟩,⟨⟨(R Z401 u104 104),(R (R Z5072 u84 84) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1504,Z6272,Z1504,Z1504⟩,⟨(R u113 Z2635 113),Z7349,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3976⟩,⟨⟨(R u79 Z657 79),(R (R Z5272 u36 36) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,(R Z6596 u118 118),Z1808,Z1808⟩,⟨(R u124 Z3106 124),(R Z7636 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4602 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5722 u38 38) u96 96),Z969,Z969⟩,⟨(R u106 Z2167 106),(R Z6875 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3454⟩,⟨⟨(R u65 Z233 65),(R Z4934 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1311 u58 58),Z6016,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7098 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3694⟩,⟨⟨(R Z484 u42 42),(R Z5144 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u22 Z1520 22),Z6336,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2707 49),(R Z7427 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4054 u84 84)⟩,⟨⟨Z712,(R Z5303 u84 84),Z712,Z712⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6676 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3197,(R Z7670 u104 104),Z3197,Z3197⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),(R Z5776 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,Z6936,Z2235,Z2235⟩,Z3517⟩,⟨⟨Z295,(R (R Z5002 u36 36) u96 96),Z295,Z295⟩,⟨Z1395,Z6080,Z1395,Z1395⟩,⟨(R Z2504 u104 104),(R (R Z7126 u74 74) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3761⟩,⟨⟨Z567,Z5179,Z567,Z567⟩,⟨(R Z1630 u24 24),Z6456,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2840 127),(R Z7459 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u79 Z743 79),(R (R Z5534 u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z6736 u74 74),Z1912,Z1912⟩,⟨(R u127 Z3253 127),(R Z7705 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4448⟩⟩,⟨⟨⟨Z153,(R (R Z4816 u36 36) u90 90),Z153,Z153⟩,⟨(R u88 Z1156 88),(R (R Z5806 u38 38) u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2319,(R Z6977 u108 108),Z2319,Z2319⟩,Z3594⟩,⟨⟨(R u79 Z341 79),(R (R Z5028 u38 38) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1479,(R Z6140 u74 74),Z1479,Z1479⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7304,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3832⟩,⟨⟨(R Z612 u74 74),(R (R Z5237 u36 36) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u106 Z1749 106),(R Z6528 u118 118),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u88 Z2892 88),Z7584,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z4174⟩,⟨⟨(R u15 Z761 15),(R (R Z5555 u38 38) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z6782,Z1977,Z1977⟩,⟨(R u63 Z3273 63),(R Z7746 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5668 u36 36),Z917,Z917⟩,⟨(R (R Z2053 u36 36) u38 38),Z6836,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3397⟩,⟨⟨Z194,Z4916,Z194,Z194⟩,⟨Z1273,Z5968,Z1273,Z1273⟩,⟨Z2378,(R (R Z7020 u104 104) u118 118),Z2378,Z2378⟩,Z3651⟩,⟨⟨(R u1 Z426 1),(R (R Z5106 u38 38) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1508 22),(R Z6286 u118 118),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2654,Z7354,Z2654,Z2654⟩,Z4002⟩,⟨⟨Z669,(R (R Z5277 u38 38) u84 84),Z669,Z669⟩,⟨Z1813,Z6616,Z1813,Z1813⟩,⟨(R u124 Z3115 124),(R Z7645 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4610 u38 38),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z978,(R (R Z5755 u36 36) u38 38),Z978,Z978⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6888 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,Z3462⟩,⟨⟨Z247,(R (R Z4968 u90 90) u96 96),Z247,Z247⟩,⟨Z1366,Z6038,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7105 u74 74) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3722⟩,⟨⟨(R u15 Z524 15),(R Z5151 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),Z6402,(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2743 113),Z7435,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4080 u96 96)⟩,⟨⟨(R Z719 u74 74),(R (R Z5309 u84 84) u126 126),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1886,Z6692,Z1886,Z1886⟩,⟨Z3201,(R Z7685 u118 118),Z3201,Z3201⟩,(R (R Z4382 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4708 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,(R (R Z5782 u36 36) u126 126),Z1075,Z1075⟩,⟨(R Z2240 u108 108),(R Z6941 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3536⟩,⟨⟨(R Z299 u86 86),(R (R Z5012 u36 36) u38 38),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1400,Z6092,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R (R Z7155 u74 74) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3765⟩,⟨⟨Z579,(R (R Z5213 u38 38) u84 84),Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6468 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7472 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4140⟩,⟨⟨(R u79 Z747 79),(R (R Z5539 u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1920,Z6764,Z1920,Z1920⟩,⟨(R u127 Z3257 127),(R Z7710 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4456⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4860 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1162 88),(R (R Z5813 u38 38) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2338,(R Z6985 u104 104),Z2338,Z2338⟩,Z3614⟩,⟨⟨Z353,Z5044,Z353,Z353⟩,⟨Z1490,(R Z6156 u74 74),Z1490,Z1490⟩,⟨Z2594,Z7326,Z2594,Z2594⟩,Z3868⟩,⟨⟨(R Z616 u108 108),(R Z5254 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u49 Z2929 49),(R Z7590 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4188 u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z5573 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1983,(R Z6786 u104 104),Z1983,Z1983⟩,⟨(R u127 Z3298 127),(R Z7766 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R (R Z4516 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4572 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u17 17),(R (R Z5711 u36 36) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2096,(R Z6841 u104 104),Z2096,Z2096⟩,Z3417⟩,⟨⟨(R u1 Z207 1),(R Z4924 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1287 u121 121),Z5984,(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨(R u106 Z2385 106),(R Z7034 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3680⟩,⟨⟨(R u65 Z450 65),(R (R Z5114 u90 90) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z6310,Z1512,Z1512⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7368 u118 118),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,(R Z4012 u36 36)⟩,⟨⟨Z692,(R (R Z5282 u38 38) u84 84),Z692,Z692⟩,⟨Z1847,(R (R Z6636 u104 104) u108 108),Z1847,Z1847⟩,⟨(R u63 Z3128 63),(R Z7653 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4630,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z986 18),(R (R (R Z5760 u36 36) u38 38) u126 126),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2193,(R (R Z6894 u74 74) u104 104),Z2193,Z2193⟩,Z3488⟩,⟨⟨(R Z269 u38 38),(R Z4974 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1376,Z6054,Z1376,Z1376⟩,⟨Z2468,(R Z7118 u74 74),Z2468,Z2468⟩,Z3735⟩,⟨⟨(R u79 Z544 79),(R (R Z5156 u36 36) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6416,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u22 Z2768 22),Z7440,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z4092⟩,⟨⟨(R Z723 u74 74),(R Z5470 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1896 u38 38),Z6715,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3234 63),Z7694,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4720 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R Z5790 u38 38),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6961,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,Z3560⟩,⟨⟨(R u15 Z315 15),(R Z5017 u36 36),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1408,(R Z6112 u74 74),Z1408,Z1408⟩,⟨(R u113 Z2530 113),Z7295,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3799⟩,⟨⟨Z585,(R (R (R Z5226 u38 38) u84 84) u90 90),Z585,Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6486 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R Z7486 u118 118),Z2859,Z2859⟩,(R Z4152 u36 36)⟩,⟨⟨(R u79 Z751 79),(R (R Z5545 u36 36) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,Z6770,Z1957,Z1957⟩,⟨(R u127 Z3261 127),(R Z7715 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z4867 u36 36) u126 126),Z172,Z172⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5825,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2344,Z6989,Z2344,Z2344⟩,Z3618⟩,⟨⟨(R Z378 u24 24),(R Z5053 u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1495,Z6236,Z1495,Z1495⟩,⟨(R u49 Z2610 49),(R Z7338 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3876⟩,⟨⟨(R u15 Z622 15),(R (R Z5262 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),(R Z6562 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7615 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4202 u84 84)⟩,⟨⟨(R u79 Z785 79),(R Z5581 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,Z6809,Z2016,Z2016⟩,⟨Z3321,(R (R Z7824 u104 104) u108 108),Z3321,Z3321⟩,(R Z4524 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R (R Z5608 u36 36) u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2028 u104 104),Z6825,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3352⟩,⟨⟨Z185,Z4877,Z185,Z185⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5861 u126 126),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2352,(R Z7002 u104 104),Z2352,Z2352⟩,Z3635⟩,⟨⟨(R u88 Z391 88),(R Z5067 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1501,Z6260,Z1501,Z1501⟩,⟨(R u113 Z2632 113),Z7344,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3882⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,(R Z6584 u108 108),Z1799,Z1799⟩,⟨(R u127 Z3063 127),(R Z7623 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4218 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4590 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R (R Z5717 u38 38) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2113 106),(R Z6866 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3437⟩,⟨⟨(R u65 Z226 65),(R Z4931 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1299 18),(R Z6004 u104 104),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2401,(R Z7071 u74 74),Z2401,Z2401⟩,Z3690⟩,⟨⟨Z471,(R Z5137 u126 126),Z471,Z471⟩,⟨(R u22 Z1517 22),(R Z6322 u104 104),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2696 u84 84) u114 114),(R Z7389 u108 108),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,(R Z4046 u126 126)⟩,⟨⟨Z705,(R Z5299 u84 84),Z705,Z705⟩,⟨(R (R Z1866 u104 104) u108 108),Z6660,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7667 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u17 17),(R (R Z5767 u36 36) u126 126),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2212,(R Z6930 u118 118),Z2212,Z2212⟩,Z3498⟩,⟨⟨Z288,(R Z4981 u36 36),Z288,Z288⟩,⟨Z1392,Z6064,Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7123 u74 74) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3758⟩,⟨⟨(R u79 Z556 79),(R Z5162 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),Z6440,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2826 63),Z7450,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4108⟩,⟨⟨(R u15 Z732 15),(R (R Z5531 u90 90) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1906,Z6723,Z1906,Z1906⟩,⟨(R u127 Z3250 127),Z7701,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4759 u38 38),Z141,Z141⟩,⟨Z1129,(R Z5802 u38 38),Z1129,Z1129⟩,⟨Z2313,Z6973,Z2313,Z2313⟩,Z3578⟩,⟨⟨(R u79 Z334 79),(R Z5024 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1470,(R Z6128 u74 74),Z1470,Z1470⟩,⟨(R (R (R u113 Z2540 113) u114 114) u121 121),(R Z7300 u104 104),(R (R (R u113 Z2540 113) u114 114) u121 121),(R (R (R u113 Z2540 113) u114 114) u121 121)⟩,Z3829⟩,⟨⟨Z591,(R (R Z5232 u84 84) u90 90),Z591,Z591⟩,⟨(R (R Z1735 u36 36) u38 38),Z6520,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),Z7574,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4168⟩,⟨⟨(R u79 Z757 79),(R (R Z5551 u38 38) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6776,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3267 63),(R Z7728 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4552 u96 96) u126 126),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z875 18) 22),Z5639,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z2040,(R Z6832 u104 104),Z2040,Z2040⟩,Z3380⟩,⟨⟨(R Z191 u84 84),(R Z4910 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1239,(R Z5934 u108 108),Z1239,Z1239⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7016 u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3642⟩,⟨⟨Z406,(R Z5103 u90 90),Z406,Z406⟩,⟨(R u22 Z1505 22),(R Z6276 u108 108),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2636 113),Z7350,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3978⟩,⟨⟨(R u79 Z658 79),(R (R Z5273 u36 36) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z6604 u104 104),Z1809,Z1809⟩,⟨(R u124 (R u122 Z3108 122) 124),(R Z7638 u108 108),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4604 u38 38),Z35,Z35⟩,⟨(R u18 Z972 18),(R (R (R Z5724 u38 38) u96 96) u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R (R Z6876 u108 108) u118 118),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,Z3456⟩,⟨⟨(R u65 Z237 65),(R (R Z4936 u84 84) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7100 u74 74) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3696⟩,⟨⟨(R Z485 u42 42),(R (R Z5147 u96 96) u126 126),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6340,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7429 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4056 u84 84)⟩,⟨⟨Z713,(R Z5304 u84 84),Z713,Z713⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6680 u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z3198 u58 58),(R (R Z7671 u104 104) u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),(R (R Z5778 u36 36) u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2236 u108 108),Z6937,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3527⟩,⟨⟨(R Z296 u86 86),(R (R Z5003 u38 38) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1396,(R Z6082 u108 108),Z1396,Z1396⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7130 u74 74) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3762⟩,⟨⟨Z568,Z5180,Z568,Z568⟩,⟨(R Z1631 u24 24),Z6458,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2841 127),Z7465,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4130⟩,⟨⟨(R u79 Z744 79),(R (R Z5536 u90 90) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,(R Z6737 u74 74),Z1917,Z1917⟩,⟨(R u127 Z3254 127),Z7706,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4450⟩⟩,⟨⟨⟨Z158,(R (R Z4817 u38 38) u90 90),Z158,Z158⟩,⟨(R u88 Z1158 88),(R Z5807 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2321,Z6979,Z2321,Z2321⟩,Z3595⟩,⟨⟨(R u79 Z343 79),Z5030,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,(R (R Z6144 u74 74) u104 104),Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R Z7305 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3854⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5238 u38 38) u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u106 Z1753 106),Z6536,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u88 Z2903 88),Z7585,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z4176⟩,⟨⟨(R u15 Z762 15),(R (R Z5556 u38 38) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,Z6783,Z1978,Z1978⟩,⟨(R u63 Z3274 63),(R (R Z7749 u104 104) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4560 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5669 u36 36),Z922,Z922⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6837 u118 118),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3399⟩,⟨⟨(R u1 Z199 1),Z4917,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1283 u90 90) u121 121),Z5970,(R (R Z1283 u90 90) u121 121),(R (R Z1283 u90 90) u121 121)⟩,⟨(R u106 Z2379 106),(R Z7025 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R Z5109 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1509 22),(R Z6288 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7355 u104 104),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,(R Z4006 u96 96)⟩,⟨⟨Z671,(R (R Z5279 u38 38) u84 84),Z671,Z671⟩,⟨Z1814,Z6620,Z1814,Z1814⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7647 u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩,(R (R Z4250 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4612 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5756 u36 36) u38 38),Z980,Z980⟩,⟨Z2189,(R Z6889 u74 74),Z2189,Z2189⟩,Z3464⟩,⟨⟨Z249,(R (R Z4969 u36 36) u90 90),Z249,Z249⟩,⟨Z1369,Z6040,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7107 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3724⟩,⟨⟨(R u15 Z531 15),(R Z5152 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z6404,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2744 113),Z7436,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4082 u36 36)⟩,⟨⟨(R Z720 u74 74),(R (R Z5311 u84 84) u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1892 u38 38),(R Z6696 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3202 u58 58),Z7688,(R Z3202 u58 58),(R Z3202 u58 58)⟩,(R (R Z4384 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5783 u36 36),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2241,Z6943,Z2241,Z2241⟩,Z3539⟩,⟨⟨Z300,(R Z5013 u36 36),Z300,Z300⟩,⟨Z1402,(R Z6094 u118 118),Z1402,Z1402⟩,⟨(R u49 Z2516 49),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3773⟩,⟨⟨Z580,(R (R Z5222 u84 84) u90 90),Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6472,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7477 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4142⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5541 u90 90) u96 96) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1922,Z6767,Z1922,Z1922⟩,⟨(R u127 Z3258 127),(R Z7712 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4460⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4863 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1171,(R (R Z5815 u38 38) u126 126),Z1171,Z1171⟩,⟨Z2341,Z6986,Z2341,Z2341⟩,Z3615⟩,⟨⟨Z366,Z5047,Z366,Z366⟩,⟨Z1491,(R Z6160 u74 74),Z1491,Z1491⟩,⟨(R u49 Z2596 49),Z7332,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3873⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1783,(R Z6552 u108 108),Z1783,Z1783⟩,⟨(R u49 Z2932 49),Z7591,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z5574 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2001,Z6789,Z2001,Z2001⟩,⟨Z3317,(R (R Z7780 u104 104) u118 118),Z3317,Z3317⟩,(R (R Z4518 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4574 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u17 17),(R (R Z5712 u36 36) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2105 u42 42),(R Z6846 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3418⟩,⟨⟨(R u1 Z212 1),(R (R Z4926 u84 84) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1290 18),Z5988,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2387 106),(R Z7057 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3684⟩,⟨⟨(R u65 Z452 65),(R Z5118 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,Z6312,Z1513,Z1513⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7375 u118 118),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,(R Z4014 u38 38)⟩,⟨⟨Z693,(R (R (R Z5284 u38 38) u84 84) u126 126),Z693,Z693⟩,⟨Z1848,(R Z6640 u104 104),Z1848,Z1848⟩,⟨(R u63 Z3136 63),(R Z7655 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4634,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z990,(R Z5762 u36 36),Z990,Z990⟩,⟨Z2197,Z6917,Z2197,Z2197⟩,Z3489⟩,⟨⟨Z275,(R Z4975 u90 90),Z275,Z275⟩,⟨Z1381,Z6056,Z1381,Z1381⟩,⟨Z2469,(R Z7119 u74 74),Z2469,Z2469⟩,Z3739⟩,⟨⟨(R u79 Z545 79),(R Z5157 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6420,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2774 u38 38),Z7441,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z4098⟩,⟨⟨(R u15 Z726 15),(R (R Z5510 u90 90) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1899,Z6716,Z1899,Z1899⟩,⟨(R u63 Z3238 63),(R Z7695 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4726 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5791 u38 38),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z6964 u104 104),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3566⟩,⟨⟨(R u15 Z318 15),(R Z5018 u36 36),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1411,(R Z6118 u74 74),Z1411,Z1411⟩,⟨(R u113 Z2532 113),Z7296,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3800⟩,⟨⟨Z586,(R (R Z5227 u84 84) u90 90),Z586,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2871,Z7569,Z2871,Z2871⟩,(R Z4154 u38 38)⟩,⟨⟨(R u79 Z752 79),(R (R Z5546 u36 36) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1959,Z6771,Z1959,Z1959⟩,⟨(R u127 Z3262 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4472 u96 96)⟩⟩,⟨⟨⟨Z174,(R Z4868 u38 38),Z174,Z174⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5828,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2345,(R Z6990 u118 118),Z2345,Z2345⟩,Z3619⟩,⟨⟨Z380,(R (R Z5062 u84 84) u96 96),Z380,Z380⟩,⟨Z1496,Z6244,Z1496,Z1496⟩,⟨(R u113 Z2621 113),Z7339,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3878⟩,⟨⟨(R u15 Z634 15),(R (R Z5263 u84 84) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R Z6564 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7616 u104 104) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u79 Z786 79),(R (R Z5583 u90 90) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,Z6812,Z2019,Z2019⟩,⟨Z3323,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3323,Z3323⟩,(R Z4532 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4542 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5611 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6826,Z2029,Z2029⟩,Z3355⟩,⟨⟨(R Z188 u84 84),Z4890,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1235,Z5863,Z1235,Z1235⟩,⟨Z2358,Z7006,Z2358,Z2358⟩,Z3637⟩,⟨⟨(R u88 Z393 88),(R Z5068 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u22 Z1502 22),Z6264,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2633 113),(R Z7346 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3885⟩,⟨⟨(R u79 Z648 79),(R (R Z5269 u36 36) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1800,Z6588,Z1800,Z1800⟩,⟨(R u124 (R u122 Z3099 122) 124),Z7634,(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4592 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5719 u38 38) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2116 106),(R (R Z6867 u104 104) u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3445⟩,⟨⟨(R u65 Z227 65),(R Z4932 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1302 18),Z6008,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7075 u74 74) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3691⟩,⟨⟨(R Z481 u42 42),(R (R Z5138 u36 36) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u22 Z1518 22),(R Z6330 u108 108),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2700,Z7392,Z2700,Z2700⟩,Z4050⟩,⟨⟨Z706,(R Z5300 u84 84),Z706,Z706⟩,⟨(R Z1867 u104 104),Z6664,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z3175 u121 121) u126 126),(R (R Z7668 u104 104) u108 108),(R (R Z3175 u121 121) u126 126),(R (R Z3175 u121 121) u126 126)⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5774 u36 36),Z1063,Z1063⟩,⟨Z2214,Z6934,Z2214,Z2214⟩,Z3506⟩,⟨⟨Z291,(R Z4982 u38 38),Z291,Z291⟩,⟨Z1393,Z6068,Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7124 u74 74),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3759⟩,⟨⟨(R u79 Z557 79),(R (R Z5164 u38 38) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z6442 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2834 127),(R Z7451 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4112⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1907,(R Z6724 u104 104),Z1907,Z1907⟩,⟨(R u127 Z3251 127),Z7702,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨Z146,(R (R Z4774 u36 36) u84 84),Z146,Z146⟩,⟨(R Z1153 u24 24),(R Z5803 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2317,Z6974,Z2317,Z2317⟩,Z3589⟩,⟨⟨(R u79 Z335 79),(R Z5025 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1471,(R Z6132 u74 74),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z7302 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3830⟩,⟨⟨Z599,(R (R (R Z5234 u84 84) u90 90) u126 126),Z599,Z599⟩,⟨(R (R Z1736 u36 36) u42 42),Z6521,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2884 u24 24),(R Z7576 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4170⟩,⟨⟨(R u15 Z759 15),(R (R Z5553 u38 38) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1975 u118 118),(R Z6777 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z3268 63),(R Z7730 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4554 u36 36) u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u18 Z877 18) 22),(R (R Z5653 u36 36) u96 96),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z2050,(R Z6834 u108 108),Z2050,Z2050⟩,Z3392⟩,⟨⟨(R Z192 u84 84),(R Z4911 u36 36),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1242,Z5942,Z1242,Z1242⟩,⟨(R u106 Z2375 106),(R (R Z7017 u104 104) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3644⟩,⟨⟨(R u1 Z414 1),(R (R Z5104 u90 90) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z6280,Z1506,Z1506⟩,⟨Z2645,(R Z7351 u118 118),Z2645,Z2645⟩,(R Z3982 u84 84)⟩,⟨⟨(R u79 Z659 79),(R (R Z5274 u36 36) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,Z6608,Z1810,Z1810⟩,⟨(R u124 (R u122 Z3110 122) 124),Z7640,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4606 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z973 18),(R (R Z5751 u96 96) u126 126),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u122 (R u106 Z2170 106) 122),Z6878,(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,Z3458⟩,⟨⟨(R u65 Z239 65),(R Z4957 u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z6022 u118 118),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7101 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3697⟩,⟨⟨(R u15 Z518 15),(R (R Z5148 u36 36) u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R Z6342 u118 118),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2738 113),(R Z7432 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z4064⟩,⟨⟨Z717,(R (R Z5306 u84 84) u126 126),Z717,Z717⟩,⟨Z1871,(R (R Z6682 u108 108) u118 118),Z1871,Z1871⟩,⟨(R Z3199 u58 58),(R Z7679 u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4698,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),(R Z5779 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2237 u108 108),(R Z6939 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3528⟩,⟨⟨(R Z297 u86 86),(R Z5006 u96 96),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1397,(R Z6084 u108 108),Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R Z7149 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3763⟩,⟨⟨Z569,Z5183,Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6460,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7466 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4136 u90 90)⟩,⟨⟨(R u79 Z745 79),(R (R Z5537 u90 90) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,(R (R Z6741 u74 74) u104 104),Z1918,Z1918⟩,⟨(R u127 Z3255 127),Z7708,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4452⟩⟩,⟨⟨⟨Z162,(R (R Z4850 u38 38) u96 96),Z162,Z162⟩,⟨(R u88 Z1159 88),(R (R Z5810 u38 38) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2329,(R Z6980 u118 118),Z2329,Z2329⟩,Z3596⟩,⟨⟨(R u79 Z344 79),Z5031,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,(R Z6148 u74 74),Z1482,Z1482⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7323,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3861⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z5248 u36 36) u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u106 Z1756 106),Z6540,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7586 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z4178⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5558 u38 38) u90 90) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1980,Z6784,Z1980,Z1980⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7751 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩,(R Z4510 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4566 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,(R (R (R Z5708 u36 36) u38 38) u96 96),Z925,Z925⟩,⟨Z2083,Z6839,Z2083,Z2083⟩,Z3412⟩,⟨⟨(R u1 Z200 1),(R Z4920 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1285 u90 90) u121 121),Z5980,(R (R Z1285 u90 90) u121 121),(R (R Z1285 u90 90) u121 121)⟩,⟨(R u106 Z2381 106),(R (R Z7029 u108 108) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3663⟩,⟨⟨(R u65 Z447 65),(R Z5110 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z6304,Z1510,Z1510⟩,⟨(R Z2670 u36 36),(R Z7360 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,(R Z4008 u96 96)⟩,⟨⟨Z689,(R (R Z5280 u38 38) u84 84),Z689,Z689⟩,⟨Z1815,(R Z6624 u118 118),Z1815,Z1815⟩,⟨Z3124,Z7649,Z3124,Z3124⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4620 u38 38) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z984 18),(R (R Z5757 u36 36) u38 38),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2191,(R Z6890 u74 74),Z2191,Z2191⟩,Z3465⟩,⟨⟨Z258,(R (R Z4970 u38 38) u90 90),Z258,Z258⟩,⟨Z1370,Z6044,Z1370,Z1370⟩,⟨Z2454,(R (R Z7111 u74 74) u104 104),Z2454,Z2454⟩,Z3729⟩,⟨⟨(R u79 Z539 79),(R Z5153 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6406,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R Z7437 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4086 u38 38)⟩,⟨⟨Z721,(R (R Z5464 u36 36) u38 38),Z721,Z721⟩,⟨(R Z1893 u38 38),(R Z6704 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3203 u58 58),(R Z7690 u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩,(R (R Z4388 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5785 u36 36) u126 126),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2249,(R Z6944 u118 118),Z2249,Z2249⟩,Z3540⟩,⟨⟨(R u15 Z308 15),(R Z5015 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1405,(R Z6096 u118 118),Z1405,Z1405⟩,⟨(R u49 Z2518 49),(R (R Z7163 u74 74) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3793⟩,⟨⟨Z581,(R (R (R Z5224 u84 84) u90 90) u96 96),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6474 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7481 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5542 u36 36) u38 38) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6768,Z1923,Z1923⟩,⟨(R u127 Z3259 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4864 u36 36),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1181,Z5823,Z1181,Z1181⟩,⟨Z2342,(R Z6987 u108 108),Z2342,Z2342⟩,Z3616⟩,⟨⟨(R Z374 u24 24),Z5048,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1493,(R (R Z6164 u74 74) u118 118),Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z7333,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3874⟩,⟨⟨Z618,(R (R (R Z5259 u38 38) u84 84) u96 96),Z618,Z618⟩,⟨(R Z1786 u36 36),Z6556,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3018,(R Z7595 u118 118),Z3018,Z3018⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z5576 u90 90) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,Z6790,Z2002,Z2002⟩,⟨Z3318,(R Z7794 u118 118),Z3318,Z3318⟩,(R (R Z4520 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4576 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R Z5713 u36 36) u96 96),Z960,Z960⟩,⟨(R Z2107 u42 42),(R Z6854 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3420⟩,⟨⟨(R u1 Z213 1),(R (R Z4927 u36 36) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,Z5992,Z1291,Z1291⟩,⟨Z2389,(R (R Z7061 u74 74) u104 104),Z2389,Z2389⟩,Z3686⟩,⟨⟨(R Z455 u74 74),(R Z5127 u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u22 Z1514 22),Z6314,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u124 Z2678 124),(R (R Z7378 u104 104) u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,(R Z4016 u38 38)⟩,⟨⟨Z694,(R Z5288 u84 84),Z694,Z694⟩,⟨Z1854,(R Z6644 u104 104),Z1854,Z1854⟩,⟨(R u63 Z3140 63),(R Z7658 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4636,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z5763 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2198,Z6920,Z2198,Z2198⟩,Z3493⟩,⟨⟨Z277,(R Z4976 u90 90),Z277,Z277⟩,⟨Z1388,Z6058,Z1388,Z1388⟩,⟨Z2477,(R Z7120 u74 74),Z2477,Z2477⟩,Z3746⟩,⟨⟨(R u79 Z550 79),(R Z5159 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R Z7442 u118 118),Z2806,Z2806⟩,Z4100⟩,⟨⟨(R u15 Z727 15),(R Z5517 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1900,Z6719,Z1900,Z1900⟩,⟨(R u63 Z3247 63),Z7697,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4728 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5792 u38 38),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2295,Z6965,Z2295,Z2295⟩,Z3572⟩,⟨⟨(R u15 Z320 15),(R (R Z5020 u36 36) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 Z1430 124),(R Z6120 u74 74),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u113 Z2533 113),Z7297,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3811⟩,⟨⟨Z588,(R (R Z5229 u84 84) u90 90),Z588,Z588⟩,⟨Z1712,Z6500,Z1712,Z1712⟩,⟨Z2880,(R Z7571 u104 104),Z2880,Z2880⟩,(R Z4155 u38 38)⟩,⟨⟨(R u79 Z753 79),(R (R Z5547 u36 36) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1968,(R Z6772 u104 104),Z1968,Z1968⟩,⟨(R u127 Z3263 127),(R Z7724 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4474 u36 36)⟩⟩,⟨⟨⟨Z178,(R Z4870 u38 38),Z178,Z178⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5853,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2347,Z6992,Z2347,Z2347⟩,Z3620⟩,⟨⟨(R u88 Z382 88),(R (R Z5063 u36 36) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1497,Z6248,Z1497,Z1497⟩,⟨(R u113 Z2622 113),Z7340,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3879⟩,⟨⟨Z643,(R (R Z5264 u84 84) u96 96),Z643,Z643⟩,⟨Z1796,Z6572,Z1796,Z1796⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7618 u108 108),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z5589 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2024 u104 104),Z6818,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3327,(R (R Z7830 u104 104) u118 118),Z3327,Z3327⟩,(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4544 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5613 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,(R Z6827 u118 118),Z2038,Z2038⟩,Z3357⟩,⟨⟨Z189,Z4891,Z189,Z189⟩,⟨Z1236,Z5874,Z1236,Z1236⟩,⟨Z2364,(R Z7007 u118 118),Z2364,Z2364⟩,Z3639⟩,⟨⟨(R u88 Z396 88),(R Z5069 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1503,(R Z6268 u104 104),Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R Z7348 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3886⟩,⟨⟨(R u79 Z656 79),(R (R Z5271 u36 36) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1801,Z6592,Z1801,Z1801⟩,⟨(R u124 (R u122 Z3101 122) 124),Z7635,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4600 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z5721 u38 38) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2135 u121 121),(R Z6874 u108 108),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3452⟩,⟨⟨(R u65 Z232 65),(R Z4933 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1305 18),(R Z6012 u108 108),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7095 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3692⟩,⟨⟨(R Z483 u42 42),(R (R Z5139 u38 38) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1519,(R Z6332 u108 108),Z1519,Z1519⟩,⟨(R u49 Z2706 49),(R Z7395 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4052⟩,⟨⟨Z711,(R (R Z5302 u84 84) u126 126),Z711,Z711⟩,⟨(R Z1868 u108 108),(R Z6668 u118 118),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3191,(R Z7669 u104 104),Z3191,Z3191⟩,Z4358⟩⟩,⟨⟨⟨Z88,(R Z4692 u126 126),Z88,Z88⟩,⟨Z1064,(R Z5775 u36 36),Z1064,Z1064⟩,⟨Z2229,Z6935,Z2229,Z2229⟩,Z3510⟩,⟨⟨(R Z294 u86 86),(R Z4993 u38 38),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1394,Z6072,Z1394,Z1394⟩,⟨(R Z2503 u108 108),(R Z7125 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3760⟩,⟨⟨Z565,Z5166,Z565,Z565⟩,⟨Z1629,Z6452,Z1629,Z1629⟩,⟨(R u127 Z2837 127),Z7458,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4120 u126 126)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5533 u38 38) u90 90) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z6729 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3252 127),(R Z7703 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4436 u38 38)⟩⟩,⟨⟨⟨Z147,(R Z4780 u84 84),Z147,Z147⟩,⟨(R Z1154 u24 24),(R Z5804 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R Z6975 u104 104),Z2318,Z2318⟩,Z3591⟩,⟨⟨(R u79 Z340 79),(R Z5026 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1478,(R Z6136 u74 74),Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z7303,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3831⟩,⟨⟨Z608,(R (R Z5236 u84 84) u96 96),Z608,Z608⟩,⟨(R (R Z1737 u38 38) u42 42),Z6524,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2885 u24 24),(R Z7583 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z4172⟩,⟨⟨(R u15 Z760 15),(R (R Z5554 u38 38) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6781,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3272 63),(R Z7739 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4556 u36 36) u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5662 u96 96) u126 126),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6835,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3395⟩,⟨⟨(R Z193 u84 84),(R Z4912 u38 38),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1259 u17 17),(R Z5960 u74 74),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2376,(R Z7019 u104 104),Z2376,Z2376⟩,Z3645⟩,⟨⟨(R u1 Z415 1),(R (R Z5105 u36 36) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,Z6284,Z1507,Z1507⟩,⟨Z2647,Z7353,Z2647,Z2647⟩,Z3990⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,(R Z6612 u108 108),Z1812,Z1812⟩,⟨(R u124 (R u122 Z3112 122) 124),(R Z7641 u118 118),(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4608 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z974 18),(R (R Z5753 u36 36) u38 38),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z6881 u118 118),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,Z3460⟩,⟨⟨Z244,(R Z4966 u90 90),Z244,Z244⟩,⟨Z1364,(R Z6032 u74 74),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7104 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3719⟩,⟨⟨(R u15 Z519 15),(R Z5149 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z6344 u118 118),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2739 113),Z7434,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4068 u90 90)⟩,⟨⟨(R Z718 u74 74),(R Z5307 u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1885,(R (R Z6684 u108 108) u118 118),Z1885,Z1885⟩,⟨(R Z3200 u58 58),(R (R Z7680 u108 108) u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R (R Z4380 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4706 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R Z5780 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2238 u108 108),Z6940,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3531⟩,⟨⟨(R Z298 u86 86),(R Z5008 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1399,Z6088,Z1399,Z1399⟩,⟨(R u49 Z2514 49),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3764⟩,⟨⟨Z578,(R (R Z5212 u36 36) u84 84),Z578,Z578⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7471 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4138⟩,⟨⟨(R u79 Z746 79),(R (R Z5538 u90 90) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1919,(R (R Z6746 u74 74) u118 118),Z1919,Z1919⟩,⟨(R u127 Z3256 127),Z7709,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4454⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4859 u36 36) u38 38),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5811 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2330,Z6983,Z2330,Z2330⟩,Z3613⟩,⟨⟨(R u79 Z346 79),Z5043,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1483,(R (R Z6152 u74 74) u108 108),Z1483,Z1483⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7325 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3866⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5249 u38 38) u84 84),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1761 u114 114),(R Z6544 u104 104),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u49 Z2926 49),Z7588,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4186 u126 126)⟩,⟨⟨(R u15 Z764 15),(R Z5560 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1981,Z6785,Z1981,Z1981⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7752 u104 104) u118 118),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩,(R (R Z4514 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4568 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u17 17),(R (R Z5709 u36 36) u96 96),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2095,Z6840,Z2095,Z2095⟩,Z3413⟩,⟨⟨(R u1 Z201 1),(R (R Z4923 u84 84) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1286 u90 90) u121 121),Z5982,(R (R Z1286 u90 90) u121 121),(R (R Z1286 u90 90) u121 121)⟩,⟨Z2383,(R Z7032 u118 118),Z2383,Z2383⟩,Z3665⟩,⟨⟨(R u65 Z449 65),(R Z5111 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1511 22),Z6308,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7363 u104 104),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,(R Z4010 u36 36)⟩,⟨⟨Z690,(R (R Z5281 u38 38) u84 84),Z690,Z690⟩,⟨Z1817,(R Z6632 u104 104),Z1817,Z1817⟩,⟨(R u63 Z3127 63),(R Z7650 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4628,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z5758 u36 36) u38 38),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2192,(R Z6892 u74 74),Z2192,Z2192⟩,Z3467⟩,⟨⟨(R u22 Z261 22),(R Z4973 u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1375,Z6052,Z1375,Z1375⟩,⟨Z2465,(R (R Z7116 u74 74) u118 118),Z2465,Z2465⟩,Z3733⟩,⟨⟨(R u79 Z543 79),(R Z5154 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),(R Z7439 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,(R Z4088 u38 38)⟩,⟨⟨(R Z722 u74 74),(R Z5469 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1894 u38 38),(R Z6713 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3232 63),Z7691,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4718 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5787 u36 36) u126 126),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z6959,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,Z3553⟩,⟨⟨(R u15 Z309 15),(R Z5016 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1406,(R Z6108 u74 74),Z1406,Z1406⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3794⟩,⟨⟨Z584,(R (R (R Z5225 u36 36) u84 84) u90 90),Z584,Z584⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6476 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,Z7483,Z2855,Z2855⟩,(R Z4148 u96 96)⟩,⟨⟨(R u79 Z750 79),(R (R Z5543 u36 36) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1955,Z6769,Z1955,Z1955⟩,⟨(R u127 Z3260 127),(R Z7714 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4865 u36 36),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1218 88),Z5824,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2343,Z6988,Z2343,Z2343⟩,Z3617⟩,⟨⟨(R Z377 u24 24),(R Z5050 u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1494,Z6234,Z1494,Z1494⟩,⟨(R u49 Z2598 49),(R Z7336 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3875⟩,⟨⟨(R u15 Z621 15),(R (R Z5260 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u36 36),Z6560,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z3037 63),Z7602,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R u15 Z768 15),(R Z5577 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R Z6791 u118 118),Z2015,Z2015⟩,⟨Z3320,(R Z7815 u118 118),Z3320,Z3320⟩,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4578 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5714 u36 36) u96 96),Z961,Z961⟩,⟨(R Z2108 u42 42),(R Z6861 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3432⟩,⟨⟨(R u65 Z221 65),(R (R Z4928 u38 38) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1293 18),Z5996,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2392 106),(R Z7065 u74 74),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3688⟩,⟨⟨Z460,(R Z5128 u36 36),Z460,Z460⟩,⟨(R u22 Z1515 22),Z6316,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u124 Z2681 124),(R Z7380 u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z4028⟩,⟨⟨Z695,(R (R Z5291 u84 84) u126 126),Z695,Z695⟩,⟨Z1860,(R (R Z6646 u104 104) u118 118),Z1860,Z1860⟩,⟨(R u127 Z3164 127),(R Z7662 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4646 u126 126),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R Z5764 u36 36),Z1023,Z1023⟩,⟨Z2199,Z6923,Z2199,Z2199⟩,Z3495⟩,⟨⟨Z284,(R (R Z4978 u90 90) u126 126),Z284,Z284⟩,⟨Z1389,Z6060,Z1389,Z1389⟩,⟨Z2478,(R (R Z7121 u74 74) u104 104),Z2478,Z2478⟩,Z3747⟩,⟨⟨(R u79 Z551 79),(R Z5160 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6432 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),Z7444,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4104⟩,⟨⟨(R u15 Z728 15),(R (R Z5521 u90 90) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1901,Z6720,Z1901,Z1901⟩,⟨(R u127 Z3248 127),(R Z7698 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4420 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4734 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5793 u38 38),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2300,Z6971,Z2300,Z2300⟩,Z3574⟩,⟨⟨(R u79 Z328 79),(R Z5021 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6124 u74 74),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z7298,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3823⟩,⟨⟨Z589,(R (R Z5230 u84 84) u90 90),Z589,Z589⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6516 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2881 u24 24),Z7572,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4156 u38 38)⟩,⟨⟨(R u79 Z754 79),(R (R Z5548 u36 36) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6774 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3264,(R (R Z7725 u108 108) u118 118),Z3264,Z3264⟩,(R Z4478 u38 38)⟩⟩,⟨⟨⟨Z180,(R Z4872 u38 38),Z180,Z180⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5854,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2348,(R Z6994 u104 104),Z2348,Z2348⟩,Z3632⟩,⟨⟨(R u88 Z385 88),(R (R Z5064 u38 38) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1499,Z6252,Z1499,Z1499⟩,⟨(R u113 Z2623 113),(R Z7341 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3880⟩,⟨⟨(R u79 Z645 79),(R (R Z5265 u84 84) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1797,(R Z6576 u104 104),Z1797,Z1797⟩,⟨(R u127 Z3061 127),Z7620,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4214 u36 36) u84 84)⟩,⟨⟨(R u79 Z789 79),(R (R Z5598 u36 36) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2025 u104 104),(R Z6822 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3328,(R Z7843 u108 108),Z3328,Z3328⟩,(R Z4536 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23713 ok23713)
